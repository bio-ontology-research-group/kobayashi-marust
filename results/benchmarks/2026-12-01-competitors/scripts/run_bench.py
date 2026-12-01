"""One reasoner, one slice of the ORE pool corpus, under the KM release protocol.

Per input and per task (mode) of the reasoner, one measured run: one core
(the first CPU of the Slurm allocation, pinned), 240 s wall, 20 GiB peak
resident memory of the whole process tree (scoped watchdog of the release
protocol, `protocol/tree_watchdog.py`), `/usr/bin/time` max RSS also read.
Environment as `protocol/measure_classification.py` (OMP/RAYON/KM threads 1,
JAVA -Xms256m -Xmx16g -XX:ActiveProcessorCount=1) plus the reasoner's own
`env` from the inventory (the KM release flags for KM).

After each run, untimed: a classification answer is checked and reduced with
the protocol's strict adapter and full-IRI fingerprint (`canonicalize.py`,
900 s / 20 GiB budget); a consistency answer is parsed to true/false.

  run_bench.py --root R --reasoner ID --task T [--chunk 16] [--only a,b]
"""
import argparse
import gzip
import json
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

ap = argparse.ArgumentParser()
ap.add_argument('--root', required=True, type=Path)
ap.add_argument('--reasoner', required=True)
ap.add_argument('--task', required=True, type=int)
ap.add_argument('--chunk', type=int, default=16)
ap.add_argument('--only', default='')
ap.add_argument('--out', default='out')
args = ap.parse_args()
protocol = args.root / 'harness' / 'protocol'
sys.path.insert(0, str(protocol))
import tree_watchdog as watchdog  # noqa: E402
from scoped_snapshot import ScopedSnapshot  # noqa: E402
from timing_support import start_exit_observer, stop_exit_observer  # noqa: E402
from measure_classification import digest  # noqa: E402

TIMEOUT, MEM_MIB = 240, 20480
inventory = json.loads((args.root / 'harness' / 'inventory.json').read_text())
spec = inventory['reasoners'][args.reasoner]
rows = [dict(zip(['ontology', 'path', 'sha256', 'owlxml', 'signature'], l.rstrip('\n').split('\t')))
        for l in (args.root / 'inputs' / 'manifest.tsv').read_text().splitlines()[1:] if l.strip()]
if args.only:
    want = args.only.split(',')
    rows = [r for r in rows if r['ontology'] in want]
else:
    rows = rows[args.task * args.chunk:(args.task + 1) * args.chunk]
dest = args.root / args.out / args.reasoner
(dest / 'chunks').mkdir(parents=True, exist_ok=True)
log = dest / 'chunks' / ('%d.jsonl' % args.task if not args.only else 'only-%d.jsonl' % os.getpid())
if digest(spec['path']) != spec['sha256']:
    raise SystemExit('artifact hash mismatch for ' + args.reasoner)
cpu = min(os.sched_getaffinity(0))
watchdog.protect_supervisor()


def measure(command, output, stdout_name, env_extra):
    output.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ)
    env.update({'OMP_NUM_THREADS': '1', 'RAYON_NUM_THREADS': '1', 'KM_THREADS': '1', 'KM_ROUTE': 'auto',
                'JAVA_OPTS': '-Xms256m -Xmx16g -XX:ActiveProcessorCount=1'})
    env.update(env_extra)
    rec = {'command': command, 'env': env_extra, 'host': os.uname().nodename, 'cpu': cpu,
           'slurm_job_id': os.getenv('SLURM_JOB_ID'), 'timeout_s': TIMEOUT, 'memory_mib': MEM_MIB}

    def child():
        watchdog.child_preexec()
        os.sched_setaffinity(0, {cpu})
    started = time.monotonic()
    measured = ['/usr/bin/time', '-f', '%M', '-o', str(output / 'max-rss-kib.txt')] + command
    with (output / stdout_name).open('wb') as so, (output / 'stderr').open('wb') as se:
        proc = subprocess.Popen(measured, stdout=so, stderr=se, stdin=subprocess.DEVNULL, env=env,
                                preexec_fn=child, cwd=str(output))
        observer = start_exit_observer(proc, poll_interval_s=0.001)
        snap = ScopedSnapshot(proc.pid)
        result = watchdog.monitor(proc, timeout=TIMEOUT, memcap_bytes=MEM_MIB * 1024**2, sample_interval=.02,
                                  wake_event=observer[3], snapshotter=snap)
        stop_exit_observer(observer, proc)
    observed = observer[2]
    wall = observed['monotonic'] - started if result.status not in ('timeout', 'memout') and 'monotonic' in observed else result.wall_s
    peak = result.peak_bytes
    try:
        for line in (output / 'max-rss-kib.txt').read_text().splitlines():
            if line.strip().isdigit():
                peak = max(peak, int(line) * 1024)
    except OSError:
        pass
    status = result.status
    if status == 'ok':
        status = 'memout' if peak > MEM_MIB * 1024**2 else 'process_error' if proc.returncode != 0 else 'executed'
    rec.update(status=status, exit_code=proc.returncode, wall_s=wall, peak_bytes=peak)
    return rec


def untimed(command, output, name, timeout=900):
    with (output / (name + '.stdout')).open('wb') as so, (output / (name + '.stderr')).open('wb') as se:
        proc = subprocess.Popen(command, stdout=so, stderr=se, stdin=subprocess.DEVNULL,
                                preexec_fn=watchdog.child_preexec)
        res = watchdog.monitor(proc, timeout=timeout, memcap_bytes=MEM_MIB * 1024**2,
                               snapshotter=ScopedSnapshot(proc.pid))
    if res.status != 'ok' or proc.returncode != 0:
        raise RuntimeError('%s failed: %s rc=%s %s' % (name, res.status, proc.returncode,
                           (output / (name + '.stderr')).read_text(errors='replace')[-300:]))
    return (output / (name + '.stdout')).read_text()


def oxidowl_raw(cls_dir, consistent, signature):
    """oxidowl classification JSON (class -> its superclasses) + the verdict of the `-k` run -> km-json style answer.
    The classification file has no consistency verdict and no unsatisfiable-class list; it is taken as is
    (the `-U` list prints abbreviated names and timed out on most inputs in the 2026-11-25 run)."""
    classes = {l.split('\t')[1] for l in signature.read_text().splitlines() if l.startswith('C\t')}
    known = classes | {'http://www.w3.org/2002/07/owl#Thing', 'http://www.w3.org/2002/07/owl#Nothing'}
    raw = json.loads((cls_dir / 'answer.raw').read_text())
    edges = [[s, p] for s, sups in raw.items() if s in known for p in sups if p in known and p != s]
    return {'consistent': consistent, 'subsumptions': edges, 'unsatisfiable': []}


def parse_consistency(kind, text):
    pats = {'owlapi': r'^C\t(true|false)$', 'konclude': r'(?i)\b(?:ontology\b.*?)?\bis (consistent|inconsistent)\b',
            'oxidowl': r'Consistency check: (CONSISTENT|INCONSISTENT)', 'rustdl': r'"consistent"\s*:\s*(true|false)',
            'sequoia': r'Consistent: (Yes|No)'}
    m = re.search(pats[kind], text, re.M)
    if not m:
        raise ValueError('no consistency verdict')
    return m.group(1).lower() in ('true', 'consistent', 'yes')


def gz(path):
    if path.is_file() and path.stat().st_size > 0:
        with path.open('rb') as a, gzip.open(str(path) + '.gz', 'wb', compresslevel=3) as b:
            shutil.copyfileobj(a, b)
        path.unlink()


def fill(t, row, out):
    return [x.replace('{bin}', spec['path']).replace('{in}', row['path']).replace('{owlxml}', row['owlxml'])
             .replace('{out}', str(out / 'answer.raw')).replace('{mem}', str(MEM_MIB)) for x in t]


with log.open('a') as L:
    for row in rows:
        base = dest / row['ontology']
        done = base / 'result.json'
        if done.is_file():
            continue
        if base.exists():
            shutil.rmtree(base)
        result = {'ontology': row['ontology'], 'reasoner': args.reasoner}
        if digest(row['path']) != row['sha256']:
            raise SystemExit('input hash mismatch ' + row['ontology'])
        for mode, m in spec['modes'].items():
            out = base / mode
            if row['owlxml'] == 'NONE' and '{owlxml}' in m['command']:
                result[mode] = {'status': 'no_converted_input'}
                continue
            rec = measure(fill(m['command'], row, out), out, 'answer.raw' if m.get('stdout') else 'stdout', spec.get('env', {}))
            if not m.get('stdout') and not (out / 'answer.raw').is_file():
                if rec['status'] == 'executed':
                    rec['status'] = 'missing_output'
            elif rec['status'] == 'executed' and (out / 'answer.raw').stat().st_size == 0:
                rec['status'] = 'missing_output'
            marker = m.get('inconsistent_marker')
            if marker and rec['status'] in ('executed', 'process_error', 'missing_output'):
                said = b''.join(p.read_bytes()[-20000:] for p in (out / 'stdout', out / 'stderr', out / 'answer.raw') if p.is_file())
                if marker.encode() in said:
                    rec.update(status='solved', consistent=False, answer='inconsistent', marker_seen=True)
            if rec['status'] == 'executed' and m['task'] == 'aux':
                rec['status'] = 'solved'
            if rec['status'] == 'executed':
                try:
                    if m['task'] == 'consistency':
                        rec['consistent'] = parse_consistency(m['parse'], (out / 'answer.raw').read_text(errors='replace'))
                        rec['answer'] = 'consistent' if rec['consistent'] else 'inconsistent'
                    elif m['task'] == 'classification':
                        raw, fmt = out / 'answer.raw', m.get('format')
                        if m.get('compose') == 'oxidowl':
                            if result.get('con', {}).get('status') != 'solved':
                                raise ValueError('consistency run not solved: ' + str(result.get('con', {}).get('status')))
                            raw = out / 'composed.json'
                            raw.write_text(json.dumps(oxidowl_raw(out, result['con']['consistent'], Path(row['signature']))))
                            fmt = 'km-json'
                        text = untimed([sys.executable, str(protocol / 'canonicalize.py'), '--input', str(raw),
                                        '--format', fmt, '--signature', row['signature'],
                                        '--output-prefix', str(out / 'canon'),
                                        '--fingerprint-script', str(protocol / 'full_iri_fingerprint.py')],
                                       out, 'canonicalize')
                        c = json.loads(text)
                        rec.update(consistent=c['reported_consistency'], relation_sha256=c['relation_sha256'],
                                   subsumptions=c['subsumptions'], unsatisfiable=c['unsatisfiable'],
                                   answer=('inconsistent' if c['reported_consistency'] is False
                                           else 'consistent:' + c['relation_sha256'][:20]))
                    rec['status'] = 'solved'
                except Exception as error:
                    rec['status'], rec['answer_error'] = 'answer_rejected', str(error)[:600]
            if True:
                for f in ('answer.raw', 'stdout', 'canon.normalized.json', 'composed.json'):
                    gz(out / f)
            (out / 'record.json').write_text(json.dumps(rec, indent=1) + '\n')
            result[mode] = {k: rec.get(k) for k in ('status', 'exit_code', 'wall_s', 'peak_bytes', 'consistent',
                                                    'answer', 'relation_sha256', 'subsumptions', 'unsatisfiable',
                                                    'answer_error', 'host')}
        done.write_text(json.dumps(result) + '\n')
        L.write(json.dumps(result) + '\n')
        L.flush()
