"""One reasoner on one slice of a benchmark set (obo | bioportal): classification only.
One core (pinned), 1,800 s wall, 64 GiB peak resident memory of the process tree (the release
protocol's watchdog), Java heap 48 GiB. A run counts as solved when the reasoner exits 0 and
its answer is complete and parses (per format below). Answers are kept gzip-compressed.
  run2.py --set S --reasoner ID --task T [--chunk 4]
"""
import argparse, gzip, json, os, shutil, subprocess, sys, time
from pathlib import Path
ap = argparse.ArgumentParser()
ap.add_argument('--set', required=True); ap.add_argument('--reasoner', required=True)
ap.add_argument('--task', required=True, type=int); ap.add_argument('--chunk', type=int, default=4)
ap.add_argument('--only', default='')
args = ap.parse_args()
R = Path('/ibex/scratch/projects/c2014/hohndor/km/bench-obo-bioportal-20261205')
OLD = Path('/ibex/scratch/projects/c2014/hohndor/km/competitors-20261201')
sys.path.insert(0, str(OLD / 'harness' / 'protocol'))
import tree_watchdog as watchdog
from scoped_snapshot import ScopedSnapshot
from timing_support import start_exit_observer, stop_exit_observer
TIMEOUT, MEM_MIB = 1800, 65536
inv = json.loads((OLD / 'harness' / 'inventory.json').read_text())['reasoners']
inv['km-1.9.3'] = {'path': str(R / 'bin' / 'km-1.9.3'), 'family': 'km', 'env': {'KM_JSON_GRAPH_EDGES': '1'},
                   'modes': {'cls': {'task': 'classification', 'format': 'km-json', 'stdout': True,
                                     'command': ['{bin}', 'classify', '{in}']}}}
inv['km-1.9.3-lenient'] = {'path': str(R / 'bin' / 'km-1.9.3'), 'family': 'km', 'env': {'KM_JSON_GRAPH_EDGES': '1'},
                   'modes': {'cls': {'task': 'classification', 'format': 'km-json', 'stdout': True,
                                     'command': ['{bin}', 'classify', '--lenient', '--unknown-datatypes=free', '{in}']}}}
KM201 = "/ibex/scratch/projects/c2014/hohndor/km/bench-suites-20261201/bin/km-2.0.1/km"
inv["km-2.0.1"] = {"path": KM201, "family": "km", "env": {"KM_JSON_GRAPH_EDGES": "1"},
                   "modes": {"cls": {"task": "classification", "format": "km-json", "stdout": True,
                                     "command": ["{bin}", "classify", "{in}"]}}}
inv["km-2.0.1-lenient"] = {"path": KM201, "family": "km", "env": {"KM_JSON_GRAPH_EDGES": "1"},
                   "modes": {"cls": {"task": "classification", "format": "km-json", "stdout": True,
                                     "command": ["{bin}", "classify", "--lenient", "--unknown-datatypes=free", "{in}"]}}}
spec = inv[args.reasoner]
m = spec['modes']['cls']
fmt = 'oxidowl-json' if spec['family'] == 'oxidowl' else m.get('format')
ids = (R / 'inputs' / (args.set + '.list')).read_text().split()
ids = [i for i in ids if i in args.only.split(',')] if args.only else ids[args.task * args.chunk:(args.task + 1) * args.chunk]
dest = R / 'out' / args.set / args.reasoner
dest.mkdir(parents=True, exist_ok=True)
cpu = min(os.sched_getaffinity(0))
watchdog.protect_supervisor()

def tail(path, n=4096):
    with open(path, 'rb') as f:
        f.seek(0, 2); size = f.tell(); f.seek(max(0, size - n)); return f.read().decode('utf-8', 'replace')

def judge(out, rec):
    """Return (solved, facts)."""
    raw = out / 'answer.raw'
    said = ''.join(tail(p, 20000) for p in (out / 'stdout', out / 'stderr') if p.is_file())
    if fmt == 'functional' and 'Ontology is inconsistent' in said:
        return True, {'consistent': False}
    if rec['status'] != 'executed' or not raw.is_file() or raw.stat().st_size == 0:
        return False, {}
    if fmt == 'owlapi-tsv':
        if not tail(raw, 200).rstrip('\n').endswith('Z\tcomplete'):
            return False, {'why': 'no end record'}
        s = u = 0; cons = None
        with raw.open('rb') as f:
            for line in f:
                if line.startswith(b'S\t'): s += 1
                elif line.startswith(b'U\t'): u += 1
                elif line.startswith(b'C\t'): cons = line.strip().endswith(b'true')
        return True, {'consistent': cons, 'rows': s, 'unsat': u}
    if fmt in ('km-json', 'rustdl-json', 'oxidowl-json'):
        try:
            d = json.loads(raw.read_text(errors='replace').strip().split('\n')[0] if fmt == 'oxidowl-json' and False else raw.read_text(errors='replace'))
        except Exception as e:
            try:
                d, _ = json.JSONDecoder().raw_decode(raw.read_text(errors='replace').lstrip())
            except Exception as e2:
                return False, {'why': 'json: ' + str(e2)[:100]}
        if fmt == 'km-json':
            return True, {'consistent': d.get('consistent'), 'rows': len(d.get('subsumptions', [])),
                          'unsat': len(d.get('unsatisfiable', [])), 'dropped': d.get('dropped')}
        if fmt == 'rustdl-json':
            return True, {'consistent': d.get('consistent'), 'rows': len(d.get('direct_subsumptions', [])),
                          'unsat': len(d.get('unsatisfiable', []))}
        return True, {'rows': sum(len(v) for v in d.values()) if isinstance(d, dict) else None}
    if fmt == 'owlxml':
        return ('</Ontology>' in tail(raw, 400)), {}
    if fmt == 'functional':
        return (tail(raw, 50).strip().endswith(')')), {}
    return False, {'why': 'unknown format'}

for oid in ids:
    base = dest / oid
    if (base / 'result.json').is_file():
        continue
    if base.exists():
        shutil.rmtree(base)
    if not (R / 'inputs' / args.set / oid / 'input.ofn').is_file() or not (R / 'inputs' / args.set / oid / 'meta.tsv').is_file():
        continue
    base.mkdir(parents=True)
    src = R / 'inputs' / args.set / oid
    command = [x.replace('{bin}', spec['path']).replace('{in}', str(src / 'input.ofn'))
                .replace('{owlxml}', str(src / 'input.owx')).replace('{out}', str(base / 'answer.raw'))
                .replace('{mem}', str(MEM_MIB)).replace('-Xmx16g', '-Xmx48g') for x in m['command']]
    env = dict(os.environ)
    env.update({'OMP_NUM_THREADS': '1', 'RAYON_NUM_THREADS': '1', 'KM_THREADS': '1',
                'JAVA_OPTS': '-Xms256m -Xmx48g -XX:ActiveProcessorCount=1'})
    env.update(spec.get('env', {}))
    def child():
        watchdog.child_preexec(); os.sched_setaffinity(0, {cpu})
    started = time.monotonic()
    name = 'answer.raw' if m.get('stdout') else 'stdout'
    with (base / name).open('wb') as so, (base / 'stderr').open('wb') as se:
        proc = subprocess.Popen(['/usr/bin/time', '-f', '%M', '-o', str(base / 'max-rss-kib.txt')] + command,
                                stdout=so, stderr=se, stdin=subprocess.DEVNULL, env=env, preexec_fn=child, cwd=str(base))
        observer = start_exit_observer(proc, poll_interval_s=0.005)
        res = watchdog.monitor(proc, timeout=TIMEOUT, memcap_bytes=MEM_MIB * 1024**2, sample_interval=.05,
                               wake_event=observer[3], snapshotter=ScopedSnapshot(proc.pid))
        stop_exit_observer(observer, proc)
    wall = observer[2]['monotonic'] - started if res.status not in ('timeout', 'memout') and 'monotonic' in observer[2] else res.wall_s
    peak = res.peak_bytes
    try:
        for line in (base / 'max-rss-kib.txt').read_text().splitlines():
            if line.strip().isdigit(): peak = max(peak, int(line) * 1024)
    except OSError:
        pass
    status = res.status
    if status == 'ok':
        status = 'memout' if peak > MEM_MIB * 1024**2 else 'process_error' if proc.returncode != 0 else 'executed'
    rec = {'ontology': oid, 'set': args.set, 'reasoner': args.reasoner, 'status': status, 'exit_code': proc.returncode,
           'wall_s': round(wall, 3), 'peak_bytes': peak, 'host': os.uname().nodename}
    try:
        ok, facts = judge(base, rec)
    except Exception as e:
        ok, facts = False, {'why': 'judge: ' + str(e)[:200]}
    rec.update(facts)
    if ok:
        rec['status'] = 'solved'
    elif status == 'executed':
        rec['status'] = 'bad_output'
    if rec['status'] != 'solved':
        rec['stderr_tail'] = tail(base / 'stderr', 600) if (base / 'stderr').is_file() else ''
    for f in ('answer.raw', 'stdout'):
        p = base / f
        if p.is_file() and p.stat().st_size > 0:
            with p.open('rb') as a, gzip.open(str(p) + '.gz', 'wb', compresslevel=3) as b:
                shutil.copyfileobj(a, b)
        if p.is_file(): p.unlink()
    (base / 'result.json').write_text(json.dumps(rec) + '\n')
    print(json.dumps({k: rec.get(k) for k in ('ontology', 'status', 'wall_s')}), flush=True)
