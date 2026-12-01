#!/usr/bin/env python3
"""Incremental-reasoning suite: one (source, configuration) per call.

  run_updates.py TASK [--configs a,b,...]

Sources: the 79 prepared sources of the v1.4.5 update panel (prepared-updates-53201177): revision 000 is
the source, 001 deletes one logical axiom, 002 restores it (an addition), 003 deletes a batch of axioms,
004 restores them (a batch addition). Task t -> source t // len(configs), configuration t % len(configs).

Configurations (inventory-suites.json):
  session  : one process keeps the ontology and receives the five revisions in turn, three repetitions.
             KM CLI: `km incremental-source` (JSONL, full new source per revision, KM diffs it);
             OWL API reasoners (also KM's Protégé plugin): IncrementalClassifier, i.e. one
             OWLReasoner from createReasoner (buffering), revision applied as axiom removals and
             additions to the same OWLOntology, then flush() and the full named taxonomy is read.
  fresh    : a new process classifies each distinct revision (000, 001, 003), one repetition
             (KM CLI `km classify`, Konclude); 002 and 004 equal 000.
Per revision: wall time, sampled peak memory of the process tree, status; afterwards (untimed) the
taxonomy is reduced to the full-IRI fingerprint of the release protocol for the agreement check.
"""
import json
import os
import subprocess
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import common  # noqa: E402
from common import R, watchdog, digest, measure, canonical, gz, CPU, MEM_MIB, TIMEOUT  # noqa: E402

UPD = Path('/ibex/scratch/projects/c2014/hohndor/km/v145-comparative-20261004/prepared-updates-53201177')
inv = common.suites_inventory()
CONFIGS = ['km-head', 'km-1.7.0', 'km-owlapi-head', 'km-owlapi-1.7.0', 'hermit', 'openllet', 'openllet-inc',
           'jfact', 'elk', 'whelk', 'factpp', 'km-head:fresh', 'km-1.7.0:fresh', 'konclude:fresh']
args = sys.argv[1:]
task = int(args[0])
if '--configs' in args:
    CONFIGS = args[args.index('--configs') + 1].split(',')
sources = sorted(p.name for p in (R / 'updates/prep').iterdir())
if task >= len(sources) * len(CONFIGS):
    sys.exit(0)
source, config = sources[task // len(CONFIGS)], CONFIGS[task % len(CONFIGS)]
if '--source' in args:  # smoke tests: one named source, TASK selects the configuration
    source, config = args[args.index('--source') + 1], CONFIGS[task % len(CONFIGS)]
name, _, mode = config.partition(':')
mode = mode or 'session'
spec = inv[name]
prep = json.loads((R / 'updates/prep' / source / 'done.json').read_text())
out = R / ('updates/smoke' if '--source' in args else 'updates/out') / source / config
done = out / 'result.json'
if done.exists():
    sys.exit(0)
if out.exists():
    subprocess.run(['rm', '-rf', str(out)])
out.mkdir(parents=True)
result = {'source': source, 'config': config, 'reasoner': name, 'mode': mode, 'version': spec['version'],
          'artifact_sha256': spec['sha256'], 'host': os.uname().nodename, 'slurm_job_id': os.getenv('SLURM_JOB_ID'),
          'runs': []}
if prep.get('preparation') != 'prepared':
    result['status'] = 'preparation_failed'
    done.write_text(json.dumps(result) + '\n')
    sys.exit(0)
assert digest(spec['hash_path']) == spec['sha256'], 'artifact hash mismatch ' + name
revisions = []
for i in range(5):
    key = f'{i:03}' if i in (0, 1, 3) else '000'
    revisions.append({'revision': i, 'path': str(UPD / source / 'revisions' / f'{i:03}.ofn'),
                      'sha256': prep[key]['sha256'], 'signature': str(R / 'updates/prep' / source / f'{key}.signature.tsv'),
                      'owlxml': str(R / 'updates/prep' / source / f'{key}.owlxml'), 'distinct': key})
for r in revisions:
    assert digest(r['path']) == r['sha256'], 'revision hash mismatch'


def publish():
    (out / 'partial.json').write_text(json.dumps(result) + '\n')


def km_session(output):
    """`km incremental-source`: JSONL, one request per revision, per-revision limits (as measure_retained_km.py)."""
    import threading
    output.mkdir(parents=True)
    stages = []
    env = common.base_env(spec.get('env'))
    proc = subprocess.Popen([spec['bin'], 'incremental-source'], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                            stderr=(output / 'stderr').open('wb'), env=env, preexec_fn=common.child)
    try:
        for r in revisions:
            t0 = time.monotonic()
            req = (json.dumps({'op': 'init' if r['revision'] == 0 else 'replace',
                               'functional_syntax': Path(r['path']).read_text()}, ensure_ascii=False) + '\n').encode()
            got, ev = {}, threading.Event()

            def xfer():
                try:
                    proc.stdin.write(req)
                    proc.stdin.flush()
                    got['raw'] = proc.stdout.readline()
                except Exception as e:  # noqa: BLE001
                    got['error'] = str(e)
                finally:
                    ev.set()
            th = threading.Thread(target=xfer, daemon=True)
            th.start()
            res = watchdog.monitor(proc, timeout=TIMEOUT, memcap_bytes=MEM_MIB * 1024**2, until=ev.is_set)
            st = {'revision': r['revision'], 'wall_s': time.monotonic() - t0, 'peak_bytes': res.peak_bytes}
            stages.append(st)
            if res.status != 'ready':
                st['status'] = res.status if res.status != 'ok' else 'worker_exited'
                break
            raw = got.get('raw', b'')
            if not raw.endswith(b'\n'):
                st['status'] = 'no_response'
                break
            resp = json.loads(raw)
            st.update(engine_status=resp.get('status'), route=resp.get('route'),
                      retained_backend=resp.get('retained_backend'), reuse=resp.get('receipt'))
            if resp.get('status') != 'ok' or 'result' not in resp:
                st['status'] = 'engine_refusal_or_error'
                st['error'] = str(resp.get('error') or resp.get('message') or '')[:300]
                break
            (output / f"{r['revision']:03}.json").write_text(json.dumps(resp['result']))
            st['status'] = 'executed'
            st['raw'], st['format'] = str(output / f"{r['revision']:03}.json"), 'km-json'
        proc.stdin.close()
        watchdog.monitor(proc, timeout=10, memcap_bytes=MEM_MIB * 1024**2)
    finally:
        if proc.poll() is None:
            _, members = watchdog.tree_and_group_rss(proc.pid, proc.pid, watchdog.snapshot_all())
            watchdog.kill_tree(members)
            proc.wait()
    return stages


def java_session(output):
    """IncrementalClassifier --stdin: per-revision limits (as measure_retained_java.py)."""
    output.mkdir(parents=True)
    stages = []
    cmd = common.JAVA + spec.get('jvm', []) + ['-cp', spec['cp'], 'org.kmbenchmark.IncrementalClassifier',
                                               spec['factory'], str(output / 'session'), '--stdin']
    env = common.base_env(spec.get('env'))
    proc = subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=(output / 'stdout').open('wb'),
                            stderr=(output / 'stderr').open('wb'), env=env, preexec_fn=common.child)
    try:
        for r in revisions:
            marker = output / 'session' / f"{r['revision']:03}.timing.tsv"
            t0 = time.monotonic()
            proc.stdin.write((r['path'] + '\n').encode())
            proc.stdin.flush()
            res = watchdog.monitor(proc, timeout=TIMEOUT, memcap_bytes=MEM_MIB * 1024**2, until=marker.exists)
            st = {'revision': r['revision'], 'wall_s': time.monotonic() - t0, 'peak_bytes': res.peak_bytes}
            stages.append(st)
            if res.status != 'ready':
                st['status'] = res.status if res.status != 'ok' else 'worker_exited'
                break
            tim = dict(zip(*[l.split('\t') for l in marker.read_text().splitlines()[:2]]))
            st.update(java_timing={k: v for k, v in tim.items()}, status='executed',
                      raw=str(output / 'session' / f"{r['revision']:03}.taxonomy.tsv"), format='owlapi-tsv')
        proc.stdin.close()
        watchdog.monitor(proc, timeout=10, memcap_bytes=MEM_MIB * 1024**2)
    except BrokenPipeError:
        stages[-1]['status'] = 'worker_exited'
    finally:
        if proc.poll() is None:
            _, members = watchdog.tree_and_group_rss(proc.pid, proc.pid, watchdog.snapshot_all())
            watchdog.kill_tree(members)
            proc.wait()
    return stages


def fresh(output):
    stages = []
    for r in revisions:
        if r['revision'] not in (0, 1, 3):
            continue
        o = output / f"{r['revision']:03}"
        if spec['kind'] == 'km':
            rec = measure([spec['bin'], 'classify', r['path']], o, 'answer.raw', spec.get('env'))
            fmt = 'km-json'
        else:  # konclude
            rec = measure([spec['bin'], 'classification', '-w', '1', '-v', '-i', r['owlxml'], '-o', str(o / 'answer.raw')],
                          o, 'stdout', spec.get('env'))
            fmt = 'owlxml'
        st = {'revision': r['revision'], 'wall_s': rec['wall_s'], 'peak_bytes': rec['peak_bytes'], 'status': rec['status'],
              'raw': str(o / 'answer.raw'), 'format': fmt}
        if st['status'] == 'executed' and not (o / 'answer.raw').exists():
            st['status'] = 'missing_output'
        stages.append(st)
    return stages


watchdog.protect_supervisor()
reps = 3 if mode == 'session' else 1
for rep in range(reps):
    o = out / f'rep{rep}'
    if mode == 'fresh':
        stages = fresh(o)
    elif spec['kind'] == 'km':
        stages = km_session(o)
    else:
        stages = java_session(o)
    # untimed: fingerprint of every answered revision
    for st in stages:
        if st.get('status') != 'executed':
            continue
        rev = revisions[st['revision']]
        try:
            st.update(canonical(st['raw'], st['format'], rev['signature'], Path(st['raw']).parent / f"canon-{st['revision']:03}"))
            st['status'] = 'solved'
        except Exception as e:  # noqa: BLE001
            st['status'], st['answer_error'] = 'answer_rejected', str(e)[:400]
        gz(st['raw'])
    result['runs'].append({'repetition': rep, 'stages': stages})
    publish()
result['status'] = 'measured'
done.write_text(json.dumps(result) + '\n')
if (out / 'partial.json').exists():
    (out / 'partial.json').unlink()
