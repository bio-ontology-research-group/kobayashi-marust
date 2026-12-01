"""Shared measurement code of the bench suites (KM release protocol).

One measured process tree: pinned to the first CPU of the Slurm allocation, 240 s wall,
20 GiB peak resident memory of the whole tree (scoped watchdog of the release protocol),
`/usr/bin/time` max RSS also read. Same code as the competitor run's run_bench.py measure().
"""
import gzip
import hashlib
import json
import os
import shutil
import subprocess
import sys
import time
from pathlib import Path

C = Path('/ibex/scratch/projects/c2014/hohndor/km/competitors-20261201')
R = Path('/ibex/scratch/projects/c2014/hohndor/km/bench-suites-20261201')
PROTOCOL = C / 'harness' / 'protocol'
sys.path.insert(0, str(PROTOCOL))
import tree_watchdog as watchdog  # noqa: E402
from scoped_snapshot import ScopedSnapshot  # noqa: E402
from timing_support import start_exit_observer, stop_exit_observer  # noqa: E402

TIMEOUT, MEM_MIB = 240, 20480
JAVA = ['/usr/bin/java', '-Xms256m', '-Xmx16g', '-XX:ActiveProcessorCount=1']
KM_RELEASE_ENV = dict(KM_HT_DDB='1', KM_HT_NATIVE_FULL='1', KM_CACHE_CONFORMANCE='1',
                      KM_BRIDGE_SUBJECT_WORKERS_OVERRIDE='1', KM_FAST_IRI_GRAMMAR='1', KM_JSON_GRAPH_EDGES='1')
CPU = min(os.sched_getaffinity(0))


def digest(path):
    h = hashlib.sha256()
    with Path(path).open('rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()


def base_env(extra):
    env = dict(os.environ)
    for k in [k for k in env if k.startswith('KM_')]:
        del env[k]
    env.update({'OMP_NUM_THREADS': '1', 'RAYON_NUM_THREADS': '1', 'KM_THREADS': '1', 'KM_ROUTE': 'auto',
                'JAVA_OPTS': '-Xms256m -Xmx16g -XX:ActiveProcessorCount=1'})
    env.update(extra or {})
    return env


def child():
    watchdog.child_preexec()
    os.sched_setaffinity(0, {CPU})


def measure(command, output, stdout_name='stdout', env_extra=None, timeout=TIMEOUT):
    output = Path(output)
    output.mkdir(parents=True, exist_ok=True)
    env = base_env(env_extra)
    rec = {'command': command, 'env': env_extra or {}, 'host': os.uname().nodename, 'cpu': CPU,
           'slurm_job_id': os.getenv('SLURM_JOB_ID'), 'timeout_s': timeout, 'memory_mib': MEM_MIB}
    started = time.monotonic()
    measured = ['/usr/bin/time', '-f', '%M', '-o', str(output / 'max-rss-kib.txt')] + command
    with (output / stdout_name).open('wb') as so, (output / 'stderr').open('wb') as se:
        proc = subprocess.Popen(measured, stdout=so, stderr=se, stdin=subprocess.DEVNULL, env=env,
                                preexec_fn=child, cwd=str(output))
        observer = start_exit_observer(proc, poll_interval_s=0.001)
        snap = ScopedSnapshot(proc.pid)
        result = watchdog.monitor(proc, timeout=timeout, memcap_bytes=MEM_MIB * 1024**2, sample_interval=.02,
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
    (output / 'record.json').write_text(json.dumps(rec, indent=1) + '\n')
    return rec


def untimed(command, output, name, timeout=900, env=None):
    output = Path(output)
    with (output / (name + '.stdout')).open('wb') as so, (output / (name + '.stderr')).open('wb') as se:
        proc = subprocess.Popen(command, stdout=so, stderr=se, stdin=subprocess.DEVNULL, env=env,
                                preexec_fn=watchdog.child_preexec)
        res = watchdog.monitor(proc, timeout=timeout, memcap_bytes=MEM_MIB * 1024**2,
                               snapshotter=ScopedSnapshot(proc.pid))
    if res.status != 'ok' or proc.returncode != 0:
        raise RuntimeError('%s failed: %s rc=%s %s' % (name, res.status, proc.returncode,
                           (output / (name + '.stderr')).read_text(errors='replace')[-300:]))
    return (output / (name + '.stdout')).read_text()


def canonical(raw, fmt, signature, out_prefix):
    """Strict adapter + full-IRI fingerprint of the release protocol (untimed)."""
    out_prefix = Path(out_prefix)
    text = untimed([sys.executable, str(PROTOCOL / 'canonicalize.py'), '--input', str(raw), '--format', fmt,
                    '--signature', str(signature), '--output-prefix', str(out_prefix),
                    '--fingerprint-script', str(PROTOCOL / 'full_iri_fingerprint.py')],
                   out_prefix.parent, out_prefix.name + '.canonicalize')
    c = json.loads(text)
    for suffix in ('.normalized.json', '.validated.json'):
        p = Path(str(out_prefix) + suffix)
        if p.exists():
            p.unlink()
    return {'consistent': c['reported_consistency'], 'relation_sha256': c['relation_sha256'],
            'subsumptions': c['subsumptions'], 'unsatisfiable': c['unsatisfiable'],
            'answer': 'inconsistent' if c['reported_consistency'] is False else 'consistent:' + c['relation_sha256'][:20]}


def gz(path):
    path = Path(path)
    if path.is_file() and path.stat().st_size > 0:
        with path.open('rb') as a, gzip.open(str(path) + '.gz', 'wb', compresslevel=3) as b:
            shutil.copyfileobj(a, b)
        path.unlink()


def inventory():
    return json.loads((C / 'harness' / 'inventory.json').read_text())['reasoners']


def suites_inventory():
    return json.loads((R / 'inventory-suites.json').read_text())
