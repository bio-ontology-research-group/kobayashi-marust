#!/usr/bin/env python3
"""Finite text-conformance controls, not a consistency or universality proof."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess
import time

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('binary', type=Path)
p.add_argument('--workdir', type=Path, required=True)
p.add_argument('--cpu', type=int, default=8)
a = p.parse_args()
a.workdir.mkdir(parents=True, exist_ok=True)
binary = a.binary.resolve(strict=True)
sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
digest = sha(binary)
env = {k: v for k, v in os.environ.items() if not k.startswith('KM_')}

def limits():
    resource.setrlimit(resource.RLIMIT_AS, (3 * 1024**3, 3 * 1024**3))
    os.sched_setaffinity(0, {a.cpu})

results = []
folder = Path(__file__).resolve().parent
for case in json.loads((folder / 'cases.json').read_text()):
    source = folder / (case['name'] + '.ofn')
    start = time.monotonic()
    row = dict(name=case['name'], source_sha256=sha(source), passed=False)
    try:
        run = subprocess.run([str(binary), 'ofn', str(source)], env=env,
                             capture_output=True, timeout=30, preexec_fn=limits)
        (a.workdir / (case['name'] + '-normalized.json')).write_bytes(run.stdout)
        row.update(exit_code=run.returncode, stderr=run.stderr.decode(errors='replace'),
                   stdout_sha256=hashlib.sha256(run.stdout).hexdigest(), stdout_bytes=len(run.stdout))
        row['passed'] = run.returncode == 0 and bool(json.loads(run.stdout)['clauses'])
    except (subprocess.TimeoutExpired, ValueError, KeyError) as error:
        row['error'] = str(error)
    row['seconds'] = time.monotonic() - start
    results.append(row)
stable = digest == sha(binary)
(a.workdir / 'results.json').write_text(json.dumps(dict(
    binary_sha256=digest, binary_unchanged=stable, tests=results), indent=2) + '\n')
print(f'{sum(x["passed"] for x in results)}/{len(results)} text-conformance controls passed')
raise SystemExit(0 if stable and all(x['passed'] for x in results) else 1)
