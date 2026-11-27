#!/usr/bin/env python3
"""Check nominal fact propagation sources and standard-axiom logs."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

here = Path(__file__).resolve().parent
root = here.parents[2]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--current', action='store_true')
args = parser.parse_args()
manifest = json.loads((here / 'manifest.json').read_text())
for name, expected in manifest['sources'].items():
    source = subprocess.check_output(['git', 'show', manifest['source_commit'] + ':' + name], cwd=root) \
        if manifest['source_commit'] else (root / name).read_bytes()
    assert hashlib.sha256(source).hexdigest() == expected, name
    if args.current:
        assert hashlib.sha256((root / name).read_bytes()).hexdigest() == expected, name
for line in (here / 'SHA256SUMS').read_text().splitlines():
    expected, name = line.split('  ', 1)
    assert hashlib.sha256((here / name).read_bytes()).hexdigest() == expected, name
logs = '\n'.join(p.read_text() for p in here.glob('*.log'))
assert 'error:' not in logs and 'sorryAx' not in logs
audits = re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]", logs)
assert len(audits) == 19, len(audits)
for name, raw in audits:
    assert {s.strip() for s in raw.split(',')} <= {'propext', 'Classical.choice', 'Quot.sound'}, name
for name in ['before-owned.json','before-dual.json']:
    rows=json.loads((here/name).read_text())
    assert len(rows)==2 and all(r['timeout'] and not r['passed'] for r in rows)
    assert all(r['address_limit_bytes']==3*1024**3 for r in rows)
after=json.loads((here/'after-prepared.json').read_text())
assert len(after)==2 and all(r['exit_code']==0 and r['passed'] for r in after)
assert all(r['address_limit_bytes']==3*1024**3 and r['seconds']<2 for r in after)
assert all(r['binary_sha256']==manifest['native_binary_sha256'] for r in after)
assert 'consistent=false\n' in after[0]['stdout'] and 'consistent=true\n' in after[1]['stdout']
assert 'ALCHOIQ=true C2a=true' in after[0]['stdout'] and 'ALCHOIQ=true C2a=true' in after[1]['stdout']
replayed=json.loads((here/'replay-native.json').read_text())
assert len(replayed)==2 and all(row['exit_code']==0 and row['address_limit_bytes']==3*1024**3 for row in replayed)
assert 'consistent=false\n' in replayed[0]['stdout'] and 'consistent=true\n' in replayed[1]['stdout']
print(f'verified {len(manifest["sources"])} source hashes, 19 standard-axiom audits, 4 preserved timeouts and 2 normalized key passes')
