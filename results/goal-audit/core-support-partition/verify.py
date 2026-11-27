#!/usr/bin/env python3
"""Check core support and nominal ownership sources and standard-axiom logs."""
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
assert len(audits) == 9, len(audits)
for name, raw in audits:
    assert {s.strip() for s in raw.split(',')} <= {'propext', 'Classical.choice', 'Quot.sound'}, name
failed = json.loads((here/'supported-timeout.json').read_text())
assert failed['timeout'] is True and failed['exit_code'] is None
assert failed['address_limit_bytes'] == 3 * 1024**3
forced = json.loads((here/'forced-diagnostic.json').read_text())
assert forced['exit_code'] == 0 and forced['seconds'] < 2
assert forced['address_limit_bytes'] == 3 * 1024**3
assert 'supportedConcepts=22; unusedConcepts=59' in forced['stdout']
assert 'diagnostic all-nominals-forced Self consistency=true' in forced['stdout']
owned = json.loads((here/'owned-self-native.json').read_text())
assert owned['exit_code'] == 0 and owned['seconds'] < 2
assert owned['address_limit_bytes'] == 3 * 1024**3
assert 'nominal-covered Self consistency=true' in owned['stdout']
print(f'verified {len(manifest["sources"])} source hashes, 9 standard-axiom audits, and preserved diagnostic pass/failure')
