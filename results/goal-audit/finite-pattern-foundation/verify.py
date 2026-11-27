#!/usr/bin/env python3
"""Check finite Unicode pattern sources and standard-axiom logs."""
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
assert len(audits) == 11, len(audits)
for name, raw in audits:
    assert {s.strip() for s in raw.split(',')} <= {'propext', 'Classical.choice', 'Quot.sound'}, name
native = json.loads((here / 'native.json').read_text())
assert native['exit_code'] == 0
assert native['stdout'].startswith('13 finite-pattern controls passed')
assert native['address_limit_bytes'] == 3 * 1024**3
assert native['peak_child_rss_kib'] < 128 * 1024
assert native['seconds'] < 1
assert '64-character Unicode literal and whole-string controls passed' in logs
replay = json.loads((here / 'replay-native.json').read_text())
assert replay['exit_code'] == 0 and replay['stdout'].startswith('13 finite-pattern controls passed')
assert replay['address_limit_bytes'] == 3 * 1024**3
print(f'verified {len(manifest["sources"])} source hashes and 11 standard-axiom audits')
