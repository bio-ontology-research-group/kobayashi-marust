#!/usr/bin/env python3
"""Check weighted array counter sources and standard-axiom logs."""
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
assert len(audits) == 4, len(audits)
for name, raw in audits:
    assert {s.strip() for s in raw.split(',')} <= {'propext', 'Classical.choice', 'Quot.sound'}, name
assert 'exact length-three counts and length-sixteen positive controls passed' in logs
for filename, count in [('array-native-lengths.jsonl', 28), ('array-native-refined.jsonl', 15)]:
    rows = [json.loads(line) for line in (here / filename).read_text().splitlines()]
    cases = [r for r in rows if 'pass' in r]
    assert len(cases) == count and all(r['pass'] for r in cases)
    assert rows[-1]['binary_unchanged']
status = json.loads((here / 'array-native-status.json').read_text())
assert status['sources_unchanged'] and status['binaries_unchanged']
print(f'verified {len(manifest["sources"])} source hashes and 4 standard-axiom audits')
