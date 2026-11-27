#!/usr/bin/env python3
"""Check shared exact data oracle sources and standard-axiom logs."""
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
rows = [json.loads(line) for line in (here / 'native-wrappers.jsonl').read_text().splitlines()]
assert len(rows) == 5 and all(r['exit_code'] == 0 for r in rows[1:])
assert rows[1]['stdout'] == 'alive_parts=1 records=[390]\n'
assert all(r['stdout'] == 'consistent=true\n' for r in rows[2:])
assert all(r['seconds'] < 1 for r in rows[1:])
failed = json.loads((here / 'legacy-probe-array-only.json').read_text())
assert failed['exit_code'] == 124 and failed['passed'] is False
integrated = json.loads((here / 'legacy-probe-integrated.json').read_text())
assert integrated['passed'] is True and integrated['exit_code'] == 0
assert integrated['stdout'] == 'row http://ex/A http://ex/A\n'
assert integrated['address_space_gib'] == 3 and integrated['seconds'] < 1
assert integrated['source_sha256'] == 'cc31104bc611a69038afaa8bfc21c38698bc205066078f352c9c1a22dbc337c4'
print(f'verified {len(manifest["sources"])} source hashes and 11 standard-axiom audits')
