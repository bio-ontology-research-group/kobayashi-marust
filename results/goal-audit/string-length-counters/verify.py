#!/usr/bin/env python3
"""Check archived source binding and standard-axiom evidence; --current checks live sources."""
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
manifest = json.loads((here / 'source-manifest.json').read_text())
for name, expected in manifest['sources'].items():
    archived = subprocess.check_output(['git', 'show', 'e5fa5ba1:' + name], cwd=root)
    assert hashlib.sha256(archived).hexdigest() == expected, name
    if args.current:
        assert hashlib.sha256((root / name).read_bytes()).hexdigest() == expected, name
for line in (here / 'SHA256SUMS').read_text().splitlines():
    expected, name = line.split('  ', 1)
    assert hashlib.sha256((here / name).read_bytes()).hexdigest() == expected, name
logs = '\n'.join(p.read_text() for p in here.glob('*.log'))
assert 'sorryAx' not in logs and 'error:' not in logs
audits = re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]", logs)
assert len(audits) == 29, len(audits)
for name, raw in audits:
    axioms = {s.strip() for s in raw.split(',') if s.strip()}
    assert axioms <= {'propext', 'Classical.choice', 'Quot.sound'}, (name, axioms)
print(f"verified {len(manifest['sources'])} archived sources and {len(audits)} standard-axiom audits")
