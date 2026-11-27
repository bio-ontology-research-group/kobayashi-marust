#!/usr/bin/env python3
"""Verify source, audit, and native smoke evidence; never substitutes for release gates."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

here = Path(__file__).resolve().parent
ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument('--repo', type=Path, default=here.parents[2])
ap.add_argument('--commit', help='Check source bytes in this Git snapshot instead of working tree.')
ap.add_argument('--current', action='store_true', help='Check live source bytes and the recorded binary.')
ap.add_argument('--binary', type=Path, help='Override the recorded native binary path.')
a = ap.parse_args()
r = json.loads((here / 'receipt.json').read_text())
errors = []
revision = None if a.current else (a.commit or r.get('source_commit'))
if not a.current and not revision:
    errors.append('No archived source commit; use --commit or --current')
def digest(b):
    return hashlib.sha256(b).hexdigest()
for path, sha in r['sources'].items():
    if revision:
        p = subprocess.run(['git', 'show', f'{revision}:{path}'], cwd=a.repo, capture_output=True)
        data = p.stdout if p.returncode == 0 else b''
    else:
        p = a.repo / path
        data = p.read_bytes() if p.is_file() else b''
    if digest(data) != sha:
        errors.append('Source mismatch: ' + path)
for path, sha in r['evidence'].items():
    p = here / path
    if not p.is_file() or digest(p.read_bytes()) != sha:
        errors.append('Evidence mismatch: ' + path)
binary = a.binary or (Path(r['binary']) if a.current else None)
if binary is not None and (not binary.is_file() or digest(binary.read_bytes()) != r['binary_sha256']):
    errors.append('Binary missing or changed: ' + str(binary))
results = json.loads((here / 'native-results.json').read_text())
if results['binary_sha256'] != r['binary_sha256']:
    errors.append('Native result binary mismatch')
tests = results['tests']
if len(tests) != 35 or len({t['name'] for t in tests}) != 35 or not all(t['ok'] for t in tests):
    errors.append('Expected exactly 35 distinct passing native tests')
log = (here / 'logs/direct-compile.log').read_text()
for theorem in r['capstones']:
    match = re.search(re.escape("'" + theorem + "' depends on axioms:") + r'\s*\[([^]]*)\]', log)
    if not match or set(x.strip() for x in match.group(1).split(',')) != {'propext', 'Classical.choice', 'Quot.sound'}:
        errors.append('Missing/nonstandard axiom audit: ' + theorem)
if 'Build completed successfully (7372 jobs).' not in (here / 'logs/native-build.log').read_text():
    errors.append('Missing successful native build marker')
legacy = (here / 'logs/legacy-rule-preservation.log').read_text()
if 'Rule query certification: 17 valid rows;' not in legacy or len(re.findall(r'^passed .* = (True|False)$', legacy, re.M)) != 7:
    errors.append('Missing legacy rule/type preservation results')
strings = [json.loads(line) for line in (here / 'logs/legacy-string-preservation.jsonl').read_text().splitlines()]
checks = [row for row in strings if 'file' in row]
if len(checks) != 15 or not all(row.get('pass') for row in checks):
    errors.append('Missing 15 passing refined-string controls')
if strings[0].get('sha256') != r['binary_sha256'] or not strings[-1].get('binary_unchanged'):
    errors.append('String preservation binary binding mismatch')
if errors:
    raise SystemExit('\n'.join(errors))
print(f'PASS: {len(r["sources"])} source files, four standard-axiom capstones, 35 native checks, legacy preservation evidence')
print('Source snapshot:', revision or 'current worktree')
print('Exact binary checked:', binary is not None)
