#!/usr/bin/env python3
"""Verify the isolated general-classification checker source/build/test receipt."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

here = Path(__file__).resolve().parent
ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument('--repo', type=Path, default=here.parents[2])
ap.add_argument('--current', action='store_true', help='Additionally require all live sources to match the isolated snapshot.')
ap.add_argument('--binary', type=Path, help='Additionally check a retained exact executable.')
a = ap.parse_args()
r = json.loads((here/'receipt.json').read_text())
errors=[]
def digest(data): return hashlib.sha256(data).hexdigest()
def check(path, expected):
    if not path.is_file() or digest(path.read_bytes()) != expected:
        errors.append('Missing/changed file: '+str(path))
for path, sha in r['baseline_sources'].items():
    p = subprocess.run(['git','show',f'{r["baseline_commit"]}:{path}'],cwd=a.repo,capture_output=True)
    if p.returncode or digest(p.stdout) != sha:
        errors.append('Baseline source mismatch: '+path)
    if a.current: check(a.repo/path,sha)
for path, entry in r['overlays'].items():
    check(here/entry['archive'],entry['sha256'])
    if a.current: check(a.repo/path,entry['sha256'])
for path, sha in r['evidence'].items(): check(here/path,sha)
if subprocess.check_output(['git','rev-parse',r['rust_source_commit']+':engine'],cwd=a.repo,text=True).strip()!=r['rust_engine_tree']:
    errors.append('Rust engine tree mismatch')
for path, sha in r['rust_source_sha256'].items():
    if digest(subprocess.check_output(['git','show',r['rust_source_commit']+':'+path],cwd=a.repo))!=sha:
        errors.append('Rust/source harness mismatch: '+path)
preservation=json.loads((here/'finite-cover-preservation.json').read_text())
if len(preservation)!=78 or any(row.get('exit_code')!=row['expected_exit'] for row in preservation if 'expected_exit' in row):
    errors.append('Finite-cover preservation checks failed')
converted=[row for row in preservation if row.get('test')=='production-refuses-converted-input']
if len(converted)!=1 or converted[0]['exit_code']==0 or converted[0]['stdout'].strip():
    errors.append('Converted-source refusal failed')
if a.binary: check(a.binary,r['binary_sha256'])
log=(here/'logs/direct-compile.log').read_text()
if 'error:' in log or 'sorryAx' in log: errors.append('Failed direct proof audit')
for name in r['capstones']:
    m=re.search(re.escape("'"+name+"' depends on axioms:")+r'\s*\[([^]]*)\]',log)
    if not m or set(x.strip() for x in m.group(1).split(',')) != {'propext','Classical.choice','Quot.sound'}:
        errors.append('Missing/nonstandard axiom audit: '+name)
if len(r['capstones']) != 9: errors.append('Expected nine audited capstones')
build=(here/'logs/native-build.log').read_text()
if 'Build completed successfully (7328 jobs).' not in build:
    errors.append('Missing successful native build')
results=json.loads((here/'native-results.json').read_text())
if results['binary_sha256'] != r['binary_sha256']: errors.append('Native-test binary mismatch')
tests=results['tests']
if len(tests)!=40 or len({t['name'] for t in tests})!=40 or not all(t['ok'] for t in tests):
    errors.append('Expected forty distinct passing native controls')
production=json.loads((here/'production-results.json').read_text())
if production['binary_sha256']['checker'] != r['binary_sha256']:
    errors.append('Production checker binary mismatch')
if len(production['tests']) != 31 or not all(t['ok'] for t in production['tests']):
    errors.append('Expected 31 passing production controls')
if errors: raise SystemExit('\n'.join(errors))
print(f'PASS: {len(r["baseline_sources"])} baseline files, {len(r["overlays"])} archived source overlays, nine standard-axiom capstones and forty native controls')
print('Source snapshot:',r['baseline_commit'],'+ archived overlays; integrated release source not claimed')
print('Live sources checked:',a.current,'; retained exact binary checked:',bool(a.binary))
print('Production: 31 checked integration cases, 78 preservation checks; Rust source:',r['rust_source_commit'])
