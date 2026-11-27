#!/usr/bin/env python3
"""Verify the retained original-source publication integration evidence."""
import gzip
import hashlib
import json
from pathlib import Path
import subprocess

here=Path(__file__).resolve().parent
repo=here.parents[2]
r=json.loads((here/'receipt.json').read_text())
sha=lambda b:hashlib.sha256(b).hexdigest()
for path,h in r['evidence'].items():assert sha((here/path).read_bytes())==h,path
for path,h in r['sources'].items():
    assert sha((here/'sources'/path).read_bytes())==h,path
    if path.startswith('engine/'):
        assert sha(subprocess.check_output(['git','show',r['source_commit']+':'+path],cwd=repo))==h,path
assert subprocess.check_output(['git','rev-parse',r['source_commit']+':engine'],cwd=repo,text=True).strip()==r['engine_tree']
checker=json.loads((here/r['checker_receipt']).read_text())
assert checker['binary_sha256']==r['checker_sha256']
binary=None
for name,count in [('incremental-results.json',22),('ordinary-results.json',31),('rendering-results.json',60)]:
    data=json.loads((here/name).read_text());tests=data['tests']
    assert len(tests)==count and all(t['ok'] for t in tests),name
    hashes={Path(p).name:h for p,h in data['binary_sha256'].items()}
    actual=hashes.get('checker',hashes.get('km-owl-general-publication'))
    assert actual==r['checker_sha256'],name
    if binary is None:binary=hashes['km']
    assert hashes['km']==binary,name
    if 'binaries_unchanged' in data:assert data['binaries_unchanged']
log=gzip.decompress((here/'logs/incremental-publication-rust-rebuild2.log.gz').read_bytes()).decode()
assert 'test result: ok. 1 passed; 0 failed;' in log and 'Finished `dev` profile' in log
policy=gzip.decompress((here/'logs/incremental-publication-policy-final.log.gz').read_bytes()).decode()
assert 'test result: ok. 3 passed; 0 failed;' in policy
first=json.loads((here/'first-attempt-results.json').read_text())
assert {t['name'] for t in first['tests'] if not t['ok']}=={'healthy-full-delta-add-delete','mode-off-retained-reuse'}
print('PASS: exact engine source, archived checker binding, 113 publication controls and four test executions')
