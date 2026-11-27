#!/usr/bin/env python3
"""Verify historical Rust typed-query publication and preservation evidence."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import tarfile

ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('--current',action='store_true')
a=ap.parse_args()
here=Path(__file__).resolve().parent
root=here.parents[2]
r=json.loads((here/'receipt.json').read_text())
sha=lambda b:hashlib.sha256(b).hexdigest()
for path,digest in r['evidence'].items():assert sha((here/path).read_bytes())==digest,path
with tarfile.open(here/'sources.tar.gz') as archive:
    assert set(archive.getnames())==set(r['sources'])
    for path,digest in r['sources'].items():
        assert sha(archive.extractfile(path).read())==digest,path
        if a.current:assert sha((root/path).read_bytes())==digest,path
assert subprocess.check_output(['git','rev-parse',r['base_commit']+':engine'],cwd=root).decode().strip()==r['base_engine_tree']
q=json.loads((here/'query-results.json').read_text())
c=json.loads((here/'classification-results.json').read_text())
for data,count in [(q,67),(c,38)]:assert len(data['tests'])==count and all(x['ok'] for x in data['tests'])
assert q['binary_sha256']==r['query_binaries']
assert c['binary_sha256']==r['classification_binaries']
assert r['query_binaries'][r['km_path']]==r['classification_binaries']['km']
f=json.loads((here/'finite-cover-results.json').read_text())
assert len(f)==78
for row in f:
    if 'expected_exit' in row:assert row['exit_code']==row['expected_exit'],row['test']
    else:assert row['exit_code']==2 and not row['stdout'],row['test']
b=json.loads((here/'finite-cover-binding.json').read_text())
assert b['exit_code']==0 and b['before']==b['after']
assert b['before'][r['km_path']]==r['query_binaries'][r['km_path']]
assert '2 passed; 0 failed' in gzip.decompress((here/'unit.log.gz').read_bytes()).decode()
assert 'Finished `dev` profile' in gzip.decompress((here/'build.log.gz').read_bytes()).decode()
print('PASS: 67 query controls, 2 unit tests, 38 classification and 78 finite-cover controls')
