#!/usr/bin/env python3
"""Verify archived direct API regression evidence; --current also checks sources."""
import argparse,gzip,hashlib,json,tarfile,subprocess
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--current',action='store_true');p.add_argument('--artifacts',action='store_true');a=p.parse_args()
here=Path(__file__).resolve().parent;root=here.parents[2]
r=json.loads((here/'receipt.json').read_text());sha=lambda x:hashlib.sha256(x).hexdigest()
for path,digest in r['evidence'].items():assert sha((here/path).read_bytes())==digest,path
with tarfile.open(here/'sources.tar.gz') as archive:
    assert set(archive.getnames())==set(r['sources'])
    for path,digest in r['sources'].items():
        assert sha(archive.extractfile(path).read())==digest,path
        if a.current:assert sha((root/path).read_bytes())==digest,path
assert subprocess.check_output(['git','rev-parse',r['source_commit']+':engine'],cwd=root).decode().strip()==r['engine_tree']
for path,digest in r['sources'].items():
    assert sha(subprocess.check_output(['git','show',r['source_commit']+':'+path],cwd=root))==digest,path
log=gzip.decompress((here/'tests.log.gz').read_bytes()).decode()
assert '5 passed; 0 failed' in log
assert log.count('strict_serialized_publication_')>=5
assert r['refusal_calls']==38 and r['mode_off_calls']==3
for name,count in [('context',2),('model-preservation',1),('session-preservation',1),('prior-api',4)]:
    assert f'{count} passed; 0 failed' in gzip.decompress((here/(name+'.log.gz')).read_bytes()).decode()
native=json.loads((here/'native-results.json').read_text())
assert len(native['tests'])==47 and all(row['ok'] for row in native['tests'])
finite=json.loads((here/'finite-cover-results.json').read_text())
assert len(finite)==78
for row in finite:
    if 'expected_exit' in row:assert row['exit_code']==row['expected_exit']
    else:
        assert row['test']=='production-refuses-converted-input'
        assert row['exit_code']!=0 and not row['stdout'].strip()
if a.artifacts:
    for path,digest in r['frozen_binaries'].items():assert sha(Path(path).read_bytes())==digest,path
before=json.loads((here/'before.json').read_text())
assert {x['mode'] for x in before}=={'normalized','legacy','model'}
assert all(x['status']==0 and 'result=Ok(' in x['stdout'] for x in before)
print('PASS: 13 compiled tests, 47 native controls, 78 finite-cover preservation controls; initial bypasses retained')
