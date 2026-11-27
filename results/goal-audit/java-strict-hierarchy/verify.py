#!/usr/bin/env python3
"""Check exact Java hierarchy sources, Maven results and native artifact binding."""
from pathlib import Path
import argparse,hashlib,json,subprocess
p=argparse.ArgumentParser();p.add_argument('--artifacts',action='store_true');p.add_argument('--current',action='store_true',help='require the live sources to match this checkpoint');p.add_argument('--source-commit',help='override the bound historical source commit');a=p.parse_args()
base=Path(__file__).resolve().parent;root=base.parents[2];r=json.loads((base/'receipt.json').read_text())
source_commit=None if a.current else a.source_commit or r['source_commit']
def digest(path):
 h=hashlib.sha256()
 with path.open('rb') as f:
  for b in iter(lambda:f.read(1024*1024),b''):h.update(b)
 return h.hexdigest()
for item in r['sources']:
 if source_commit:
  data=subprocess.check_output(['git','show',source_commit+':'+item['path']],cwd=root)
  got=hashlib.sha256(data).hexdigest()
 else:got=digest(root/item['path'])
 assert got==item['sha256'],item['path']
for item in r['logs']+[r['proof_receipt']]:assert digest(root/item['path'])==item['sha256'],item['path']
status=json.loads((base/'hierarchy-maven-ownership-status.json').read_text())
assert len(status['runs'])==6 and all(x['exit']==0 for x in status['runs'])
assert status['binary_hashes_before']==status['binary_hashes_after']
for run in status['runs']:
 log=(base/('hierarchy-maven-ownership-'+run['profile']+'-'+run['suite']+'.log')).read_text()
 assert 'BUILD SUCCESS' in log
 count=26 if run['suite']=='strict' else 3
 assert f'Tests run: {count}, Failures: 0, Errors: 0, Skipped: 0' in log,(run['profile'],run['suite'])
# The Maven copies must contain the exact Java/POM source recorded here.
for item in r['sources']:
 if item['path'].startswith('protege/'):
  assert status['sources'][item['path'][len('protege/'):]]==item['sha256'],item['path']
if a.artifacts:
 for path,expected in status['binary_hashes_before'].items():assert digest(Path(path))==expected,path
 for item in r['artifacts']:assert digest(Path(item['path']))==item['sha256'],item['path']
print('PASS: exact sources; Maven verify on both profiles (26 strict tests + 3 finite-only + 3 both-flags each); stable native hashes')
print('Scope: checked named hierarchies; serializer/signature and Java hierarchy extraction remain trusted integration boundaries. Full mode-off Maven and full certification are not claimed.')
