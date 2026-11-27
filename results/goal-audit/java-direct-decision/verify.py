#!/usr/bin/env python3
"""Check historical Java direct-decision integration and its frozen native evidence."""
import argparse, hashlib, json, subprocess
from pathlib import Path
ap=argparse.ArgumentParser();ap.add_argument('--artifacts',action='store_true');ap.add_argument('--current',action='store_true');a=ap.parse_args()
base=Path(__file__).resolve().parent;root=base.parents[2];r=json.loads((base/'receipt.json').read_text())
def sha(p):
 h=hashlib.sha256()
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1024*1024),b''):h.update(b)
 return h.hexdigest()
for path,value in r['sources'].items():
 if a.current or not r['source_commit']:got=sha(root/path)
 else:got=hashlib.sha256(subprocess.check_output(['git','show',r['source_commit']+':'+path],cwd=root)).hexdigest()
 assert got==value,path
for path,value in r['evidence'].items():assert sha(base/path)==value,path
for path,value in r['proof_checkpoints'].items():assert sha(root/path)==value,path
s=json.loads((base/'java-direct-decision-maven-status.json').read_text())
assert len(s['runs'])==6 and all(x['exit']==0 for x in s['runs'])
assert s['binary_hashes_before']==s['binary_hashes_after']
for row in s['runs']:
 text=(base/('java-direct-decision-maven-'+row['profile']+'-'+row['suite']+'.log')).read_text()
 n=60 if row['suite']=='strict' else 3
 assert 'BUILD SUCCESS' in text
 assert f'Tests run: {n}, Failures: 0, Errors: 0, Skipped: 0' in text
for path,value in r['sources'].items():
 if path.startswith('protege/'):assert s['sources'][path[8:]]==value,path
assert 'OK (18 tests)' in (base/'java-direct-decision-boundary.log').read_text()
assert 'OK (14 tests)' in (base/'java-direct-decision-native.log').read_text()
refusal=json.loads((base/'source-refusal/result.json').read_text())
assert refusal['exit']==3 and not refusal['stdout'] and 'complex class atom' in refusal['stderr']
assert sha(base/'source-refusal/thing-body-nonempty-domain.ofn')==refusal['source_sha256']
if a.artifacts:
 for path,value in s['binary_hashes_before'].items():assert sha(Path(path))==value,path
 for path,value in r['artifacts'].items():assert sha(Path(path))==value,path
print('PASS: historical sources; both Maven profiles passed 60 strict/native/renderer plus 6 finite-mode tests each; 18 protocol and 14 native focused tests; stable binaries.')
print('Scope: direct decisions for existing strict Boolean/top queries; unsupported source admission and collection guards retained.')
