#!/usr/bin/env python3
"""Verify historical source identity and the isolated query installation smoke."""
import argparse,hashlib,json,subprocess
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__);p.add_argument('--artifacts',action='store_true');a=p.parse_args()
here=Path(__file__).resolve().parent;root=here.parents[2];sha=lambda b:hashlib.sha256(b).hexdigest()
r=json.loads((here/'receipt.json').read_text())
for name,h in r['evidence'].items():assert sha((here/name).read_bytes())==h,name
runtime=json.loads((here/'runtime-source-receipt.json').read_text())
lean=json.loads((here/'lean-native-manifest.json').read_text());rust=json.loads((here/'rust-native-manifest.json').read_text())
assert runtime['source_commit']==r['runtime_source_commit'] and lean['source_commit']==r['lean_source_commit']==runtime['lean_source_commit']
for commit,sources in [(r['runtime_source_commit'],runtime['sources']), (r['lean_source_commit'],lean['sources'])]:
 for path,h in sources.items():assert sha(subprocess.check_output(['git','show',commit+':'+path],cwd=root))==h,path
for path,h in rust['sources'].items():assert runtime['sources'][path]==h,path
s=json.loads((here/'results.json').read_text());assert s['binaries_unchanged']
assert s['binaries']==r['artifacts'] and len(s['tests'])==r['tests']==7
assert {Path(p).name:h for p,h in s['binaries'].items()}=={'km':rust['sha256'],'km-owl-general-query-publication':lean['sha256']}
assert sha((here/'km-query').read_bytes())==s['launcher_sha256']
assert len(s['hidden_development_paths'])==4 and s['environment']['HOME'].endswith('/home')
assert s['environment']['TMPDIR'].endswith('/tmp') and '--unshare-pid' in s['command_prefix']
assert {t['name'] for t in s['tests']}=={'inclusion-true','inclusion-false','source-rule-domain-preserved','unsupported-refuses','missing-installed-checker-refuses','old-candidate-only-checker-refuses','restored-checker-accepts'}
for t in s['tests']:
 assert t['ok'],t['name']
 if t['expected_answer'] is None:assert t['exit_code']!=0 and not t['stdout'].strip()
 else:
  assert t['exit_code']==0
  assert json.loads(t['stdout'])==dict(format='owl-typed-query-publication-v1',accepted=True,source=t['source'],query=t['query'],answer=t['expected_answer'])
 if t['name']=='missing-installed-checker-refuses':assert t['checker_sha256'] is None
 elif t['name']=='old-candidate-only-checker-refuses':assert t['checker_sha256']==s['stale_checker_sha256']!=lean['sha256']
 else:assert t['checker_sha256']==lean['sha256']
if a.artifacts:
 for path,h in r['artifacts'].items():assert sha(Path(path).read_bytes())==h,path
print('PASS: seven isolated query installation controls; missing and actual old checker refuse; committed sources and binaries bound')
