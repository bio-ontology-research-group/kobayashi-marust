#!/usr/bin/env python3
"""Verify semantic query reductions and exact native admission evidence."""
import argparse,hashlib,json,re,subprocess
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__);p.add_argument('--artifacts',action='store_true');a=p.parse_args()
here=Path(__file__).resolve().parent;root=here.parents[2];m=json.loads((here/'manifest.json').read_text());sha=lambda b:hashlib.sha256(b).hexdigest()
source=subprocess.check_output(['git','show',m['source_commit']+':'+m['source']],cwd=root) if m['source_commit'] else (root/m['source']).read_bytes()
assert sha(source)==m['source_sha256']
for path,h in m['dependencies'].items():assert sha(subprocess.check_output(['git','show',m['dependency_commit']+':'+path],cwd=root))==h,path
for path,h in m['evidence'].items():assert sha((here/path).read_bytes())==h,path
log=(here/'proof.log').read_text();assert 'sorryAx' not in log and 'error:' not in log
rows=re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]",log);assert [n for n,_ in rows]==m['capstones']
for name,raw in rows:assert {x.strip() for x in raw.split(',')}<={'propext','Classical.choice','Quot.sound'},name
native=json.loads((here/'native-results.json').read_text());assert native['binaries_unchanged'] and len(native['tests'])==15 and all(t['ok'] for t in native['tests'])
assert sum(t['expected_code']==0 for t in native['tests'])==m['native_accepted_answers']==12
assert sum(t['expected_code']==3 for t in native['tests'])==m['native_declines']==3
initial=json.loads((here/'initial-unsupported-probes.json').read_text());assert native['binary_sha256']==initial['binary_sha256']
assert sum(not t['ok'] for t in initial['tests'])==3
assert {t['name'] for t in initial['tests'] if not t['ok']}=={t['name'] for t in native['tests'] if t['expected_code']==3}
for t in native['tests']:
 assert t['exit_code']==t['expected_code']
 if t['expected_code']:assert not t['stdout'].strip()
 else:assert json.loads(t['stdout'])==dict(format='owl-typed-query-publication-v1',accepted=True,source=t['source'],query=t['query'],answer=t['expected'])
if a.artifacts:
 assert sha(Path(m['artifact']).read_bytes())==m['artifact_sha256']
 for path,h in native['binary_sha256'].items():assert sha(Path(path).read_bytes())==h
print(f'PASS: {len(rows)} standard-axiom capstones, 12 accepted native answers, 3 explicit admission refusals')
