#!/usr/bin/env python3
"""Verify fresh-role semantic proofs, necessary distinctness, and native answers."""
import argparse,hashlib,json,re,subprocess
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__);p.add_argument('--artifacts',action='store_true');a=p.parse_args()
here=Path(__file__).resolve().parent;root=here.parents[2];m=json.loads((here/'manifest.json').read_text());sha=lambda b:hashlib.sha256(b).hexdigest()
for path,h in m['sources'].items():
 raw=subprocess.check_output(['git','show',m['source_commit']+':'+path],cwd=root) if m['source_commit'] else (root/path).read_bytes();assert sha(raw)==h,path
for path,h in m['dependencies'].items():assert sha(subprocess.check_output(['git','show',m['dependency_commit']+':'+path],cwd=root))==h,path
for path,h in m['evidence'].items():assert sha((here/path).read_bytes())==h,path
log=(here/'proof.log').read_text()+(here/'kernel-tests.log').read_text();assert 'sorryAx' not in log and 'error:' not in log
rows=re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]",log);assert [n for n,_ in rows]==m['capstones'] and len(rows)==6
for name,raw in rows:assert {x.strip() for x in raw.split(',')}<={'propext','Classical.choice','Quot.sound'},name
native=json.loads((here/'native-results.json').read_text());assert native['binaries_unchanged'] and len(native['tests'])==m['native_accepted_answers']==13 and all(t['ok'] for t in native['tests'])
for t in native['tests']:
 assert t['exit_code']==t['expected_code']==0
 assert json.loads(t['stdout'])==dict(format='owl-typed-query-publication-v1',accepted=True,source=t['source'],query=t['query'],answer=t['expected'])
if a.artifacts:
 for path,h in (m['artifacts']|native['binary_sha256']).items():assert sha(Path(path).read_bytes())==h,path
print('PASS: 6 standard-axiom capstones, distinctness countermodel, 4 guards and 13 native answers')
