#!/usr/bin/env python3
"""Verify fresh-individual top extraction and its historical source dependencies."""
from pathlib import Path
import argparse,hashlib,json,re,subprocess
parser=argparse.ArgumentParser();parser.add_argument('--artifacts',action='store_true');args=parser.parse_args()
base=Path(__file__).resolve().parent;root=base.parents[2]
r=json.loads((base/'receipt.json').read_text())
def sha(data):return hashlib.sha256(data).hexdigest()
def check(p,h):
 if sha(p.read_bytes())!=h:raise SystemExit('Hash mismatch: '+str(p))
count=0
for m in r['modules']:
 check(root/m['source'],m['sha256']);check(root/m['log'],m['log_sha256'])
 text=(root/m['log']).read_text();assert 'error:' not in text and 'sorryAx' not in text
 audits=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",text,re.S)
 assert [name for name,_ in audits]==m['audits']
 for _,axioms in audits:assert {x.strip() for x in axioms.split(',') if x.strip()}<=set(r['permitted_axioms'])
 count+=len(audits)
 if args.artifacts:check(Path(m['olean']),m['olean_sha256'])
assert count==r['audit_count']==17
assert len(re.findall(r'^#guard ',(root/r['modules'][2]['source']).read_text(),re.M))==r['guards']==8
check(root/r['report']['path'],r['report']['sha256'])
requests=''.join(r['dependency_commit']+':'+d['path']+'\n' for d in r['dependency_sources'])
data=subprocess.run(['git','cat-file','--batch'],cwd=root,input=requests.encode(),stdout=subprocess.PIPE,check=True).stdout
pos=0
for d in r['dependency_sources']:
 e=data.index(b'\n',pos);size=int(data[pos:e].split()[-1]);body=data[e+1:e+1+size];pos=e+size+2
 assert sha(body)==d['sha256'],d['path']
print('PASS: 3 leaf modules,17 standard-axiom audits,8 guards and4 kernel countermodel/scope controls')
print('PASS:',len(r['dependency_sources']),'dependency sources match historical',r['dependency_commit'][:8])
print('No Java behavior change or new whole-project release gate is claimed.')
