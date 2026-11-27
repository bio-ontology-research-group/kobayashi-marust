#!/usr/bin/env python3
"""Verify captured projection proof/probe evidence; native artifacts are optional."""
from pathlib import Path
import argparse,hashlib,json,re,subprocess
p=argparse.ArgumentParser();p.add_argument('--current',action='store_true');p.add_argument('--artifacts',action='store_true');args=p.parse_args()
here=Path(__file__).resolve().parent;root=here.parents[2];r=json.loads((here/'receipt.json').read_text())
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
for name,digest in r['evidence'].items():assert sha(here/name)==digest,name
for name,digest in r['sources'].items():
 assert sha(here/'source'/name)==digest,name
 assert hashlib.sha256(subprocess.check_output(['git','show',r['source_commit']+':'+name],cwd=root)).hexdigest()==digest,name
 if args.current:assert sha(root/name)==digest,name
text='\n'.join((here/name).read_text() for name in r['proof_logs'])
assert 'sorryAx' not in text and ': error:' not in text
found={name:set(x.strip() for x in axioms.split(',')) for name,axioms in re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]",text)}
allowed={'propext','Classical.choice','Quot.sound'}
for name in r['capstones']:assert name in found and found[name]<=allowed,name
assert len(r['capstones'])==19
assert not (here/r['direct_test_log']).read_text().strip()
src=here/'source/lean/ContextCalculus/SRIQN/ProjectedDataReductionTests.lean'
assert sum(line.startswith('#guard ') for line in src.read_text().splitlines())==r['direct_execution_controls']==20
wide=json.loads((here/'logs/projected-wide-data-final.json').read_text())['tests']
assert len(wide)==2 and all(x['ok'] for x in wide)
assert {x['answer'] for x in wide}=={True,False}
roles=json.loads((here/'logs/projected-role-results.json').read_text())['tests']
assert sum(x['ok'] for x in roles)==1
assert sum(x.get('timeout',False) for x in roles)==6
old=json.loads((here/'logs/results.json').read_text())['tests']
assert any('out of memory' in x.get('stderr','') for x in old)
if args.artifacts:assert sha(Path(r['native']['path']))==r['native']['sha256']
print('PASS: 19 standard-axiom capstones, 20 direct controls, 2 wide native answers; original role probes 1 pass / 6 timeouts retained')
