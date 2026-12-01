import sys,collections
sys.path.insert(0,'/mnt/data1/leechuck/km-work/wt/cb-algorithm/tools/cb_differential/s52_coverage')
sys.path.insert(0,'/mnt/data1/leechuck/km-work/cb-algorithm-scratch/s47')
import nnrisk
from polscan import tree
F=nnrisk.F
src=open(nnrisk.__file__).read()
# reuse scan internals by re-running with extra output: patch scan to return tgt, am, sub
import types
code=src.replace("return dict(risk=risk,glob=glob,ntgt=len(tgt),nam=len(am),why=why)",
 "fwd=any(ups(S)&am for S in tgt)\n    return dict(risk=risk,glob=glob,ntgt=len(tgt),nam=len(am),why=why,fwd=fwd)")
code=code.split("if __name__")[0]
ns={}; exec(compile(code,'nn','exec'),ns)
L=[l.split(' ',1) for l in open('/mnt/data1/leechuck/km-work/wt/cb-algorithm/tools/cb_differential/s52_coverage/nnrisk193.txt')]
ids=[o for o,d in L if "'risk': False" in d]
c=collections.Counter()
for o in ids:
    r=ns['scan'](F+o+'.owl')
    ab=0; chain=0
    for line in open(F+o+'.owl',errors='replace'):
        if line.startswith(('ClassAssertion','ObjectPropertyAssertion','DataPropertyAssertion','SameIndividual','DifferentIndividuals','NegativeObjectPropertyAssertion')): ab+=1
        if 'ObjectPropertyChain' in line or line.startswith('TransitiveObjectProperty'): chain+=1
    print(o,r['fwd'],ab,chain)
    c[(r['fwd'],ab>0)]+=1
print(c)
