import json,sys,collections
sys.path.insert(0,'/mnt/data1/leechuck/km-work/cb-algorithm-scratch/s47')
from classify import feats
st=json.load(open('../s51/status_after.json'))
S47='/mnt/data1/leechuck/km-work/cb-algorithm-scratch/s47/'
pol={}
for l in open(S47+'pol.jsonl'):
    r=json.loads(l); pol[r['ontology']]=r
out=collections.defaultdict(list)
for l in open('/mnt/data1/leechuck/km-work/v170/scratch/census/scan.jsonl'):
    r=json.loads(l)
    if r['admission']!='checks_passed': continue
    o=r['ontology']; s=st[o]
    if s[1]!='X with nominals/negs': continue
    c=r['counts']; f=feats(c); g=lambda x:c.get(x,0)>0
    oam=f['atmost']
    dam=g('FunctionalDataProperty') or g('DataMaxCardinality') or g('DataExactCardinality')
    key=('objAtMost' if oam else ('dataAtMostOnly' if dam else 'atLeastOnly'))
    out[key].append((o,{k:v for k,v in c.items() if 'Card' in k or 'Functional' in k or 'OneOf' in k or 'HasValue' in k or 'Inverse' in k}))
for k,v in out.items():
    print(k,len(v))
    if k!='objAtMost':
        for o,c in v: print('  ',o,c)
json.dump({k:[o for o,_ in v] for k,v in out.items()},open('sub13.json','w'))
