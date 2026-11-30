import json,collections,sys
sys.path.insert(0,'/mnt/data1/leechuck/km-work/cb-algorithm-scratch/s47')
from classify import feats
S47='/mnt/data1/leechuck/km-work/cb-algorithm-scratch/s47/'
cats=json.load(open(S47+'corpus_cats2.json'))
pol={}
for l in open(S47+'pol.jsonl'):
    r=json.loads(l); pol[r['ontology']]=r
scan={}
for l in open('/mnt/data1/leechuck/km-work/v170/scratch/census/scan.jsonl'):
    r=json.loads(l)
    if r['admission']=='checks_passed': scan[r['ontology']]=r
def route(o):
    c=scan[o]['counts']; g=lambda x:c.get(x,0)>0
    f=feats(c)
    ind=f['ca'] or f['ra'] or f['negs'] or f['diffs'] or f['sames'] or f['nom'] or g('DataPropertyAssertion') or g('NegativeDataPropertyAssertion')
    Xd=g('FunctionalDataProperty') or g('DataMaxCardinality') or g('DataMinCardinality') or g('DataExactCardinality')
    atmostd=g('FunctionalDataProperty') or g('DataMaxCardinality') or g('DataExactCardinality')
    nal = f['atmost'] or atmostd or g('DataMinCardinality')
    X=f['X'] or Xd
    orb=f['rbox']; drb=g('SubDataPropertyOf') or g('EquivalentDataProperties')
    idn=f['negs'] or f['diffs'] or f['sames']
    if f['rules'] or f['keys'] or f['roleconstr'] or not ind or f['self']: return None
    if X and not (f['nom'] or idn) and nal and (orb or drb):
        return dict(data=f['data'],objAtMost=f['atmost'],dataAtMost=atmostd,objR=orb,dataR=drb,
          chains=g('ObjectPropertyChain') or g('TransitiveObjectProperty'),objX=f['X'])
    return None
res={}
for o in scan:
    r=route(o)
    if r: res[o]=r
print(len(res))
cnt=collections.Counter(tuple(sorted(k for k,v in r.items() if v)) for r in res.values())
for k,n in cnt.most_common(): print(n,k)
json.dump(res,open('g118.json','w'),indent=0)
