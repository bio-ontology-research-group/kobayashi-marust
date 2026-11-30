import json,collections,sys
sys.path.insert(0,'/mnt/data1/leechuck/km-work/cb-algorithm-scratch/s47')
from classify import feats
S47='/mnt/data1/leechuck/km-work/cb-algorithm-scratch/s47/'
cats=json.load(open(S47+'corpus_cats2.json'))
inv={o:k for k,v in cats.items() for o in v}
pol={}
for l in open(S47+'pol.jsonl'):
    r=json.loads(l); pol[r['ontology']]=r
res=collections.Counter(); ex=collections.defaultdict(list)
for l in open('/mnt/data1/leechuck/km-work/v170/scratch/census/scan.jsonl'):
    r=json.loads(l)
    if r['admission']!='checks_passed': continue
    c=r['counts']; g=lambda x:c.get(x,0)>0; f=feats(c); o=r['ontology']
    if f['rules'] or f['keys'] or f['roleconstr'] or f['self']: continue
    Xd=g('FunctionalDataProperty') or g('DataMaxCardinality') or g('DataMinCardinality') or g('DataExactCardinality')
    X=f['X'] or Xd
    idn=f['negs'] or f['diffs'] or f['sames']
    if not (X and idn and not f['nom']): continue
    kind='object' if not f['data'] else ('inert' if 'inert' in inv[o] else 'forced')
    atmost=f['atmost'] or g('FunctionalDataProperty') or g('DataMaxCardinality') or g('DataExactCardinality')
    rb=f['rbox'] or g('SubDataPropertyOf') or g('EquivalentDataProperties')
    k=(kind,'diffs' if f['diffs'] else '','sames' if f['sames'] else '','negs' if f['negs'] else '','atmost' if atmost else 'atl','rbox' if rb else '', 'cx' if pol[o].get('complexCA') else '', 'dcount' if Xd else '')
    res[k]+=1; ex['|'.join(k)].append(o)
for k,n in sorted(res.items()): print(n,k)
json.dump(ex,open('gid.json','w'),indent=0)
