import json,collections,sys
sys.path.insert(0,'/mnt/data1/leechuck/km-work/cb-algorithm-scratch/s47')
from classify import feats
S47='/mnt/data1/leechuck/km-work/cb-algorithm-scratch/s47/'
cats=json.load(open(S47+'corpus_cats2.json'))
pol={}
for l in open(S47+'pol.jsonl'):
    r=json.loads(l); pol[r['ontology']]=r
forc=[o for k in cats if k.startswith('data [forcing') for o in cats[k]]+cats.get('data [inert, ind, X, Self]',[])
scan={}
for l in open('/mnt/data1/leechuck/km-work/v170/scratch/census/scan.jsonl'):
    r=json.loads(l)
    if r['ontology'] in set(forc): scan[r['ontology']]=r
def route(o):
    c=scan[o]['counts']; g=lambda x:c.get(x,0)>0
    f=feats(c); p=pol[o]
    ind=f['ca'] or f['ra'] or f['negs'] or f['diffs'] or f['sames'] or f['nom'] or g('DataPropertyAssertion') or g('NegativeDataPropertyAssertion')
    Xd=g('FunctionalDataProperty') or g('DataMaxCardinality') or g('DataMinCardinality') or g('DataExactCardinality')
    atmostd=g('FunctionalDataProperty') or g('DataMaxCardinality') or g('DataExactCardinality')
    nal = f['atmost'] or atmostd or g('DataMinCardinality')
    X=f['X'] or Xd
    rbox=f['rbox'] or g('SubDataPropertyOf') or g('EquivalentDataProperties')
    idn=f['negs'] or f['diffs'] or f['sames']
    cx=p.get('complexCA',False)
    if not ind:
        return 'self-tbox' if f['self'] else 'tbox'
    if f['self']:
        return 'declined' if (X or f['nom'] or idn) else ('open-selfcx' if cx else 'selfA')
    if X:
        if f['nom'] or idn: return 'declined'
        if nal and rbox: return 'declined'
        return 'eq' if nal else 'atl'
    if f['nom']: return 'nominals'
    if cx and idn: return 'open-cx-id'
    return 'gc' if cx else 'ground'
def dfeat(o):
    c=scan[o]['counts']; r=scan[o]; g=lambda x:c.get(x,0)>0
    s=[]
    if g('DataOneOf'): s.append('oneOf')
    if r.get('facets') or g('DatatypeRestriction'): s.append('facets')
    if g('DataHasValue'): s.append('hasValue')
    if g('DataExactCardinality') or g('DataMaxCardinality') or g('DataMinCardinality'): s.append('card')
    if g('FunctionalDataProperty'): s.append('func')
    if g('DataPropertyAssertion'): s.append('assert')
    if g('DisjointDataProperties') or g('DatatypeDefinition') or g('DataIntersectionOf') or g('DataUnionOf') or g('DataComplementOf'): s.append('other')
    return ','.join(s)
cnt=collections.Counter(); ex=collections.defaultdict(list)
for o in forc:
    k=(route(o),dfeat(o)); cnt[k]+=1; ex['|'.join(k)].append(o)
byroute=collections.Counter()
for (a,b),n in cnt.items(): byroute[a]+=n
print(byroute)
for k,n in cnt.most_common(): print(n,k)
json.dump(ex,open('forc_groups.json','w'),indent=0)
