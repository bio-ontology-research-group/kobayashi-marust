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
keys=[k for k in cats if k.startswith('data [inert')]
out=collections.Counter(); ex=collections.defaultdict(list)
for k in keys:
  for o in cats[k]:
    c=scan[o]['counts']; g=lambda x:c.get(x,0)>0
    f=feats(c); p=pol[o]
    ind=f['ca'] or f['ra'] or f['negs'] or f['diffs'] or f['sames'] or f['nom']
    if not ind: v='TBox (sec 4.61)'
    elif g('DisjointDataProperties'): v='open: DisjointDataProperties'
    else:
      Xd=g('FunctionalDataProperty') or g('DataMaxCardinality') or g('DataMinCardinality') or g('DataExactCardinality')
      atmostd=g('FunctionalDataProperty') or g('DataMaxCardinality') or g('DataExactCardinality')
      notAtLeastOnly = f['atmost'] or atmostd or g('DataMinCardinality')  # atLeastRec not at-least-only
      X=f['X'] or Xd
      rbox=f['rbox'] or g('SubDataPropertyOf') or g('EquivalentDataProperties')
      idn=f['negs'] or f['diffs'] or f['sames']
      cx=p.get('complexCA',False)
      if f['self']:
        v='declined: Self with individuals and X/nom/id' if (X or f['nom'] or idn) else ('open: Self complex CA' if cx else 'covered: selfA/selfR')
      elif X:
        if f['nom'] or idn: v='declined: X with nominals/identity'
        elif notAtLeastOnly and rbox: v='declined: at-most with RBox'
        elif notAtLeastOnly: v='covered: .eq'
        else: v='covered: atl'
      elif f['nom']: v='covered: nominals no X (posA/ground)'
      elif cx and idn: v='open: complex CA with identity'
      elif cx: v='covered: .gc'
      else: v='covered: .ground/.skip'
    out[(k,v)]+=1; ex[v].append(o)
for kv,n in sorted(out.items()): print(n,kv)
tot=collections.Counter()
for (k,v),n in out.items(): tot[v.split(':')[0]]+=n
print(tot)
json.dump(ex,open('inert_s2.json','w'),indent=0)
