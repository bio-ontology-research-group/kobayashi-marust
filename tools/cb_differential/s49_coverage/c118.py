import json,collections,sys
S47='/mnt/data1/leechuck/km-work/cb-algorithm-scratch/s47/'
g=json.load(open('g118.json'))
pol={}
for l in open(S47+'pol.jsonl'):
    r=json.loads(l); pol[r['ontology']]=r
scan={}
for l in open('/mnt/data1/leechuck/km-work/v170/scratch/census/scan.jsonl'):
    r=json.loads(l)
    if r['ontology'] in g: scan[r['ontology']]=r
cats=json.load(open(S47+'corpus_cats2.json'))
inv={o:k for k,v in cats.items() for o in v}
out=collections.Counter(); ex=collections.defaultdict(list)
for o,f in g.items():
    c=scan[o]['counts']; gg=lambda x:c.get(x,0)>0
    cx=pol[o].get('complexCA',False)
    kind='object' if not f['data'] else ('inert' if 'inert' in inv[o] else 'forced')
    dcount=gg('FunctionalDataProperty') or gg('DataMaxCardinality') or gg('DataMinCardinality') or gg('DataExactCardinality')
    other=gg('DisjointDataProperties')
    if cx: v='open: complex class assertions'
    elif kind=='forced' and dcount: v='declined: counted data role (DataRealX)'
    elif kind=='forced' and other: v='open: DisjointDataProperties'
    elif not f['objAtMost'] and not f['dataAtMost'] and kind!='forced': v='check'
    else: v='candidate .eqS'
    out[(kind,v)]+=1; ex[kind+'|'+v].append(o)
for k,n in sorted(out.items()): print(n,k)
json.dump(ex,open('c118.json','w'),indent=0)
