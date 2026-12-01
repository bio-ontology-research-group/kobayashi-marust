import json,collections,sys
sys.path.insert(0,'.')
from classify import feats,verdict
cats=json.load(open('corpus_cats.json'))
pol={}
for l in open('pol.jsonl'):
    r=json.loads(l); pol[r['ontology']]=r
cnt=collections.Counter(); ex=collections.defaultdict(list)
cc={}
for l in open('/mnt/data1/leechuck/km-work/v170/scratch/census/scan.jsonl'):
    r=json.loads(l)
    if r['admission']!='checks_passed': continue
    f=feats(r['counts']); v=verdict(f)[0]; o=r['ontology']
    p=pol.get(o)
    if v!='TBox' and p is None: v+=' [not scanned yet]'
    elif v.startswith('ABox, no X'):
        v+=' [complex CA]' if p.get('complexCA') else ' [atomic CA]'
    elif v.startswith('nominals'):
        v+=' [%s%s, %s]'%('+' if p.get('nom+') else '','-' if p.get('nom-') else '', 'ABox' if (f['ca'] or f['ra'] or f['negs'] or f['diffs'] or f['sames']) else 'no ABox')
    elif v=='data':
        ind=f['ca'] or f['ra'] or f['negs'] or f['diffs'] or f['sames'] or f['nom']
        v+=(' [forcing' if p.get('dforce') else ' [inert')+(', ind' if ind else '')+(', X' if f['X'] else '')+(', Self' if f['self'] else '')+']'
    elif v.startswith('Self with ABox'):
        v+=' [complex CA]' if p.get('complexCA') else ''
    cnt[v]+=1; ex[v].append(o)
for k,n in sorted(cnt.items()): print(n,k)
print(sum(cnt.values()))
json.dump(ex,open('corpus_cats2.json','w'))
