import json,collections,sys
sys.path.insert(0,'/mnt/data1/leechuck/km-work/cb-algorithm-scratch/s47')
from classify import feats
st=json.load(open('status.json'))
pol={}
for l in open('/mnt/data1/leechuck/km-work/cb-algorithm-scratch/s47/pol.jsonl'):
    r=json.loads(l); pol[r['ontology']]=r
cnts={}
for l in open('/mnt/data1/leechuck/km-work/v170/scratch/census/scan.jsonl'):
    r=json.loads(l)
    if r['ontology'] in st: cnts[r['ontology']]=r['counts']
def sub(o):
    c=cnts[o]; f=feats(c); p=pol.get(o,{}); g=lambda x:c.get(x,0)>0
    kind='object' if not f['data'] else ('forced' if p.get('dforce') else 'inert')
    s=st[o]
    if s[1].startswith('X with'):
        nom='nom+' if p.get('nom+') else ('nom-' if p.get('nom-') else '')
        k=[x for x in (nom,'sames' if f['sames'] else '','negs' if f['negs'] else '','diffs' if f['diffs'] else '') if x]
        return kind,'+'.join(k)
    return kind,''
out=collections.Counter(); ex=collections.defaultdict(list)
for o,s in st.items():
    if s[0] in ('declined','open'):
        k=(s[0],s[1])+sub(o); out[k]+=1; ex['|'.join(k)].append(o)
for k,n in sorted(out.items()): print(n,k)
json.dump(ex,open('breakdown.json','w'),indent=0)
