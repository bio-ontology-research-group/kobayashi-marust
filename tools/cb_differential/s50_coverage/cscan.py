import json,sys,collections
sys.path.insert(0,'/mnt/data1/leechuck/km-work/cb-algorithm-scratch/s47')
from polscan import tree
F='/mnt/data2/workspaces/leechuck/software/kobayashi-marust/v150-corpus/files/'
CARD=('DataMinCardinality','DataMaxCardinality','DataExactCardinality')
def walk(n,pol,res):
    if not isinstance(n,list): return
    h=n[0]; args=n[1:]
    if h in CARD:
        k=int(args[0]); fil=args[2] if len(args)>2 else 'rdfs:Literal'
        top = fil in ('rdfs:Literal','<http://www.w3.org/2000/01/rdf-schema#Literal>')
        fs = fil if isinstance(fil,str) else fil[0]
        for p in ([1,-1] if pol==0 else [pol]):
            res.add((h[4:7],k,p,'top' if top else fs))
        return
    if h=='ObjectComplementOf':
        for a in args: walk(a,-pol,res)
    elif h=='ObjectMaxCardinality':
        for a in args: walk(a,-pol,res)
    elif h=='ObjectExactCardinality':
        for a in args: walk(a,0,res)
    else:
        for a in args: walk(a,pol,res)
def axiom(n,res):
    h=n[0]; a=[x for x in n[1:] if not (isinstance(x,list) and x[0]=='Annotation')]
    if h=='SubClassOf' and len(a)>=2: walk(a[0],-1,res); walk(a[1],1,res)
    elif h in ('EquivalentClasses','DisjointUnion'):
        for x in a: walk(x,0,res)
    elif h=='DisjointClasses':
        for x in a: walk(x,-1,res)
    elif h=='ClassAssertion' and a: walk(a[0],1,res)
    elif h in ('ObjectPropertyDomain','ObjectPropertyRange','DataPropertyDomain') and len(a)>=2: walk(a[1],1,res)
    elif h=='FunctionalDataProperty': res.add(('Fun',1,1,'top'))
def scan(o):
    res=set()
    with open(F+o+'.owl',errors='replace') as f:
        for line in f:
            if 'Data' not in line or line.startswith(('Declaration','AnnotationAssertion','Prefix')): continue
            for n in tree(line):
                if isinstance(n,list): axiom(n,res)
    return res
if __name__=='__main__':
    tot=collections.Counter(); verdict=collections.Counter(); out={}
    for o in [l.split()[0] for l in open(sys.argv[1])]:
        r=scan(o); out[o]=sorted(map(list,r))
        for x in r: tot[x[:3]+(x[3]=='top',)]+=1
        bad=[x for x in r if (x[0] in('Min','Exa') and x[2]==1 and x[1]>=2) or (x[0] in('Max','Exa') and x[2]==-1 and x[1]>=1) or (x[0] in('Min','Exa') and x[2]==-1 and x[1]>=2)]
        negf=[x for x in r if x[3]!='top' and ((x[0] in('Max','Exa') and x[2]==1) or (x[0] in ('Min','Exa') and x[2]==-1))]
        v=('needs injectivity' if bad else 'ok')+(' +neg-filler' if negf else '')
        verdict[v]+=1; out[o]=(v,out[o])
    for k,v in tot.most_common(): print(v,k)
    for k,v in verdict.most_common(): print(v,k)
    json.dump(out,open(sys.argv[2],'w'),indent=0)
