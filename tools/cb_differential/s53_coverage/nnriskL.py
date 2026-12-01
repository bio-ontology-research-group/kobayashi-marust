"""NN-risk scan: can an at-most restriction count edges from anonymous elements into a nominal?
risk iff some role S may carry an edge into a nominal (positive ObjectOneOf/ObjectHasValue under S,
or any role when a positive ObjectOneOf is not a role filler) and S^- is below a role T that has an
at-most restriction (max/exact at positive, min at negative polarity, functional, inverse functional)."""
import sys,json,re,collections
sys.path.insert(0,'/mnt/data1/leechuck/km-work/cb-algorithm-scratch/s47')
from polscan import tree
F='/mnt/data2/workspaces/leechuck/software/kobayashi-marust/v150-corpus/files/'
def rexp(x):
    if isinstance(x,list) and x[0]=='ObjectInverseOf':
        n,i=rexp(x[1]); return (n,not i)
    return (x,False)
def inv(r): return (r[0],not r[1])
def hasnom(n):
    if not isinstance(n,list): return False
    if n[0] in('ObjectOneOf',): return True
    return any(hasnom(a) for a in n[1:])
def scan(path):
    tgt=set(); am=set(); glob=False; sub=collections.defaultdict(set); oroles=set()
    def walk(n,pol,under):
        nonlocal glob
        if not isinstance(n,list): return
        h=n[0]; a=n[1:]
        if h=='ObjectOneOf':
            if pol>=0:
                if under is None: glob=True
                else: tgt.add(under)
            return
        if h=='ObjectHasValue':
            R=rexp(a[0]); oroles.add(R)
            if pol>=0: tgt.add(R)
            return
        if h in('ObjectSomeValuesFrom','ObjectAllValuesFrom'):
            R=rexp(a[0]); oroles.add(R)
            for x in a[1:]: walk(x,pol,R)
            return
        if h in('ObjectMinCardinality','ObjectMaxCardinality','ObjectExactCardinality'):
            R=rexp(a[1]); oroles.add(R)
            if (h=='ObjectMaxCardinality' and pol>=0) or (h=='ObjectMinCardinality' and pol<=0) or h=='ObjectExactCardinality': am.add(R)
            fp = pol if h=='ObjectMinCardinality' else (-pol if h=='ObjectMaxCardinality' else 0)
            for x in a[2:]: walk(x,fp,R)
            return
        if h=='ObjectComplementOf':
            for x in a: walk(x,-pol,under)
            return
        if h.startswith('Data'): return
        for x in a: walk(x,pol,None if h not in('ObjectIntersectionOf','ObjectUnionOf') else under)
    for line in open(path,encoding='utf-8',errors='replace'):
        line=line.strip()
        if not line or line.startswith(('Prefix','Ontology','Declaration','Import','Annotation',')')): continue
        for n in tree(line):
            if not isinstance(n,list): continue
            h=n[0]; a=[x for x in n[1:] if not(isinstance(x,list) and x[0]=='Annotation')]
            if h=='SubClassOf' and len(a)>=2: walk(a[0],-1,None); walk(a[1],1,None)
            elif h in('EquivalentClasses','DisjointUnion','DisjointClasses'):
                for x in a: walk(x,0 if h!='DisjointClasses' else -1,None)
            elif h=='ClassAssertion' and a: walk(a[0],1,None)
            elif h=='FunctionalObjectProperty': am.add(rexp(a[0]))
            elif h=='InverseFunctionalObjectProperty': am.add(inv(rexp(a[0])))
            elif h=='SubObjectPropertyOf' and len(a)==2 and isinstance(a[0],list) and a[0][0]=='ObjectPropertyChain':
                ch=[rexp(x) for x in a[0][1:]]; T=rexp(a[1])
                sub[ch[-1]].add(T); sub[inv(ch[0])].add(inv(T))
            elif h=='SubObjectPropertyOf' and len(a)==2 and not(isinstance(a[0],list) and a[0][0]=='ObjectPropertyChain'):
                S,T=rexp(a[0]),rexp(a[1]); sub[S].add(T); sub[inv(S)].add(inv(T))
            elif h=='EquivalentObjectProperties':
                rs=[rexp(x) for x in a]
                for S in rs:
                    for T in rs: sub[S].add(T); sub[inv(S)].add(inv(T))
            elif h=='InverseObjectProperties' and len(a)==2:
                P,Q=rexp(a[0]),rexp(a[1])
                for S,T in((P,inv(Q)),(inv(Q),P),(inv(P),Q),(Q,inv(P))): sub[S].add(T)
            elif h=='SymmetricObjectProperty':
                P=rexp(a[0]); sub[P].add(inv(P)); sub[inv(P)].add(P)
            elif h=='ObjectPropertyDomain' and len(a)>=2: walk(a[1],1,None)
            elif h=='ObjectPropertyRange' and len(a)>=2: walk(a[1],1,rexp(a[0]))
    def ups(S):
        seen={S}; st=[S]
        while st:
            x=st.pop()
            for y in sub[x]:
                if y not in seen: seen.add(y); st.append(y)
        return seen
    if glob:
        risk=bool(am)  # any role may enter a nominal
        why='global-oneof' if am else ''
    else:
        risk=False; why=''
        for S in tgt:
            if ups(inv(S)) & am: risk=True; why=f'{S}->{sorted(ups(inv(S))&am)[:2]}'; break
    return dict(risk=risk,glob=glob,ntgt=len(tgt),nam=len(am),why=why)
if __name__=='__main__':
    res={}
    for o in sys.argv[1:]:
        try: res[o]=scan(F+o+'.owl')
        except Exception as e: res[o]={'err':str(e)}
        print(o,res[o],flush=True)
