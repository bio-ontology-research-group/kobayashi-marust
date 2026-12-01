"""Refined NN test (session 54).  nnriskL.py's test lets through sources where an
anonymous element reaches a nominal along a role that is not above a filler
role (a nominal under a universal, `ForAll R.{o}`, catches every successor along
any sub-role S of R, which then carries S into o: probe s54_probes/g4), and
sources where a counted role lies above a filler role (merges f(x) = o or
y = o: probes g1, g2).  This test:
  dn  = filler roles closed DOWNWARDS under inclusions (and chain last letters),
  nr  = dn closed upwards,
  ok iff no global nominal, no counted role in nr (no merge into an
  individual), no counted role with its inverse in nr (no NN count), and no
  creation role S (a positive existential / at-least) with S^- in dn (a
  child whose parent would be forced into a nominal)."""
import sys,collections
sys.path.insert(0,'/mnt/data1/leechuck/km-work/cb-algorithm-scratch/s47')
from polscan import tree
F='/mnt/data2/workspaces/leechuck/software/kobayashi-marust/v150-corpus/files/'
def rexp(x):
    if isinstance(x,list) and x[0]=='ObjectInverseOf':
        n,i=rexp(x[1]); return (n,not i)
    return (x,False)
def inv(r): return (r[0],not r[1])
def scan(path):
    tgt=set(); am=set(); cr=set(); glob=False; sub=collections.defaultdict(set)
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
            R=rexp(a[0])
            if pol>=0: tgt.add(R)
            return
        if h=='ObjectSomeValuesFrom':
            R=rexp(a[0])
            if pol>=0: cr.add(R)
            for x in a[1:]: walk(x,pol,R)
            return
        if h=='ObjectAllValuesFrom':
            R=rexp(a[0])
            if pol<=0: cr.add(R)
            for x in a[1:]: walk(x,pol,R)
            return
        if h in('ObjectMinCardinality','ObjectMaxCardinality','ObjectExactCardinality'):
            R=rexp(a[1])
            if (h=='ObjectMaxCardinality' and pol>=0) or (h=='ObjectMinCardinality' and pol<=0) or h=='ObjectExactCardinality': am.add(R)
            if (h=='ObjectMinCardinality' and pol>=0) or (h=='ObjectMaxCardinality' and pol<=0) or h=='ObjectExactCardinality': cr.add(R)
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
            elif h=='SubObjectPropertyOf' and len(a)==2:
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
    down=collections.defaultdict(set)
    for S,Ts in sub.items():
        for T in Ts: down[T].add(S)
    def clo(seed,E):
        seen=set(seed); st=list(seed)
        while st:
            x=st.pop()
            for y in E[x]:
                if y not in seen: seen.add(y); st.append(y)
        return seen
    dn=clo(tgt,down); nr=clo(dn,sub)
    why=[]
    if glob: why.append('global')
    if am & nr: why.append('merge')
    if {inv(T) for T in am} & nr: why.append('NN')
    if {inv(S) for S in cr} & dn: why.append('parent')
    return dict(ok=not why,why=why,ntgt=len(tgt),old_fwd=bool(any(clo({S},sub)&am for S in tgt)))
if __name__=='__main__':
    for o in sys.argv[1:]:
        p=o if o.endswith('fn') else F+o+'.owl'
        try: print(o,scan(p),flush=True)
        except Exception as e: print(o,{'err':str(e)},flush=True)
