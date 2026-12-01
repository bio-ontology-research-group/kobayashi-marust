"""Inert nominal edges: can every positive nominal filler be replaced by owl:Thing?
U = roles S with a positive nominal filler, closed upward under the role hierarchy (inverses tracked).
Bad uses of R in U (forward) or of R^- (backward): see why strings."""
import sys,collections
sys.path.insert(0,'/mnt/data1/leechuck/km-work/cb-algorithm-scratch/s47')
from polscan import tree
F='/mnt/data2/workspaces/leechuck/software/kobayashi-marust/v150-corpus/files/'
TOP={'owl:Thing','<http://www.w3.org/2002/07/owl#Thing>'}
def rexp(x):
    if isinstance(x,list) and x[0]=='ObjectInverseOf':
        n,i=rexp(x[1]); return (n,not i)
    return (x,False)
def inv(r): return (r[0],not r[1])
def isnom(n): return isinstance(n,list) and n[0]=='ObjectOneOf'
def scan(path):
    axs=[]
    for line in open(path,encoding='utf-8',errors='replace'):
        line=line.strip()
        if not line or line.startswith(('Prefix','Ontology','Declaration','Import','Annotation',')')): continue
        for n in tree(line):
            if isinstance(n,list): axs.append([x for x in n if not(isinstance(x,list) and x[0]=='Annotation')])
    sub=collections.defaultdict(set); tgt=set(); uses=[]  # uses: (role, kind, pol, filler_is_top, filler_is_nom)
    def walk(n,pol):
        if not isinstance(n,list): return
        h=n[0]; a=n[1:]
        if h=='ObjectOneOf': uses.append((None,'oneof',pol,False,True)); return
        if h=='ObjectHasValue':
            R=rexp(a[0]); uses.append((R,'some',pol,False,True))
            if pol>=0: tgt.add(R)
            return
        if h in('ObjectSomeValuesFrom','ObjectAllValuesFrom'):
            R=rexp(a[0]); f=a[1]
            fnom=isnom(f); ftop=(isinstance(f,str) and f in TOP)
            uses.append((R,'some' if h=='ObjectSomeValuesFrom' else 'all',pol,ftop,fnom))
            if fnom and pol>=0 and h=='ObjectSomeValuesFrom': tgt.add(R)
            if not fnom: walk(f,pol)
            elif h=='ObjectAllValuesFrom' or pol<=0: uses.append((R,'nomother',pol,False,True))
            return
        if h in('ObjectMinCardinality','ObjectMaxCardinality','ObjectExactCardinality'):
            R=rexp(a[1]); uses.append((R,'card',pol,False,False))
            for x in a[2:]: walk(x,0)
            return
        if h=='ObjectHasSelf': uses.append((rexp(a[0]),'self',pol,False,False)); return
        if h=='ObjectComplementOf':
            for x in a: walk(x,-pol)
            return
        for x in a: walk(x,pol)
    for n in axs:
        h=n[0]; a=n[1:]
        if h=='SubClassOf' and len(a)>=2: walk(a[0],-1); walk(a[1],1)
        elif h in('EquivalentClasses','DisjointUnion'):
            for x in a: walk(x,0)
        elif h=='DisjointClasses':
            for x in a: walk(x,-1)
        elif h=='ClassAssertion' and a: walk(a[0],1)
        elif h=='ObjectPropertyDomain' and len(a)>=2:
            R=rexp(a[0]); uses.append((R,'some',-1,True,False)); walk(a[1],1)
        elif h=='ObjectPropertyRange' and len(a)>=2:
            R=rexp(a[0]); ftop=isinstance(a[1],str) and a[1] in TOP; uses.append((R,'all',1,ftop,False)); walk(a[1],1)
        elif h=='SubObjectPropertyOf' and len(a)==2:
            if isinstance(a[0],list) and a[0][0]=='ObjectPropertyChain':
                for r in a[0][1:]: uses.append((rexp(r),'chain',0,False,False))
                uses.append((rexp(a[1]),'chain',0,False,False))
            else:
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
        elif h in('TransitiveObjectProperty','FunctionalObjectProperty','InverseFunctionalObjectProperty','ReflexiveObjectProperty','IrreflexiveObjectProperty','AsymmetricObjectProperty'):
            uses.append((rexp(a[0]),h,0,False,False))
        elif h=='DisjointObjectProperties':
            for r in a: uses.append((rexp(r),h,0,False,False))
        elif h=='NegativeObjectPropertyAssertion':
            uses.append((rexp(a[0]),'negassert',0,False,False))
        elif h=='ObjectPropertyAssertion': pass
    def ups(S):
        seen={S}; st=[S]
        while st:
            x=st.pop()
            for y in sub[x]:
                if y not in seen: seen.add(y); st.append(y)
        return seen
    U=set()
    for S in tgt: U|=ups(S)
    Ui={inv(R) for R in U}
    bad=[]
    for (R,k,pol,ftop,fnom) in uses:
        if R is None:
            if pol>=0: bad.append('global-oneof')
            continue
        if R in U:  # forward use x->o
            if k=='all' and pol>=0 and not ftop: bad.append(('all+',R))
            if k=='some' and pol<=0 and not ftop and not fnom: bad.append(('some-',R))
            if k=='some' and pol<=0 and fnom: bad.append(('nom-',R))
            if k=='nomother': bad.append(('nomother',R))
            if k in('card','self','chain','negassert') or k.endswith('Property') or k=='DisjointObjectProperties': bad.append((k,R))
        if R in Ui:  # backward use o->x
            if k=='all' and pol>=0 and not ftop: bad.append(('all+inv',R))
            if k=='all' and pol>=0 and ftop: pass
            if k=='some' and pol<=0: bad.append(('some-inv',R))
            if k in('card','self','chain','negassert') or k.endswith('Property') or k=='DisjointObjectProperties': bad.append((k+'-inv',R))
    return dict(ntgt=len(tgt),nU=len(U),bad=len(bad),ex=bad[:3])
if __name__=='__main__':
    for o in sys.argv[1:]:
        r=scan(F+o+'.owl'); print(o,r,flush=True)
