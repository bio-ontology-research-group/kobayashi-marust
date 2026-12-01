"""Refined inert-nominal-edge test (see inert.py). An edge x -R-> o (R in U) may be added for every
element x of a class C with C ⊑ ∃S.{o}; allowed readings:
 forward at x: ∀R.D at any position if D(o) is asserted (D a class name) or D=⊤; ∃R.⊤ at negative polarity.
 backward at o: ∀R⁻.D only top-level unconditional (⊤ ⊑ ∀R⁻.D, Domain(R,D)); ∃R⁻.D ⊑ E (any D) only if E(o) asserted
   (top-level SubClassOf / Range(R,E)).
Everything else that reads U-roles (counting, chains, transitivity, Self, negative assertions, nominal at
negative polarity, functional) is bad."""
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
def istop(f): return isinstance(f,str) and f in TOP
def scan(path):
    axs=[]
    for line in open(path,encoding='utf-8',errors='replace'):
        line=line.strip()
        if not line or line.startswith(('Prefix','Ontology','Declaration','Import','Annotation',')')): continue
        for n in tree(line):
            if isinstance(n,list): axs.append([x for x in n if not(isinstance(x,list) and x[0]=='Annotation')])
    sub=collections.defaultdict(set); tgt=collections.defaultdict(set); uses=[]; asserted=collections.defaultdict(set)
    other_nom=[]
    for n in axs:
        if n[0]=='ClassAssertion' and len(n)==3 and isinstance(n[1],str): asserted[n[2]].add(n[1])
    # uses: (R, kind, pol, filler, top) ; top = axiom-level position (directly the superclass of ⊤ or Domain/Range)
    def walk(n,pol,top=False):
        if not isinstance(n,list): return
        h=n[0]; a=n[1:]
        if h=='ObjectOneOf': other_nom.append(pol); return
        if h=='ObjectHasValue':
            R=rexp(a[0])
            if pol==1: tgt[R].add(a[1])
            else: other_nom.append(pol)
            return
        if h in('ObjectSomeValuesFrom','ObjectAllValuesFrom'):
            R=rexp(a[0]); f=a[1]
            if h=='ObjectSomeValuesFrom' and isinstance(f,list) and f[0]=='ObjectOneOf' and pol==1 and all(isinstance(x,str) for x in f[1:]):
                for o in f[1:]: tgt[R].add(o)
                return
            uses.append((R,'some' if h=='ObjectSomeValuesFrom' else 'all',pol,f,top))
            walk(f,pol)
            return
        if h in('ObjectMinCardinality','ObjectMaxCardinality','ObjectExactCardinality'):
            uses.append((rexp(a[1]),'card',0,None,False))
            for x in a[2:]: walk(x,0)
            return
        if h=='ObjectHasSelf': uses.append((rexp(a[0]),'self',0,None,False)); return
        if h=='ObjectComplementOf':
            for x in a: walk(x,-pol)
            return
        for x in a: walk(x,pol)
    for n in axs:
        h=n[0]; a=n[1:]
        if h=='SubClassOf' and len(a)>=2:
            walk(a[0],-1); walk(a[1],1,top=istop(a[0]))
            # ∃R⁻.D ⊑ E with E a class name: record target class for backward-some
            if isinstance(a[0],list) and a[0][0]=='ObjectSomeValuesFrom' and isinstance(a[1],str):
                uses.append((rexp(a[0][1]),'someimp',-1,a[1],True))
        elif h in('EquivalentClasses','DisjointUnion'):
            for x in a: walk(x,0)
        elif h=='DisjointClasses':
            for x in a: walk(x,-1)
        elif h=='ClassAssertion' and a: walk(a[0],1)
        elif h=='ObjectPropertyDomain' and len(a)>=2:
            R=rexp(a[0]); uses.append((R,'some',-1,'owl:Thing',True)); uses.append((inv(R),'all',1,a[1],True)); walk(a[1],1)
        elif h=='ObjectPropertyRange' and len(a)>=2:
            R=rexp(a[0]); uses.append((R,'all',1,a[1],True)); uses.append((inv(R),'someimp',-1,a[1],True)); walk(a[1],1)
        elif h=='SubObjectPropertyOf' and len(a)==2:
            if isinstance(a[0],list) and a[0][0]=='ObjectPropertyChain':
                for r in a[0][1:]: uses.append((rexp(r),'chain',0,None,False))
                uses.append((rexp(a[1]),'chain',0,None,False))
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
            uses.append((rexp(a[0]),h,0,None,False))
        elif h=='DisjointObjectProperties':
            for r in a: uses.append((rexp(r),h,0,None,False))
        elif h=='NegativeObjectPropertyAssertion':
            uses.append((rexp(a[0]),'negassert',0,None,False))
    def ups(S):
        seen={S}; st=[S]
        while st:
            x=st.pop()
            for y in sub[x]:
                if y not in seen: seen.add(y); st.append(y)
        return seen
    # targets per role in U
    T=collections.defaultdict(set)
    for S,os in tgt.items():
        for R in ups(S): T[R]|=os
    bad=[]
    if any(p>=0 for p in other_nom) : bad.append('nom-other+')
    if any(p<=0 for p in other_nom) : bad.append('nom-other-')
    for (R,k,pol,f,top) in uses:
        if R in T:  # forward reading at x, targets T[R]
            os=T[R]
            if k=='all' and pol>=0 and not istop(f):
                if not(isinstance(f,str) and all(f in asserted[o] for o in os)): bad.append(('all+',R,str(f)[:60]))
            if k=='all' and pol<0: pass
            if k=='some' and pol<=0 and not istop(f): bad.append(('some-',R))
            if k in('card','self','chain','negassert') or k.endswith('Property'): bad.append((k,R))
        Ri=inv(R)
        if Ri in T:  # reading from o's side
            os=T[Ri]
            if k=='all' and pol>=0 and not istop(f) and not top: bad.append(('all+inv',R))
            if k=='some' and pol<=0: bad.append(('some-inv',R))
            if k=='someimp':
                if not(isinstance(f,str) and all(f in asserted[o] for o in os)): bad.append(('someimp-inv',R,str(f)[:60]))
            if k in('card','self','chain','negassert') or k.endswith('Property'): bad.append((k+'-inv',R))
    return dict(ntgt=sum(len(v) for v in tgt.values()),bad=len(bad),ex=bad[:4])
if __name__=='__main__':
    for o in sys.argv[1:]:
        r=scan(F+o+'.owl'); print(o,r,flush=True)
