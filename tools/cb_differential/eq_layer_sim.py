import random, itertools, sys
N=int(sys.argv[2]) if len(sys.argv)>2 else 4  # terms 0..N-1, 0=y
def norm(k,a,b):
    return (k,max(a,b),min(a,b))
def key(l): k,s,t=l; return (s,t,0 if k=='E' else 1)
def filt(c):
    out=set()
    for l in c:
        k,s,t=l
        if s==t:
            if k=='E': return None
            continue
        out.add(l)
    return frozenset(out)
def mx(c): return max(c,key=key) if c else None
def infer(S):
    new=set()
    for c1 in S:
        if not c1: continue
        m1=mx(c1)
        # factor
        for l in c1:
            for l2 in c1:
                if l[0]=='E' and l2[0]=='E' and l!=l2 and l[1]==l2[1]:
                    r=filt((c1-{l})|{norm('N',l[2],l2[2])})
                    if r is not None: new.add(r)
        if m1[0]!='E': continue
        _,s,t=m1
        for c2 in S:
            if c2==c1 or not c2: continue
            m2=mx(c2)
            k2,s2,t2=m2
            if s2!=s: continue
            if k2=='E' and t2==t: continue
            rew=norm(k2,t,t2)
            r=filt((c2-{m2})|{rew}|(c1-{m1}))
            if r is not None: new.add(r)
    return new
def subsumed(c,S): return any(d<=c for d in S)
def saturate(S):
    S=set(S)
    while True:
        new=[c for c in infer(S) if not subsumed(c,S)]
        if not new: return S
        for c in new:
            if not subsumed(c,S): S.add(c)
        if frozenset() in S: return S
def partitions(n):
    if n==0: yield []; return
    for p in partitions(n-1):
        for i in range(len(p)): yield p[:i]+[p[i]+[n-1]]+p[i+1:]
        yield p+[[n-1]]
def sat(S):
    for p in partitions(N):
        cls={x:i for i,b in enumerate(p) for x in b}
        def tv(l):
            k,s,t=l; e=cls[s]==cls[t]; return e if k=='E' else not e
        if all(any(tv(l) for l in c) for c in S): return True
    return False
random.seed(int(sys.argv[1]))
lits=[norm(k,a,b) for k in 'EN' for a in range(N) for b in range(a)]
for it in range(20000):
    S=set()
    for _ in range(random.randint(2,6)):
        c=filt(random.sample(lits,random.randint(1,3)))
        if c: S.add(c)
    T=saturate(S)
    if frozenset() not in T and not sat(S):
        print("COUNTEREXAMPLE",sorted(map(sorted,S)))
        print(" saturated:",sorted(map(sorted,T)))
        break
else: print("none found")
