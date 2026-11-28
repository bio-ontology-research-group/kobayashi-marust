import random, sys
# layer problem: terms 1..T (order = index), val[t] in values; occurrences (sign,t): sign +1 eq, -1 ineq
# key: (t, 0 for +, 1 for -)
def key(o): return (o[1], 0 if o[0]>0 else 1)
def mx(c): return max(c,key=key)
def closure(S,val):
    S=set(S)
    while True:
        new=set()
        L=list(S)
        for c in L:
            if not c: continue
            # factor
            for o in c:
                for o2 in c:
                    if o[0]>0 and o2[0]>0 and o!=o2 and val[o[1]]==val[o2[1]]:
                        new.add(c-{o})
            m1=mx(c)
            if m1[0]<0: continue
            for d in L:
                if d==c or not d: continue
                m2=mx(d)
                if m2[0]>0:
                    if m2[1]==m1[1] or val[m2[1]]==val[m1[1]]: continue
                else:
                    if val[m2[1]]!=val[m1[1]]: continue
                new.add((c-{m1})|(d-{m2}))
        new={c for c in new if not any(e<=c for e in S)}
        if not new: return S
        for c in new:
            if not any(e<=c for e in S): S.add(c)
        if frozenset() in S: return S
def viol(c,tau,val):
    return not any((o[0]>0 and val[o[1]]==tau) or (o[0]<0 and val[o[1]]!=tau) for o in c)
random.seed(int(sys.argv[1])); T=int(sys.argv[2]); bad=0; tested=0
for it in range(int(sys.argv[3])):
    nv=random.randint(1,T)
    val={t:random.randint(1,nv) for t in range(1,T+1)}
    occ=[(s,t) for s in (1,-1) for t in range(1,T+1)]
    S=set()
    for _ in range(random.randint(1,7)):
        c=frozenset(random.sample(occ,random.randint(1,4)))
        if any((1,t) in c and (-1,t) in c for t in range(1,T+1)): continue
        S.add(c)
    C=closure(S,val)
    if frozenset() in C: continue
    C={c for c in C if not any(e<c for e in C)}
    tested+=1
    Pi=[c for c in C if all(o[0]>0 for o in c)]
    if not Pi: continue
    cs=min(Pi,key=lambda c:key(mx(c)))
    tau=val[mx(cs)[1]]
    vs=[c for c in C if viol(c,tau,val)]
    if vs:
        bad+=1
        if bad<=3: print("rule(a) fails",val,sorted(map(sorted,C)),"tau",tau,"viol",[sorted(c) for c in vs])
        # is there any tau?
        ok=[t for t in list(range(1,nv+1))+[0] if not any(viol(c,t,val) for c in C)]
        if not ok: print("   UNSAT closed set!")
print("tested",tested,"bad",bad)
