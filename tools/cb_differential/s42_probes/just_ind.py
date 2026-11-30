"""For ctx 0 of KM_DUMP_WO dumps: every literal relating two individual classes
(role atom individual--Skolem, equation Skolem--Skolem) must be justified: its two
individuals are connected by individual equations taken from clauses D | a=b with
D a subset of the clause's other literals (body atoms count as negated literals)."""
import re, sys
from collections import defaultdict
def owner(t):
    m=re.fullmatch(r"f\d+\((o\d+)\)",t); return m.group(1) if m else None
def lits(c):
    body,head=c.split(" -> ")
    L=set()
    if body!="T":
        for b in body.split(" & "): L.add(("-",b))
    if head!="F":
        for h in head.split(" | "):
            if "!=" in h: L.add(("-",h.replace("!=","=")))
            else: L.add(("+",h))
    return frozenset(L)
tot=defaultdict(int)
for fn in sys.argv[1:]:
    ctx0=[];p=False
    for l in open(fn,errors="replace"):
        if l.startswith("== ctx"): p=l.startswith("== ctx 0 ")
        elif p and "->" in l: ctx0.append(l.strip())
    cls=[lits(c) for c in set(ctx0)]
    eqcl=[]  # (a,b,D)
    for L in cls:
        for (sg,a) in L:
            m=re.fullmatch(r"(o\d+)=(o\d+)",a)
            if sg=="+" and m: eqcl.append((m.group(1),m.group(2),L-{(sg,a)}))
    def joined(x,y,allowed):
        if x==y: return True, False
        adj=defaultdict(set); usedsk=False
        for a,b,D in eqcl:
            if D<=allowed and not any("f" in x.split("(",1)[1] if "(" in x else x.startswith("f") for _,x in D):
                adj[a].add((b,D)); adj[b].add((a,D))
        seen={x}; st=[x]
        while st:
            u=st.pop()
            for v,D in adj[u]:
                if v not in seen: seen.add(v); st.append(v)
        return y in seen, False
    for L in cls:
        for (sg,a) in L:
            if sg!="+": continue
            pair=None
            em=re.fullmatch(r"(f\d+\(o\d+\)|o\d+)=(f\d+\(o\d+\)|o\d+)",a)
            if em:
                x,y=owner(em.group(1)),owner(em.group(2))
                if x and y: pair=(x,y)
            else:
                rm=re.fullmatch(r"\w+\((.+?),(.+)\)",a)
                if rm:
                    u,v=rm.group(1),rm.group(2)
                    if owner(u) and owner(v): print(fn,"SKSK",L); tot["sksk"]+=1; continue
                    if owner(v) and u.startswith("o"): pair=(u,owner(v))
                    if owner(u) and v.startswith("o"): pair=(owner(u),v)
            if not pair or pair[0]==pair[1]: continue
            tot["checked"]+=1
            ok,_=joined(pair[0],pair[1],L-{(sg,a)})
            if not ok:
                tot["unjustified"]+=1
                fac=any("!=" in x for _,x in L) or any(s=="-" and re.fullmatch(r"f.*=f.*",x) for s,x in L)
                if fac: tot["unjust_with_ineq"]+=1
                print(fn,"UNJUST",a," :: "," | ".join(sorted((s+x) for s,x in L)))
    tot["files"]+=1
print(dict(tot))
