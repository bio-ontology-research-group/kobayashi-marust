"""Check whether km ofn JSON clauses lie in the Lean CBAlg fragment (guarded, equality-free, nominal-free)."""
import json, sys, collections
def term_kind(t):
    k=t["kind"]
    if k=="var": return ("x",None) if t["name"]=="x" else ("z",t["name"])
    if k=="fun":
        a=t["arg"]
        if a.get("kind")=="var" and a.get("name")=="x": return ("f",t["function"])
        return ("bad","nested")
    return ("bad",k)
def check(cl):
    reasons=[]
    body=cl.get("body",[]); head=cl.get("head",[])
    guards=set(); zvars=set()
    for side,atoms in (("body",body),("head",head)):
        for a in atoms:
            k=a["kind"]
            if k=="concept":
                tk=term_kind(a["term"])
                if tk[0]=="bad": reasons.append("term:"+str(tk[1]))
                if tk[0]=="z": zvars.add(tk[1])
                if side=="body" and tk[0]=="f": reasons.append("fun-in-body")
            elif k=="role":
                s=term_kind(a["source"]); t=term_kind(a["target"])
                if "bad" in (s[0],t[0]): reasons.append("term:bad"); continue
                if s[0]=="x" and t[0]=="x": reasons.append("self-loop"); continue
                if s[0]!="x" and t[0]!="x": reasons.append("role-not-at-x"); continue
                other = t if s[0]=="x" else s
                if other[0]=="z":
                    zvars.add(other[1])
                    if side=="body": guards.add(other[1])
                if side=="body" and other[0]=="f": reasons.append("fun-in-body")
            else:
                reasons.append(k)
    for z in zvars:
        if z not in guards: reasons.append("unguarded-var")
    return reasons
data=json.load(open(sys.argv[1]))
cls=data["clauses"] if isinstance(data,dict) else data
cnt=collections.Counter(); bad=0
for c in cls:
    r=check(c)
    if r:
        bad+=1
        for x in set(r): cnt[x]+=1
print(f"clauses {len(cls)} outside-fragment {bad}", dict(cnt))
