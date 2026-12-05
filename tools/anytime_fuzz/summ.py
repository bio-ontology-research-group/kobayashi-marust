"""Summary of a fuzz.py output file, per route and stage set. Usage: summ.py OUT.jsonl"""
import json, sys, collections
recs=[json.loads(l) for l in open(sys.argv[1])]
c=collections.Counter(); per=collections.defaultdict(collections.Counter); bad=[]
for r in recs:
    c["ontologies"]+=1
    if r["ref_rc"]!=0: c[f"ref rc {r['ref_rc']}"]+=1; continue
    ref=r["ref"]; c["ref inconsistent" if ref["consistent"]=="0" else ("ref with unsat" if ref["unsat"] else "ref plain")]+=1
    for x in r["runs"]:
        k=("cb" if x["route"].startswith("cb") else x["route"])+"/"+x["stages"]
        p=per[k]; p["runs"]+=1
        if x["rc"]!=0: p[f"refused rc {x['rc']}"]+=1; 
        elif x["mark"].startswith("COMPLETE"): p["complete"]+=1; p["complete differs from route"]+= (x.get("complete_same") is False)
        else:
            p["partial"]+=1
            if x["urc"] in (2,3): p["partial before refusal"]+=1
            if x["urc"]=="timeout": p["partial, route alone times out"]+=1
            if x.get("cb",0): p["used CB snapshots"]+=1
            if x.get("ht",0): p["used tableau snapshots"]+=1
            if x.get("new",0): p["snapshot rows beyond A+B"]+=1
            if x.get("ht_cons"): p["consistency from tableau"]+=1
            if x["cons"]=="1": p["partial claims consistent"]+=1
            if x["subs"]+x["unsat"]>0: p["partial nonempty"]+=1
        x["bad"]=[b for b in x["bad"] if not b.endswith("(unlimited route rc timeout)")]
        if x["bad"]: p["VIOLATIONS"]+=1; bad.append((r["seed"],x))
print(dict(c))
for k,v in sorted(per.items()): print(k, dict(v))
print("violations", len(bad))
for b in bad[:20]: print(b)
