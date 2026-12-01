import json, glob, sys
from collections import defaultdict
# 7203: compare any differing hash variants
seen={}
for f in sorted(glob.glob('diag2/7203.*.json')):
    try: d=json.load(open(f))
    except Exception: continue
    key=(json.dumps(sorted(map(tuple,d['subsumptions']))), tuple(sorted(d['unsatisfiable'])), d['consistent'], d['dropped'])
    seen.setdefault(key,[]).append(f)
vs=list(seen.items())
print('7203 variants',len(vs),[v[1] for v in vs])
if len(vs)>1:
    a=json.loads(vs[0][0][0]); b=json.loads(vs[1][0][0]); A=set(map(tuple,a)); B=set(map(tuple,b))
    print(' graph edges', vs[0][0][4] if False else '', 'onlyA',len(A-B),'onlyB',len(B-A),'unsatA',len(vs[0][0][1]),'unsatB',len(vs[1][0][1]))
    for e in sorted(A-B)[:10]: print('  onlyA',e)
    for e in sorted(B-A)[:10]: print('  onlyB',e)
    print(' unsat diff', set(vs[0][0][1])^set(vs[1][0][1]))
# 15803: compare transitive closures of the two edge sets
def closure_check(E, F):
    # is every edge of F entailed by reachability in E?
    adj=defaultdict(list)
    for s,o in E: adj[s].append(o)
    memo={}
    missing=0; ex=[]
    bysrc=defaultdict(list)
    for s,o in F: bysrc[s].append(o)
    for s,tg in bysrc.items():
        seen={s}; st=[s]
        while st:
            x=st.pop()
            for y in adj.get(x,()):
                if y not in seen: seen.add(y); st.append(y)
        for o in tg:
            if o not in seen and o!='http://www.w3.org/2002/07/owl#Thing':
                missing+=1
                if len(ex)<5: ex.append((s,o))
    return missing, ex
r=json.load(open('diag/ore_ont_15803.ref.json')); c=json.load(open('diag/ore_ont_15803.cand.json'))
R=[tuple(x) for x in r['subsumptions']]; Cc=[tuple(x) for x in c['subsumptions']]
print('15803 ref edges',len(R),'cand edges',len(Cc))
print('15803 cand edges not entailed by ref closure', closure_check(R,Cc))
print('15803 ref edges not entailed by cand closure', closure_check(Cc,R))
