"""usage: km ofn ... | python3 -I dt0check.py
DataTBoxX.TBoxR.dt0: every role-free clause whose atoms are all datatype names (__dt__*) has a
datatype atom in its body (so it holds at a point with no label). Also counts clauses that mix
datatype names with other class names on one term without a role atom (would break AxCl)."""
import json,sys
d=json.load(sys.stdin)
def isdt(c): return c.startswith('__dt__')
bad=0; mixed=0; n=0
for c in d['clauses']:
    lits=c['body']+c['head']
    if any(l['kind']=='role' for l in lits): continue
    cs=[l['concept'] for l in lits if l['kind']=='concept']
    if not cs or not any(isdt(x) for x in cs): continue
    if all(isdt(x) for x in cs):
        n+=1
        if not any(l['kind']=='concept' and isdt(l['concept']) for l in c['body']): bad+=1
    else: mixed+=1
print('DT0', 'OK' if bad==0 else 'FAIL', 'dtclauses=%d nobody=%d mixed=%d'%(n,bad,mixed))
