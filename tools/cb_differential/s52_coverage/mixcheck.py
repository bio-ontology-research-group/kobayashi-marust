import json,sys
d=json.load(sys.stdin); bad=0
for c in d['clauses']:
    lits=c['body']+c['head']
    if any(l['kind']=='role' for l in lits): continue
    cs=[l['concept'] for l in lits if l['kind']=='concept']
    if any(x.startswith('__dt__') for x in cs) and any(not x.startswith(('__dt__','Q_')) for x in cs): bad+=1
print('MIX', 'OK' if bad==0 else 'FAIL %d'%bad)
