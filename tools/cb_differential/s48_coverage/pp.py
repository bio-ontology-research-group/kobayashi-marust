import json,sys
d=json.load(sys.stdin)
def t(x):
    if x['kind']=='var': return x['name']
    if x['kind']=='fun': return x['function']+'('+t(x['arg'])+')'
    return x.get('name') or x.get('individual') or json.dumps(x)
def a(x):
    k=x['kind']
    if k=='concept': return x['concept']+'('+t(x['term'])+')'
    if k=='role': return x['role']+'('+t(x['source'])+','+t(x['target'])+')'
    if k in('eq','equality'): return t(x['left'])+'≈'+t(x['right'])
    return json.dumps(x)
for c in d['clauses']:
    print(' ∧ '.join(a(x) for x in c['body']),'→',' ∨ '.join(a(x) for x in c['head']))
print({k:(v if len(json.dumps(v))<300 else '...') for k,v in d.items() if k!='clauses'})
