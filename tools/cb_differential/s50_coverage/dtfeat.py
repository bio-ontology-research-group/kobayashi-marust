"""usage: km ofn ... | python3 -I dtfeat.py : features of KM's datatype clauses (JSON line)"""
import json, sys, re, collections
d = json.load(sys.stdin)
dr = set(d.get('data_roles', []))
names = set(); neg = set(); pure = []
for cl in d['clauses']:
    b, h = cl['body'], cl['head']
    for a in b + h:
        if a['kind']=='concept' and a['concept'].startswith('__dt__'): names.add(a['concept'])
    if any(a['kind']=='role' and a['role'] in dr for a in b):
        for a in b:
            if a['kind']=='concept' and a['concept'].startswith('__dt__'): neg.add(a['concept'])
    atoms = b + h
    if atoms and all(a['kind']=='concept' and a['concept'].startswith('__dt__') for a in atoms):
        pure.append((tuple(a['concept'] for a in b), tuple(a['concept'] for a in h)))
def kind(c):
    x = c[6:]
    if x.startswith('val__'):
        m = re.search(r'\^\^xsd:(\w+)$', x)
        if re.search(r'"@[\w-]+$', x): return 'lit:lang'
        return 'lit:'+(m.group(1) if m else 'plain')
    if x.startswith('aux__digit'): return 'aux:digit'
    if x.startswith('aux__profile'): return 'aux:profile'
    if x.startswith('aux__'): return 'aux:other'
    if x.startswith('c__DataOneOf('): return 'oneOf'
    if x.startswith('c__'): return 'complex:'+x[3:20]
    return 'ty:'+x
out = {'kinds': dict(collections.Counter(kind(c) for c in names)),
       'negkinds': dict(collections.Counter(kind(c) for c in neg)),
       'covers': [ (b[0][6:30], len(h)) for b,h in pure if len(b)==1 and len(h)>=2 and kind(b[0]) in ('ty:boolean',) ][:3],
       'oneOf1': sum(1 for c in names if kind(c)=='oneOf' and c.count('"')==2),
       'oneOf1cover': sum(1 for b,h in pure if len(b)==1 and kind(b[0])=='oneOf' and b[0].count('"')==2 and len(h)>=1)}
print(json.dumps(out))
