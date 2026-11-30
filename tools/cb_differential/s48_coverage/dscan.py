import json,sys,collections
D='__data__'
d=json.load(sys.stdin)
dr=set(d.get('data_roles',[]))
c=collections.Counter(); neg=set(); names=set(); eqs=0
def isD(a): return a['kind']=='concept' and a['concept']==D
for cl in d['clauses']:
    b,h=cl['body'],cl['head']
    for a in b+h:
        if a['kind']=='concept' and a['concept'].startswith('__dt__'): names.add(a['concept'])
        if a['kind'] not in ('concept','role'): eqs+=1
    # negative-polarity dt names: dt(y) in a body together with a data role atom
    if any(a['kind']=='role' and a['role'] in dr for a in b):
        for a in b:
            if a['kind']=='concept' and a['concept'].startswith('__dt__'): neg.add(a['concept'])
    hb=any(isD(a) for a in b); hh=any(isD(a) for a in h)
    if hb and h: c['D_in_body_with_head']+=1
print(json.dumps({'shape':dict(c),'eq_atoms':eqs,'ndt':len(names),'neg':sorted(neg)[:8],'nneg':len(neg),'dts':sorted(n for n in names if not n.startswith('__dt__val'))}))
