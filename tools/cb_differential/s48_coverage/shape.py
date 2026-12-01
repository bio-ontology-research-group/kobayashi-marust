import json,sys,collections
D='__data__'
d=json.load(sys.stdin)
c=collections.Counter()
def isD(a,t=None): return a['kind']=='concept' and a['concept']==D
for cl in d['clauses']:
    b,h=cl['body'],cl['head']
    hasD_b=any(isD(a) for a in b); hasD_h=any(isD(a) for a in h)
    if any(a['kind']=='concept' and a['concept']=='__object__' for a in h) and not b: c['pin_O']+=1
    if any(a['kind'] not in('concept','role') for a in h) and any(a['kind']=='concept' and a['concept'].startswith('__dt__val') for a in b): c['value_singleton?']+=1
    if not hasD_b and not hasD_h: continue
    if hasD_b and not h and len(b)==2:
        o=[a for a in b if not isD(a)][0]
        c['sort_concept' if o['kind']=='concept' else 'sort_role']+=1
    elif not hasD_b and hasD_h and len(h)==1 and len(b)==1:
        c['dt_or_range_D' ]+=1
    elif hasD_h and not hasD_b:
        c['relativized_head']+=1
    elif hasD_b and h:
        c['D_in_body_with_head']+=1
    else: c['other']+=1
print(json.dumps(dict(c)))
