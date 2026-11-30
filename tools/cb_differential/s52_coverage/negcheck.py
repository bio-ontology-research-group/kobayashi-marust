"""Datatype type names (not literals) at negative polarity in KM's clauses: in a body together with
a role atom, or in the body of a role-free clause with a definer head (D(x) -> Q(x)). Realize of
XsdMap/XsdMap2 needs every Neg name to be a literal, so such inputs are covered only given the
datatype-map conditions (as ore_ont_4410, 2837, 8666 in section 4.67)."""
import json,sys
d=json.load(sys.stdin); names=set()
for c in d['clauses']:
    lits=c['body']+c['head']
    bq=[l['concept'] for l in c['body'] if l['kind']=='concept']
    hq=[l['concept'] for l in c['head'] if l['kind']=='concept']
    role=any(l['kind']=='role' for l in c['body'])
    if role or (not any(l['kind']=='role' for l in lits) and any(x.startswith('Q_') for x in hq)):
        for x in bq:
            if x.startswith('__dt__') and not x.startswith('__dt__val__'): names.add(x[:50])
print('NEGTYPE', 'none' if not names else sorted(names)[:4])
