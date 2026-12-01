"""usage: km ofn ... | python3 -I dtcheck2.py
Checks the hypotheses of XsdMap2.realize_xsd2 / dtSound_xsd2 and DataRealXA.AuxOK
(lean/ContextCalculus/CBAlg/XsdMap2.lean, DataRealXA.lean) on KM's clause JSON
(KM_DATA_ASSERTION_AS_CLASS=1 KM_NOMINALS=1 km ofn).  Prints OK or FAIL with reasons.
Names: XSD types of XT (integer, int, nonNegativeInteger, positiveInteger, long, unsignedLong, decimal,
double, float, boolean, string, language, anyURI, dateTime), literals (any space,
language-tagged strings included), DataOneOf, and the helpers __dt__aux__* of KM's linear
form (read as the set of literals that imply them).  Neg = datatype names in a body with a
data role atom (as in s49 dtcheck.py)."""
import json, sys, re, collections
from fractions import Fraction
TYPES = {'integer','int','nonNegativeInteger','positiveInteger','long','unsignedLong','decimal','double','float',
         'boolean','string','language','anyURI','dateTime'}
DECT = {'integer','int','nonNegativeInteger','long','unsignedLong','decimal','positiveInteger',
        'short','byte','unsignedInt','unsignedShort','unsignedByte','negativeInteger','nonPositiveInteger'}
LANG = re.compile(r'^[a-zA-Z]{1,8}(-[a-zA-Z0-9]{1,8})*$')
def lit_value(lex, ty, tag):
    if tag is not None: return ('lstr', lex, tag.lower())
    if ty is None or ty == 'string': return ('str', lex)
    if ty in DECT: return ('dec', Fraction(lex))
    if ty == 'double': return ('dbl', Fraction(lex))
    if ty == 'float': return ('flt', Fraction(lex))
    if ty == 'boolean': return ('bool', lex.strip() in ('true','1'))
    if ty == 'anyURI': return ('uri', lex)
    if ty == 'dateTime': return ('dtm', lex)
    raise ValueError('literal type '+str(ty))
LITRE = re.compile(r'^"((?:[^"\\]|\\.)*)"(?:\^\^xsd:(\w+)|@([\w-]+))?$', re.S)
def parse_lits(s):
    out = []
    for m in re.finditer(r'"((?:[^"\\]|\\.)*)"(?:\^\^xsd:(\w+)|@([\w-]+))?', s, re.S):
        out.append(lit_value(m.group(1), m.group(2), m.group(3)))
    return out
def classify(c):
    b = c[len('__dt__'):]
    if b.startswith('aux__'): return ('aux',)
    if b.startswith('val__'):
        m = LITRE.match(b[5:])
        if not m: raise ValueError('literal '+b[5:40])
        return ('lit', lit_value(m.group(1), m.group(2), m.group(3)))
    if b.startswith('c__DataOneOf('): return ('oneOf', frozenset(parse_lits(b[len('c__DataOneOf('):-1])))
    if b in TYPES: return ('ty', b)
    raise ValueError('datatype '+b[:40])
def dtT(t, v):
    k = v[0]; x = v[1] if len(v) > 1 else None
    if k == 'dec':
        i = x.denominator == 1
        return {'integer': i, 'int': i and -2**31 <= x <= 2**31-1, 'nonNegativeInteger': i and x >= 0,
                'positiveInteger': i and x >= 1,
                'long': i and -2**63 <= x <= 2**63-1, 'unsignedLong': i and 0 <= x <= 2**64-1,
                'decimal': True}.get(t, False)
    return {'dbl': t=='double', 'flt': t=='float', 'bool': t=='boolean', 'uri': t=='anyURI',
            'dtm': t=='dateTime', 'str': t=='string' or (t=='language' and bool(LANG.match(x))),
            'lstr': False}[k]
SPACE = {'integer':'dec','int':'dec','nonNegativeInteger':'dec','positiveInteger':'dec','long':'dec','unsignedLong':'dec',
         'decimal':'dec','double':'dbl','float':'flt','boolean':'bool','string':'str','language':'str',
         'anyURI':'uri','dateTime':'dtm'}
def ext(n):   # finite extension or None
    if n[0] == 'lit': return {n[1]}
    if n[0] in ('oneOf', 'auxm'): return set(n[1])
    return None
def mem(n, v):
    e = ext(n)
    return v in e if e is not None else dtT(n[1], v)
def disjoint(a, b):
    ea, eb = ext(a), ext(b)
    if ea is not None: return not any(mem(b, v) for v in ea)
    if eb is not None: return not any(mem(a, v) for v in eb)
    return SPACE[a[1]] != SPACE[b[1]]
def subset(a, b):
    ea = ext(a)
    if ea is not None: return all(mem(b, v) for v in ea)
    if b[0] != 'ty': return False
    order = {'int': {'int','long','integer','decimal'}, 'long': {'long','integer','decimal'},
             'nonNegativeInteger': {'nonNegativeInteger','integer','decimal'},
             'positiveInteger': {'positiveInteger','nonNegativeInteger','integer','decimal'},
             'unsignedLong': {'unsignedLong','nonNegativeInteger','integer','decimal'},
             'integer': {'integer','decimal'}, 'decimal': {'decimal'}, 'language': {'language','string'}}
    return b[1] in order.get(a[1], {a[1]})
def main():
    d = json.load(sys.stdin)
    dr = set(d.get('data_roles', []))
    fails = []; names = {}; neg = set(); pure = []; other_aux = []
    for cl in d['clauses']:
        b, h = cl['body'], cl['head']
        cs = [a['concept'] for a in b + h if a['kind'] == 'concept' and a['concept'].startswith('__dt__')]
        for c in cs:
            if c not in names:
                try: names[c] = classify(c)
                except ValueError as e: fails.append(str(e))
        if any(a['kind'] == 'role' and a['role'] in dr for a in b):
            for a in b:
                if a['kind'] == 'concept' and a['concept'].startswith('__dt__'): neg.add(a['concept'])
        atoms = b + h
        if atoms and all(a['kind'] == 'concept' and a['concept'].startswith('__dt__') for a in atoms):
            pure.append((tuple(a['concept'] for a in b), tuple(a['concept'] for a in h)))
        elif any(c.startswith('__dt__aux__') for c in cs):
            # AuxOK: outside DT a helper may only be the body of the sort clause H -> __data__
            if not (len(b) == 1 and len(h) == 1 and b[0]['kind'] == 'concept' and
                    b[0]['concept'].startswith('__dt__aux__') and h[0]['kind'] == 'concept' and
                    h[0]['concept'] == '__data__'):
                other_aux.append(str(cl)[:80])
    if fails: print('FAIL', sorted(set(fails))[:5]); return
    if other_aux: fails.append('AuxOK: helper outside DT: ' + other_aux[0])
    aux = {c for c, n in names.items() if n[0] == 'aux'}
    inc = collections.defaultdict(set); clash = set(); cover = collections.defaultdict(list)
    for b, h in pure:
        if len(b) == 1 and len(h) == 1: inc[b[0]].add(h[0])
        if len(b) == 2 and not h: clash.add(frozenset(b))
        if len(b) == 1 and len(h) >= 1: cover[b[0]].append(h)
    # helpers: the literals that imply them (haux) and AuxOK (helpers in heads only of l -> H)
    members = collections.defaultdict(set)
    for b, h in pure:
        for x in h:
            if x in aux:
                if not (len(b) == 1 and len(h) == 1 and b[0] not in aux):
                    fails.append('AuxOK: helper in a head: %s -> %s' % (b, h)); continue
                n = names[b[0]]
                if n[0] != 'lit': fails.append('haux: non-literal implies helper ' + b[0][:40]); continue
                members[x].add(n[1])
    for c in aux: names[c] = ('auxm', frozenset(members[c]))
    # Neg: non-helper literals
    for c in neg:
        if names[c][0] != 'lit': fails.append('Neg not a literal: ' + c[:40])
    # DtSound
    for b, h in pure:
        nb = [names[x] for x in b]; nh = [names[x] for x in h]
        if len(b) == 2 and not h: ok = disjoint(nb[0], nb[1])
        elif len(b) == 1 and len(h) == 1: ok = subset(nb[0], nh[0])
        elif len(b) == 1 and len(h) >= 2:
            vb = ext(nb[0])
            if vb is None and nb[0] == ('ty', 'boolean'): vb = {('bool', True), ('bool', False)}
            ok = vb is not None and all(any(mem(m, v) for m in nh) for v in vb)
        else: ok = False
        if not ok: fails.append('DtSound: clause %s -> %s' % (tuple(x[:30] for x in b), tuple(x[:30] for x in h)))
    nonaux = [c for c in names if c not in aux]
    reach_cache = {}
    def reach(n):   # Reach: reflexive-transitive closure of the inclusion clauses
        if n in reach_cache: return reach_cache[n]
        seen = {n}; todo = [n]
        while todo:
            x = todo.pop()
            for y in inc[x]:
                if y not in seen: seen.add(y); todo.append(y)
        reach_cache[n] = seen
        return seen
    def excl(n1, n2):
        if frozenset((n1, n2)) in clash: return True
        for h1 in reach(n1):
            for h2 in reach(n2):
                if frozenset((h1, h2)) in clash: return True
        return False
    lits = [c for c in nonaux if names[c][0] == 'lit']
    rest = [c for c in nonaux if names[c][0] != 'lit']
    # hexcl: literal pairs grouped by their helper signature (digits), others directly
    sig = collections.defaultdict(list)
    for c in lits: sig[frozenset(x for x in reach(c) if x in aux)].append(c)
    nexcl = 0
    for g in sig.values():
        byval = collections.defaultdict(list)
        for c in g: byval[names[c][1]].append(c)
        vs = list(byval)
        for i in range(len(vs)):
            for j in range(i + 1, len(vs)):
                for c1 in byval[vs[i]]:
                    for c2 in byval[vs[j]]:
                        if not excl(c1, c2): fails.append('hexcl: %s %s' % (c1[:30], c2[:30])); nexcl += 1
                        if nexcl > 3: break
    groups = list(sig.keys())
    # literals in different signature groups: digits must clash (positions with both digits)
    for gi in range(len(groups)):
        for gj in range(gi + 1, len(groups)):
            g1, g2 = groups[gi], groups[gj]
            if not any(frozenset((a, b)) in clash for a in g1 for b in g2):
                # fall back to member-wise check
                for c1 in sig[g1]:
                    for c2 in sig[g2]:
                        if names[c1][1] != names[c2][1] and not excl(c1, c2):
                            fails.append('hexcl: %s %s' % (c1[:30], c2[:30])); break
    for c1 in rest:
        for c2 in nonaux:
            if c1 != c2 and disjoint(names[c1], names[c2]) and not excl(c1, c2):
                fails.append('hexcl: %s %s' % (c1[:30], c2[:30]))
    # hcov, hcovB
    for c in nonaux:
        n = names[c]
        if n[0] == 'oneOf' or n == ('ty', 'boolean'):
            if not any(all(m not in aux and names[m][0] == 'lit' for m in h) for h in cover[c]):
                fails.append('missing cover ' + c[:40])
    # hinj: equal names joined by one or two inclusions
    byname = collections.defaultdict(list)
    for c in nonaux: byname[names[c]].append(c)
    for n, cs in byname.items():
        if len(cs) > 1:
            for c1 in cs:
                for c2 in cs:
                    if c1 != c2 and c2 not in reach(c1):
                        fails.append('hinj: %s %s' % (c1[:30], c2[:30]))
    print(('OK' if not fails else 'FAIL'), 'names=%d aux=%d neg=%d pure=%d' % (len(names), len(aux), len(neg), len(pure)),
          sorted(set(fails))[:6])
main()
