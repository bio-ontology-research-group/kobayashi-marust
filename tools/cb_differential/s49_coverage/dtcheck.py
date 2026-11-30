"""usage: km ofn ... | python3 -I dtcheck.py
Checks the hypotheses of XsdMap.realize_xsd / dtSound_xsd (lean/ContextCalculus/CBAlg/XsdMap.lean)
on KM's clause JSON: every datatype name maps into the Lean value model (XN), the map is
injective, Neg (datatype names in a body with a data role atom) are string literals, every
disjoint pair has a clash clause, every DataOneOf has a cover clause, and every pure datatype
clause is a valid clash, inclusion or cover. Prints OK or FAIL with the reasons.
The Python mirror of dtT/dtX: decimals as exact fractions, double/float as separate spaces,
strings/URIs by their text, dateTimes by their text, language = RFC 5646-shaped strings."""
import json, sys, re
from fractions import Fraction
TYPES = {'integer','int','nonNegativeInteger','decimal','double','float','boolean','string','language','anyURI','dateTime'}
LANG = re.compile(r'^[a-zA-Z]{1,8}(-[a-zA-Z0-9]{1,8})*$')
def lit_value(lex, ty):
    if ty is None or ty == 'string': return ('str', lex)
    if ty in ('integer','int','nonNegativeInteger','long','short','positiveInteger','decimal'):
        return ('dec', Fraction(lex))
    if ty == 'double': return ('dbl', Fraction(lex))
    if ty == 'float': return ('flt', Fraction(lex))
    if ty == 'boolean': return ('bool', lex in ('true','1'))
    if ty == 'anyURI': return ('uri', lex)
    if ty == 'dateTime': return ('dtm', lex)
    raise ValueError('literal type '+str(ty))
LITRE = re.compile(r'^"((?:[^"\\]|\\.)*)"(?:\^\^xsd:(\w+))?$')
def parse_lits(s):
    out=[]; i=0
    for m in re.finditer(r'"((?:[^"\\]|\\.)*)"(?:\^\^xsd:(\w+)|(@[\w-]+))?', s):
        if m.group(3): raise ValueError('language-tagged literal')
        out.append(lit_value(m.group(1), m.group(2)))
    return out
def name_of(c):
    b = c[len('__dt__'):]
    if b.startswith('val__'):
        m = LITRE.match(b[5:])
        if not m: raise ValueError('literal '+b[5:40])
        return ('lit', lit_value(m.group(1), m.group(2)))
    if b.startswith('c__DataOneOf('):
        return ('oneOf', tuple(parse_lits(b[len('c__DataOneOf('):-1])))
    if b in TYPES: return ('ty', b)
    raise ValueError('datatype '+b[:40])
def dtT(t, v):
    k, x = v
    if t == 'integer': return k=='dec' and x.denominator==1
    if t == 'int': return k=='dec' and x.denominator==1 and -2147483648 <= x <= 2147483647
    if t == 'nonNegativeInteger': return k=='dec' and x.denominator==1 and x >= 0
    if t == 'decimal': return k=='dec'
    if t == 'double': return k=='dbl'
    if t == 'float': return k=='flt'
    if t == 'boolean': return k=='bool'
    if t == 'string': return k=='str'
    if t == 'language': return k=='str' and bool(LANG.match(x))
    if t == 'anyURI': return k=='uri'
    if t == 'dateTime': return k=='dtm'
def dtX(n, v):
    if n[0]=='ty': return dtT(n[1], v)
    if n[0]=='lit': return v == n[1]
    return v in n[1]
SPACE={'integer':'dec','int':'dec','nonNegativeInteger':'dec','decimal':'dec','double':'dbl','float':'flt','boolean':'bool','string':'str','language':'str','anyURI':'uri','dateTime':'dtm'}
def vals(n):  # finite extension or None
    if n[0]=='lit': return {n[1]}
    if n[0]=='oneOf': return set(n[1])
    return None
def disjoint(a, b):
    va, vb = vals(a), vals(b)
    if va is not None: return not any(dtX(b, v) for v in va)
    if vb is not None: return not any(dtX(a, v) for v in vb)
    return SPACE[a[1]] != SPACE[b[1]]   # two types: same space always share 0/"a"/... (wit of helly_x)
def subset(a, b):
    va = vals(a)
    if va is not None: return all(dtX(b, v) for v in va)
    if b[0] != 'ty': return False
    order = {'int':{'int','integer','decimal'},'nonNegativeInteger':{'nonNegativeInteger','integer','decimal'},
             'integer':{'integer','decimal'},'decimal':{'decimal'},'language':{'language','string'}}
    return b[1] in order.get(a[1], {a[1]})
def main():
    d = json.load(sys.stdin)
    dr = set(d.get('data_roles', []))
    fails = []; names = {}; neg = set(); pure = []
    for cl in d['clauses']:
        b, h = cl['body'], cl['head']
        for a in b + h:
            if a['kind']=='concept' and a['concept'].startswith('__dt__'):
                try: names[a['concept']] = name_of(a['concept'])
                except ValueError as e: fails.append(str(e))
        if any(a['kind']=='role' and a['role'] in dr for a in b):
            for a in b:
                if a['kind']=='concept' and a['concept'].startswith('__dt__'): neg.add(a['concept'])
        atoms = b + h
        if atoms and all(a['kind']=='concept' and a['concept'].startswith('__dt__') for a in atoms):
            pure.append(([a['concept'] for a in b], [a['concept'] for a in h]))
    if fails: print('FAIL', sorted(set(fails))[:5]); return
    # injectivity
    inv = {}
    for c, n in names.items():
        if n in inv.values() and inv.get(c) != n:
            fails.append('not injective: '+c[:40])
        inv[c] = n
    for c in neg:
        n = names[c]
        if not (n[0]=='lit' and n[1][0]=='str'): fails.append('Neg not a string literal: '+c[:40])
    clash = {(tuple(b)) for b, h in pure if len(b)==2 and not h}
    cover = {b[0]: h for b, h in pure if len(b)==1 and len(h)>=2}
    for b, h in pure:
        nb = [names[x] for x in b]; nh = [names[x] for x in h]
        if len(b)==2 and not h: ok = disjoint(nb[0], nb[1])
        elif len(b)==1 and len(h)==1: ok = subset(nb[0], nh[0])
        elif len(b)==1 and len(h)>=1:
            vb = vals(nb[0])
            if vb is None and nb[0]==('ty','boolean'): vb = {('bool',True),('bool',False)}
            ok = vb is not None and all(any(dtX(m, v) for m in nh) for v in vb)
        else: ok = False
        if not ok: fails.append('clause not valid/shape: %s -> %s' % (b, h))
    cs = sorted(names)
    for i, a in enumerate(cs):
        for bb in cs[i:]:
            if disjoint(names[a], names[bb]) and (a, bb) not in clash and (bb, a) not in clash:
                fails.append('missing clash %s %s' % (a[:30], bb[:30]))
        if names[a][0]=='oneOf':
            h = cover.get(a)
            if not h or not all(names[m][0]=='lit' and names[m][1] in names[a][1] for m in h):
                fails.append('missing cover '+a[:40])
    print(('OK' if not fails else 'FAIL'), 'names=%d neg=%d pure=%d' % (len(names), len(neg), len(pure)), sorted(set(fails))[:6])
main()
