#!/usr/bin/env python3
"""Short human-readable derivation of a witness from its justification J.

  derive.py J.ofn QUERY A B      (QUERY: sub | unsat | inconsistent)

Prints J in description-logic notation and, when a small set of sound rules (subclass
chaining, conjunction, existential successors with universal, range and inverse
propagation, role hierarchy and transitivity, domain, disjointness, complement clash,
ABox assertions) reaches the witness, a numbered derivation. Reasoning by cases
(disjunction on the left of a clash, cardinalities, datatypes, nominals) is not covered;
then only J is printed and the derivation is left to the reasoner checks.
"""
import re, sys

TOP, BOT = "owl:Thing", "owl:Nothing"


def tokens(s):
    i = 0
    while i < len(s):
        c = s[i]
        if c.isspace():
            i += 1
        elif c == '#' and (i == 0 or s[i - 1] == '\n'):
            j = s.find('\n', i); i = len(s) if j < 0 else j
        elif c in '()':
            yield c; i += 1
        elif c == '<':
            j = s.index('>', i); yield s[i:j + 1]; i = j + 1
        elif c == '"':
            j = i + 1
            while s[j] != '"':
                j += 2 if s[j] == '\\' else 1
            j += 1
            while j < len(s) and not s[j].isspace() and s[j] not in '()':
                j += 1
            yield s[i:j]; i = j
        else:
            j = i
            while j < len(s) and not s[j].isspace() and s[j] not in '()':
                j += 1
            yield s[i:j]; i = j


def parse(s):
    toks = list(tokens(s)); pos = 0

    def node():
        nonlocal pos
        t = toks[pos]; pos += 1
        if pos < len(toks) and toks[pos] == '(':
            pos += 1; args = []
            while toks[pos] != ')':
                args.append(node())
            pos += 1
            return (t,) + tuple(args)
        return t
    out = []
    while pos < len(toks):
        out.append(node())
    return out


def short(i):
    if i.startswith('<'):
        i = i[1:-1]
        if i == "http://www.w3.org/2002/07/owl#Thing": return TOP
        if i == "http://www.w3.org/2002/07/owl#Nothing": return BOT
        return re.split(r'[#/]', i.rstrip('/#'))[-1] or i
    return i.split(':', 1)[1] if ':' in i and not i.startswith('owl:') else i


def disp(n):
    if '://' in n or n.startswith('urn:') or n.startswith('file:') or ('/' in n and ':' in n):
        return re.split(r'[#/]', n.rstrip('/#'))[-1] or n
    return n.split(':', 1)[1] if ':' in n else n


PREFIX = {}


def iri(i):
    if i.startswith('<'):
        i = i[1:-1]
    elif ':' in i and i.split(':', 1)[0] + ':' in PREFIX:
        p, l = i.split(':', 1); i = PREFIX[p + ':'] + l
    return {"http://www.w3.org/2002/07/owl#Thing": TOP, "http://www.w3.org/2002/07/owl#Nothing": BOT}.get(i, i)


def ce(t):
    """class / role expression tree -> hashable normal form"""
    if isinstance(t, str):
        return ('C', iri(t))
    k = t[0]
    if k == 'ObjectIntersectionOf': return ('and', frozenset(ce(x) for x in t[1:]))
    if k == 'ObjectUnionOf': return ('or', frozenset(ce(x) for x in t[1:]))
    if k == 'ObjectComplementOf': return ('not', ce(t[1]))
    if k == 'ObjectSomeValuesFrom': return ('some', role(t[1]), ce(t[2]))
    if k == 'ObjectAllValuesFrom': return ('all', role(t[1]), ce(t[2]))
    if k == 'ObjectHasValue': return ('some', role(t[1]), ('nom', iri(t[2])))
    if k == 'ObjectOneOf' and len(t) == 2: return ('nom', iri(t[1]))
    if k in ('ObjectMinCardinality', 'ObjectExactCardinality', 'ObjectMaxCardinality'):
        f = ce(t[3]) if len(t) > 3 else ('C', TOP)
        return ({'ObjectMinCardinality': 'min', 'ObjectExactCardinality': 'exact', 'ObjectMaxCardinality': 'max'}[k],
                int(t[1]), role(t[2]), f)
    if k in ('DataSomeValuesFrom', 'DataHasValue', 'DataMinCardinality', 'DataExactCardinality'):
        if k in ('DataMinCardinality', 'DataExactCardinality'):
            return ('dcard', k, int(t[1]), iri(t[2]), render(t[3]) if len(t) > 3 else '')
        return ('dsome', iri(t[1]), render(t[2]), k)
    return ('other', render(t))


def render(t):
    if isinstance(t, str):
        return disp(iri(t)) if not t.startswith('"') else t
    return t[0] + '(' + ' '.join(render(x) for x in t[1:]) + ')'


def role(t):
    if isinstance(t, str): return ('r', iri(t))
    if t[0] == 'ObjectInverseOf': return inv(role(t[1]))
    return ('r?', str(t))


def inv(r):
    return ('inv', r[1]) if r[0] == 'r' else ('r', r[1])


def show(c, top=True):
    k = c[0]
    if k == 'C': return disp(c[1]) if c[1] not in (TOP, BOT) else ('⊤' if c[1] == TOP else '⊥')
    if k == 'and': return ('' if top else '(') + ' ⊓ '.join(sorted(show(x, False) for x in c[1])) + ('' if top else ')')
    if k == 'or': return ('' if top else '(') + ' ⊔ '.join(sorted(show(x, False) for x in c[1])) + ('' if top else ')')
    if k == 'not': return '¬' + show(c[1], False)
    if k == 'some': return f"∃{showr(c[1])}.{show(c[2], False)}"
    if k == 'all': return f"∀{showr(c[1])}.{show(c[2], False)}"
    if k == 'nom': return '{' + disp(c[1]) + '}'
    if k == 'dany': return f"∃{disp(c[1])}.⊤ᴰ"
    if k in ('min', 'exact', 'max'):
        return f"{dict(min='≥', exact='=', max='≤')[k]}{c[1]} {showr(c[2])}" + ('' if c[3] == T else '.' + show(c[3], False))
    if k == 'dsome':
        return f"∃{disp(c[1])}.{c[2]}" if c[3] == 'DataSomeValuesFrom' else f"∃{disp(c[1])}.{{{c[2]}}}"
    if k == 'dcard':
        return f"{'≥' if c[1] == 'DataMinCardinality' else '='}{c[2]} {disp(c[3])}" + (f".{c[4]}" if c[4] else '')
    return c[1]


def showr(r):
    n = disp(r[1])
    return n + '⁻' if r[0] == 'inv' else n


T, B_ = ('C', TOP), ('C', BOT)
dsub = []


def main():
    path, q, A, B = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4] if len(sys.argv) > 4 else ''
    text = open(path).read()
    for m in re.finditer(r'Prefix\(\s*([^=\s]*:)\s*=\s*<([^>]*)>\s*\)', text):
        PREFIX[m.group(1)] = m.group(2)
    PREFIX.pop('owl:', None)
    body = text[text.index('Ontology('):]
    onto = parse(body)[0]
    axioms = [a for a in onto[1:] if isinstance(a, tuple) and a[0] not in ('Declaration', 'Prefix', 'Annotation', 'AnnotationAssertion')]
    gci, subrole, trans, inds, links, lines, unsupported = [], [], set(), {}, [], [], []
    global dsub
    for n, a in enumerate(axioms, 1):
        k = a[0]
        args = [x for x in a[1:] if not (isinstance(x, tuple) and x[0] == 'Annotation')]
        lab = f"({n})"
        if k == 'SubClassOf':
            l, r = ce(args[0]), ce(args[1]); gci.append((l, r, lab)); lines.append(f"{lab} {show(l)} ⊑ {show(r)}")
        elif k == 'EquivalentClasses':
            cs = [ce(x) for x in args]
            for x in cs:
                for y in cs:
                    if x != y: gci.append((x, y, lab))
            lines.append(f"{lab} " + ' ≡ '.join(show(x) for x in cs))
        elif k == 'DisjointClasses':
            cs = [ce(x) for x in args]
            for i in range(len(cs)):
                for j in range(i + 1, len(cs)):
                    gci.append((('and', frozenset([cs[i], cs[j]])), B_, lab))
            lines.append(f"{lab} " + ' , '.join(show(x) for x in cs) + " are disjoint")
        elif k == 'ObjectPropertyDomain':
            r, c = role(args[0]), ce(args[1]); gci.append((('some', r, T), c, lab)); lines.append(f"{lab} domain({showr(r)}) = {show(c)}  i.e. ∃{showr(r)}.⊤ ⊑ {show(c)}")
        elif k == 'ObjectPropertyRange':
            r, c = role(args[0]), ce(args[1]); gci.append((T, ('all', r, c), lab)); lines.append(f"{lab} range({showr(r)}) = {show(c)}  i.e. ⊤ ⊑ ∀{showr(r)}.{show(c)}")
        elif k == 'SubObjectPropertyOf' and isinstance(args[0], str) or (k == 'SubObjectPropertyOf' and args[0][0] == 'ObjectInverseOf'):
            r, s = role(args[0]), role(args[1]); subrole.append((r, s, lab)); lines.append(f"{lab} {showr(r)} ⊑ {showr(s)}")
        elif k == 'InverseObjectProperties':
            r, s = role(args[0]), role(args[1]); subrole += [(r, inv(s), lab), (s, inv(r), lab)]; lines.append(f"{lab} {showr(r)} ≡ {showr(s)}⁻")
        elif k == 'EquivalentObjectProperties':
            rs = [role(x) for x in args]
            for x in rs:
                for y in rs:
                    if x != y: subrole.append((x, y, lab))
            lines.append(f"{lab} " + ' ≡ '.join(showr(x) for x in rs))
        elif k == 'TransitiveObjectProperty':
            r = role(args[0]); trans.add((r, lab)); lines.append(f"{lab} {showr(r)} is transitive")
        elif k == 'SymmetricObjectProperty':
            r = role(args[0]); subrole.append((r, inv(r), lab)); lines.append(f"{lab} {showr(r)} is symmetric")
        elif k == 'DataPropertyDomain':
            d, c = iri(args[0]), ce(args[1]); gci.append((('dany', d), c, lab)); lines.append(f"{lab} domain({disp(d)}) = {show(c)}")
        elif k == 'SubDataPropertyOf':
            dsub.append((iri(args[0]), iri(args[1]), lab)); lines.append(f"{lab} {disp(iri(args[0]))} ⊑ {disp(iri(args[1]))}")
        elif k == 'ClassAssertion':
            c, i = ce(args[0]), iri(args[1]); inds.setdefault(i, []).append((c, lab)); lines.append(f"{lab} {show(c)}({short(args[1])})")
        elif k == 'ObjectPropertyAssertion':
            r, x, y = role(args[0]), iri(args[1]), iri(args[2]); links.append((x, r, y, lab)); inds.setdefault(x, []); inds.setdefault(y, [])
            lines.append(f"{lab} {showr(r)}({short(args[1])}, {short(args[2])})")
        else:
            lines.append(f"({n}) {k}(...)  [not used by the rules below]"); unsupported.append(k)
    print("Justification J in DL notation:")
    for l in lines:
        print("  " + l)
    res = derive(q, A, B, gci, subrole, trans, inds, links)
    if res:
        print("\nDerivation:")
        for l in res:
            print("  " + l)
    else:
        print("\nNo short rule-based derivation generated (needs reasoning by cases, cardinalities,"
              " datatypes or nominals); entailment and minimality rest on the reasoner checks.")


def derive(q, A, B, gci, subrole, trans, inds, links):
    # role hierarchy closure with provenance
    rsup = {}

    def supers(r):
        if r not in rsup:
            seen = {r: None}; st = [r]
            while st:
                x = st.pop()
                for a, b, lab in subrole:
                    for (p, s) in ((a, b), (inv(a), inv(b))):
                        if p == x and s not in seen:
                            seen[s] = (x, lab); st.append(s)
            rsup[r] = seen
        return rsup[r]
    lhs = set()

    def subs(c):
        if c in lhs: return
        lhs.add(c)
        if c[0] in ('and', 'or'):
            for x in c[1]: subs(x)
        elif c[0] in ('some',):
            subs(c[2])
    for l, _, _ in gci:
        subs(l)
    dsup = {}
    for a, b, lab in dsub:
        dsup.setdefault(a, []).append((b, lab))
    # nodes: contexts. node -> {concept: reason}; reason = (text, [premise facts])
    S, parent, kids, label = {}, {}, {}, {}
    facts = []   # list of (node, concept) in derivation order
    created = {}
    why = {}

    def add(n, c, text, prem):
        if c in S[n]: return False
        S[n][c] = True; why[(n, c)] = (text, prem); facts.append((n, c)); return True

    def mk(name, par=None, r=None):
        n = len(S); S[n] = {}; label[n] = name; kids[n] = []
        if par is not None:
            parent[n] = (par, r); kids[par].append((r, n))
        add(n, T, "⊤ holds everywhere", [])
        return n
    goal = None
    if q in ('sub', 'unsat'):
        root = mk('x')
        add(root, ('C', A), f"x is an instance of {show(('C', A))} (assumption)", [])
        goal = [(root, ('C', B))] if q == 'sub' else []
    named = {}
    for i in inds:
        named[i] = mk(disp(i))
    for i, cs in inds.items():
        for c, lab in cs:
            add(named[i], c, lab, [])
    nlinks = []
    for x, r, y, lab in links:
        nlinks.append((named[x], r, named[y], lab))
    changed, rounds = True, 0
    while changed and rounds < 60 and len(S) < 200:
        changed, rounds = False, rounds + 1
        for n in list(S):
            for c in list(S[n]):
                k = c[0]
                if k == 'and':
                    for d in c[1]:
                        changed |= add(n, d, "conjunction", [(n, c)])
                if k == 'not' and c[1] in S[n]:
                    changed |= add(n, B_, "clash with complement", [(n, c), (n, c[1])])
                if k in ('min', 'exact') and c[1] >= 1:
                    changed |= add(n, ('some', c[2], c[3]), "at least one successor", [(n, c)])
                if k == 'dsome' or (k == 'dcard' and c[2] >= 1):
                    changed |= add(n, ('dany', c[1] if k == 'dsome' else c[3]), "has a data value", [(n, c)])
                if k == 'dany':
                    for b, lab in dsup.get(c[1], ()):
                        changed |= add(n, ('dany', b), lab, [(n, c)])
                if k == 'some':
                    if not any(r == c[1] and (c[2] in S[m]) and label[m] == 'succ:' + show(c) for r, m in kids[n]):
                        if len(S) < 200 and not any(label[m] == 'succ:' + show(c) for _, m in kids[n]):
                            m = mk('succ:' + show(c), n, c[1])
                            add(m, c[2], f"a {showr(c[1])}-successor required by {show(c)}", [(n, c)]); changed = True
                            created[m] = (m, c[2])
                for l, r, lab in gci:
                    if l == c:
                        changed |= add(n, r, lab, [(n, c)])
            for l in lhs:
                if l[0] == 'or' and l not in S[n]:
                    m = next((d for d in l[1] if d in S[n]), None)
                    if m is not None:
                        changed |= add(n, l, "union", [(n, m)])
                if l[0] == 'min' and l[1] == 0 and l not in S[n]:
                    changed |= add(n, l, "≥0 holds everywhere", [])
            # conjunctions on left-hand sides
            for l in lhs:
                if l[0] == 'and' and l not in S[n] and all(d in S[n] for d in l[1]):
                    changed |= add(n, l, "conjunction", [(n, d) for d in l[1]])
            # edges: children, parent (inverse), ABox links
            edges = [(r, m, [created[m]] if m in created else []) for r, m in kids[n]]
            if n in parent:
                p, r = parent[n]; edges.append((inv(r), p, [created[n]] if n in created else []))
            edges += [(r, y, []) for x, r, y, lab in nlinks if x == n] + [(inv(r), x, []) for x, r, y, lab in nlinks if y == n]
            for r, m, ep in edges:
                ups = supers(r)
                for c in list(S[n]):
                    if c[0] == 'all' and c[1] in ups:
                        txt = "∀ propagation" + (f" via {showr(r)} ⊑ {showr(c[1])}" if c[1] != r else "")
                        changed |= add(m, c[2], txt, [(n, c)] + ep)
                    # transitive: ∀r.C at n with transitive r passes ∀r.C to m
                    if c[0] == 'all' and c[1] in ups and any(t == c[1] for t, _ in trans):
                        changed |= add(m, c, "transitivity of " + showr(c[1]), [(n, c)] + ep)
                for l in lhs:
                    if l[0] == 'some' and l[1] in ups and l[2] in S[m] and l not in S[n]:
                        changed |= add(n, l, f"existential (a {showr(r)}-successor is in {show(l[2])})", [(m, l[2])] + ep)
                if B_ in S[m]:
                    changed |= add(n, B_, "a related element is impossible", [(m, B_)] + ep)
        if goal is not None:
            if B_ in S[0] or (goal and goal[0][1] in S[0]):
                break
        elif any(B_ in S[n] for n in S if not label[n].startswith('succ')):
            break
    # goal reached?
    target = None
    if goal is not None and B_ in S[0]:
        target = (0, B_)
    elif goal and goal[0][1] in S[goal[0][0]]:
        target = goal[0]
    else:
        for n in S:
            if B_ in S[n] and not label[n].startswith('succ'):
                target = (n, B_); break
    if target is None:
        return None
    order, seen = [], set()

    def visit(f):
        if f in seen or f not in why: return
        seen.add(f)
        for p in why[f][1]:
            visit(p)
        order.append(f)
    visit(target)
    order = [f for f in order if not (f[1] == T and not why[f][1])]
    num = {f: i + 1 for i, f in enumerate(order)}
    dname = {}
    out = []
    for f in order:
        n, c = f
        text, prem = why[f]
        who = label[n] if not label[n].startswith('succ:') else dname.setdefault(n, f"y{len(dname) + 1}")
        ref = ', '.join(f"[{num[p]}]" for p in prem if p in num)
        out.append(f"[{num[f]}] {who} ∈ {show(c)}    by {text}{(' from ' + ref) if ref else ''}")
    if q == 'sub':
        out.append(f"Hence {show(('C', A))} ⊑ {show(('C', B))}" + ("" if target == goal[0] else " (a contradiction was derived, so J entails every subsumption)") + ".")
    elif q == 'unsat':
        out.append(f"Hence {show(('C', A))} is unsatisfiable" + ("" if target == (0, B_) else " (J itself is inconsistent)") + ".")
    else:
        out.append("Hence the ontology is inconsistent.")
    return out


main()
