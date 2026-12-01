#!/usr/bin/env python3
"""Random OWL 2 ontologies of growing size and expressivity (functional syntax).

  gen_scaled.py LEVEL CLASSES SEED OUT.ofn

LEVEL, each one adding constructors to the one before:
  el      EL++ without nominals: told tree, A sub B, A sub r some B, r some B sub A,
          A equiv B and r some C, sub-properties, transitive properties, chains r o s sub t
  horn    + inverse properties, r only B on the right, functional properties,
          disjoint classes (Horn-ALCHIF)
  alchi   + disjunction on the right, complement, r only B and r some B anywhere (ALCHI + F)
  shiq    + qualified number restrictions (>= n, <= n), transitive and inverse together (SHIQ)
  sroiq   + nominals (ObjectOneOf, ObjectHasValue), property chains with inverses,
          ObjectHasSelf, reflexive/irreflexive/asymmetric/disjoint properties, an ABox (SROIQ)

Sizes: CLASSES named classes, max(3, CLASSES // 25) object properties, one told
tree edge per class plus CLASSES // 4 random axioms (class expressions of depth <= 2),
so the ontology has about 1.25 * CLASSES logical axioms. The same (LEVEL, CLASSES, SEED)
always gives the same file (Python's random.Random, no hash seeds).

Negation, disjunction, universals and at-most restrictions occur only on the
right-hand side (left-hand sides are EL-like), so the TBox rarely makes owl:Thing
unsatisfiable; disjointness is drawn between classes in different subtrees; ABox
role assertions use only the complex roles, never the irreflexive, asymmetric or
disjoint ones, and never a self-loop.
"""
import random
import sys

LEVELS = ['el', 'horn', 'alchi', 'shiq', 'sroiq']
NS = 'http://km.bench/random/'


def build(level, n, seed):
    lv = LEVELS.index(level)
    r = random.Random(f'{level}:{n}:{seed}')
    C = [f':C{i}' for i in range(n)]
    nr = max(3, n // 25)
    R = [f':r{i}' for i in range(nr)]
    I = [f':i{i}' for i in range(max(4, n // 10))] if lv >= 4 else []
    parent = [None] + [r.randrange(i) for i in range(1, n)]
    ax = [f'SubClassOf({C[i]} {C[parent[i]]})' for i in range(1, n)]

    # Simple roles Rs (first half) carry number restrictions, Self, functionality,
    # disjointness and inverse pairs; complex roles Rc (second half) carry
    # transitivity and chains. Sub-properties go from lower to higher index, so the
    # hierarchy is acyclic, no simple role is above a complex one, and every chain
    # r o s sub t has r, s < t (regular).
    Rs, Rc = R[:nr // 2 + 1], R[nr // 2 + 1:] or [R[-1]]

    def role(simple=False):
        x = r.choice(Rs if simple else R)
        return f'ObjectInverseOf({x})' if lv >= 1 and r.random() < 0.15 else x

    def concept(d, side):
        """side 'l' (sub-class position) or 'r' (super-class position)"""
        if d == 0 or r.random() < 0.35:
            c = r.choice(C)
            if lv >= 2 and side == 'r' and r.random() < 0.05:
                return f'ObjectComplementOf({c})'
            return c
        k = r.random()
        if lv >= 4 and k < 0.06:
            return f'ObjectHasValue({role()} {r.choice(I)})'
        if lv >= 4 and k < 0.09:
            return f'ObjectOneOf({" ".join(sorted(set(r.sample(I, r.randint(1, 3)))))})'
        if lv >= 4 and k < 0.11:
            return f'ObjectHasSelf({r.choice(Rs)})'
        if lv >= 3 and k < 0.20:
            m = r.randint(1, 3)
            kind = 'ObjectMaxCardinality' if side == 'r' and r.random() < 0.4 else 'ObjectMinCardinality'
            if kind == 'ObjectMaxCardinality':
                m = r.randint(1, 2)
            return f'{kind}({m} {role(True)} {concept(d - 1, side)})'
        if k < 0.55:
            return f'ObjectSomeValuesFrom({role()} {concept(d - 1, side)})'
        if lv >= 1 and k < 0.67 and side == 'r':
            return f'ObjectAllValuesFrom({role()} {concept(d - 1, side)})'
        if lv >= 2 and k < 0.75 and side == 'r':
            return f'ObjectUnionOf({concept(d - 1, side)} {concept(d - 1, side)})'
        return f'ObjectIntersectionOf({concept(d - 1, side)} {concept(d - 1, side)})'

    for _ in range(n // 4):
        k = r.random()
        if k < 0.45:
            ax.append(f'SubClassOf({r.choice(C)} {concept(2, "r")})')
        elif k < 0.60:
            ax.append(f'EquivalentClasses({r.choice(C)} ObjectIntersectionOf({r.choice(C)} '
                      f'ObjectSomeValuesFrom({role()} {r.choice(C)})))')
        elif k < 0.70:
            ax.append(f'SubClassOf(ObjectSomeValuesFrom({role()} {r.choice(C)}) {r.choice(C)})')
        elif k < 0.75 and lv >= 1:
            # disjoint classes from different subtrees
            a, b = r.sample(range(n), 2)
            if not related(parent, a, b):
                ax.append(f'DisjointClasses({C[a]} {C[b]})')
        else:
            ax.append(f'SubClassOf({concept(1, "l")} {concept(1, "r")})')

    # RBox
    for _ in range(max(1, nr // 2)):
        a, b = sorted(r.sample(range(nr), 2))
        if R[a] in Rs or R[b] in Rc:
            ax.append(f'SubObjectPropertyOf({R[a]} {R[b]})')
    trans = r.sample(Rc, max(1, min(len(Rc), nr // 5)))
    ax += [f'TransitiveObjectProperty({t})' for t in trans]
    t = r.choice(Rc)
    below = [x for x in R if R.index(x) < R.index(t) and x not in Rs[:1]]
    if len(below) >= 2:
        a, b = r.sample(below, 2)
        ax.append(f'SubObjectPropertyOf(ObjectPropertyChain({a} {b}) {t})')
    if lv >= 1:
        for _ in range(max(1, nr // 6)):
            if len(Rs) >= 2:
                a, b = r.sample(Rs, 2)
                ax.append(f'InverseObjectProperties({a} {b})')
        for x in r.sample(Rs, max(1, len(Rs) // 4)):
            ax.append(f'FunctionalObjectProperty({x})')
        ax.append(f'ObjectPropertyDomain({r.choice(R)} {r.choice(C)})')
        ax.append(f'ObjectPropertyRange({r.choice(R)} {r.choice(C)})')
    if lv >= 4:
        x = r.choice(Rs)
        ax.append(f'IrreflexiveObjectProperty({x})' if r.random() < 0.5 else f'AsymmetricObjectProperty({x})')
        if len(Rs) >= 2:
            a, b = r.sample(Rs, 2)
            ax.append(f'DisjointObjectProperties({a} {b})')
        ax.append(f'ReflexiveObjectProperty({r.choice(Rc)})' if r.random() < 0.3 else
                  f'SymmetricObjectProperty({r.choice(Rs)})')
        for _ in range(len(I) * 2):
            if r.random() < 0.6:
                ax.append(f'ClassAssertion({r.choice(C)} {r.choice(I)})')
            else:
                a, b = r.sample(I, 2)
                ax.append(f'ObjectPropertyAssertion({r.choice(Rc)} {a} {b})')
        if len(I) >= 2:
            ax.append(f'DifferentIndividuals({" ".join(r.sample(I, 2))})')
    decl = [f'Declaration(Class({c}))' for c in C] + [f'Declaration(ObjectProperty({x}))' for x in R] \
        + [f'Declaration(NamedIndividual({i}))' for i in I]
    iri = f'{NS}{level}-{n}-{seed}'
    return (f'Prefix(:=<{NS}>)\nPrefix(owl:=<http://www.w3.org/2002/07/owl#>)\n'
            f'Ontology(<{iri}>\n' + '\n'.join(decl + ax) + '\n)\n')


def related(parent, a, b):
    def anc(x):
        s = set()
        while x is not None:
            s.add(x)
            x = parent[x]
        return s
    return a in anc(b) or b in anc(a)


if __name__ == '__main__':
    level, n, seed, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    assert level in LEVELS, level
    with open(out, 'w') as f:
        f.write(build(level, n, seed))
