#!/usr/bin/env python3
"""gen_nifp.py: inputs near the 1.9.0 known-issue shape (nominal-inverse-functional-miss):
functional / inverse-functional / at-most-1 roles at an individual whose own ABox edges
(self loops, short cycles, edges to other individuals) live in the retained consistency base,
while a class test reaches the individual through hasValue / oneOf and inverse existentials.
gen(rng) -> text."""
import random

K = ['A', 'B', 'C', 'D', 'E']
R = ['r', 's']


def gen(rng):
    I = [f'a{i}' for i in range(rng.randint(1, 3))]
    ind = lambda: ':' + rng.choice(I)
    cls = lambda: ':' + rng.choice(K)

    def role(inv=0.5):
        r = ':' + rng.choice(R)
        return f'ObjectInverseOf({r})' if rng.random() < inv else r

    def filler():
        x = rng.random()
        if x < 0.6: return cls()
        if x < 0.8: return f'ObjectHasValue({role()} {ind()})'
        return f'ObjectIntersectionOf({cls()} {cls()})'

    ax = []
    # Role characteristics on the edge role(s).
    for r in R:
        x = rng.random()
        if x < 0.35: ax += [f'FunctionalObjectProperty(:{r})', f'InverseFunctionalObjectProperty(:{r})']
        elif x < 0.55: ax.append(f'InverseFunctionalObjectProperty(:{r})')
        elif x < 0.75: ax.append(f'FunctionalObjectProperty(:{r})')
        elif x < 0.85: ax.append(f'SubClassOf(owl:Thing ObjectMaxCardinality(1 ObjectInverseOf(:{r})))')
    if rng.random() < 0.3: ax.append('SubObjectPropertyOf(:s :r)')
    if rng.random() < 0.15: ax.append('InverseObjectProperties(:r :s)')
    # A class pointing at an individual.
    for _ in range(rng.randint(1, 2)):
        c = cls()
        if rng.random() < 0.75: ax.append(f'SubClassOf({c} ObjectHasValue({role(0.25)} {ind()}))')
        else: ax.append(f'SubClassOf({c} ObjectSomeValuesFrom({role(0.25)} ObjectOneOf({ind()})))')
    # A class with two or more inverse (or forward) successors.
    for _ in range(rng.randint(1, 2)):
        c = cls()
        n = rng.randint(1, 3)
        parts = [f'ObjectSomeValuesFrom({role(0.7)} {filler()})' for _ in range(n)]
        ax.append(f'SubClassOf({c} {parts[0] if n == 1 else "ObjectIntersectionOf(" + " ".join(parts) + ")"})')
    # ABox edges in the retained base: self loops, cycles, chains.
    for _ in range(rng.randint(1, 3)):
        a = ind()
        b = a if rng.random() < 0.5 else ind()
        ax.append(f'ObjectPropertyAssertion(:{rng.choice(R)} {a} {b})')
    for _ in range(rng.randint(0, 2)):
        x = rng.random()
        if x < 0.4: ax.append(f'ClassAssertion({cls()} {ind()})')
        elif x < 0.6: ax.append(f'DisjointClasses({cls()} {cls()})')
        elif x < 0.8: ax.append(f'SubClassOf(ObjectIntersectionOf({cls()} {cls()}) {cls()})')
        else: ax.append(f'SubClassOf({cls()} {cls()})')
    rng.shuffle(ax)
    decl = [f'Declaration(Class(:{k}))' for k in K] + [f'Declaration(ObjectProperty(:{r}))' for r in R] \
        + [f'Declaration(NamedIndividual(:{i}))' for i in I]
    return 'Prefix(:=<http://ex.org/>)\nPrefix(owl:=<http://www.w3.org/2002/07/owl#>)\nOntology(<http://ex.org/nifp>\n' \
        + '\n'.join(decl + ax) + '\n)\n'


if __name__ == '__main__':
    import sys
    print(gen(random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 0)))
