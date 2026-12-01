#!/usr/bin/env python3
"""Generate small OWL (functional syntax) ontologies that exercise the
Konclude port's lazy-new-nominal (NN) step: nominals with at-most
restrictions over inverse roles whose candidates are blockable nodes,
generating axioms that regrow trees below converted nodes, functional and
inverse-functional roles.

usage: gen.py OUTDIR COUNT [SEED] [MODE]

MODE `hard`: two or three templates combined plus more random axioms.

Each file is NNNN.ofn; the families are mixed so that about a third come
from fixed templates (with random parameters) and the rest are random
axiom sets over a biased grammar.
"""
import os
import random
import sys

PFX = "http://example.org/nn#"
CLASSES = ["A", "B", "C", "D", "E"]
ROLES = ["r", "s", "t"]
INDS = ["o", "p", "q"]


def cls(c):
    return f":{c}"


def role(rng, allow_inv=True):
    r = rng.choice(ROLES)
    if allow_inv and rng.random() < 0.5:
        return f"ObjectInverseOf(:{r})"
    return f":{r}"


def nom(rng):
    k = rng.randint(1, 2)
    inds = rng.sample(INDS, k)
    return "ObjectOneOf(" + " ".join(f":{i}" for i in inds) + ")"


def concept(rng, depth):
    if depth <= 0 or rng.random() < 0.35:
        x = rng.random()
        if x < 0.70:
            return cls(rng.choice(CLASSES))
        if x < 0.85:
            return nom(rng)
        if x < 0.92:
            return "owl:Thing"
        return f"ObjectComplementOf({cls(rng.choice(CLASSES))})"
    k = rng.random()
    sub = lambda: concept(rng, depth - 1)
    if k < 0.25:
        return f"ObjectSomeValuesFrom({role(rng)} {sub()})"
    if k < 0.37:
        return f"ObjectAllValuesFrom({role(rng)} {sub()})"
    if k < 0.55:
        n = rng.randint(1, 2)
        if rng.random() < 0.3:
            return f"ObjectMaxCardinality({n} {role(rng)})"
        return f"ObjectMaxCardinality({n} {role(rng)} {sub()})"
    if k < 0.67:
        n = rng.randint(1, 3)
        return f"ObjectMinCardinality({n} {role(rng)} {sub()})"
    if k < 0.80:
        return f"ObjectUnionOf({sub()} {sub()})"
    if k < 0.92:
        return f"ObjectIntersectionOf({sub()} {sub()})"
    return f"ObjectComplementOf({sub()})"


def random_axioms(rng, lo=3, hi=9):
    ax = []
    n = rng.randint(lo, hi)
    for _ in range(n):
        x = rng.random()
        if x < 0.55:
            ax.append(f"SubClassOf({concept(rng, 1)} {concept(rng, 2)})")
        elif x < 0.65:
            # a nominal with an at-most restriction over an inverse role
            i = rng.choice(INDS)
            n_ = rng.randint(1, 2)
            ax.append(
                f"SubClassOf(ObjectOneOf(:{i}) ObjectMaxCardinality({n_} "
                f"ObjectInverseOf(:{rng.choice(ROLES)}) {concept(rng, 1)}))"
            )
        elif x < 0.72:
            ax.append(f"SubClassOf({cls(rng.choice(CLASSES))} "
                      f"ObjectSomeValuesFrom({role(rng)} ObjectOneOf(:{rng.choice(INDS)})))")
        elif x < 0.78:
            ax.append(f"FunctionalObjectProperty({role(rng, False)})")
        elif x < 0.84:
            ax.append(f"InverseFunctionalObjectProperty({role(rng, False)})")
        elif x < 0.90:
            ax.append(f"ClassAssertion({concept(rng, 1)} :{rng.choice(INDS)})")
        elif x < 0.94:
            a, b = rng.sample(ROLES, 2)
            ax.append(f"SubObjectPropertyOf(:{a} :{b})")
        else:
            a, b = rng.sample(ROLES, 2)
            ax.append(f"InverseObjectProperties(:{a} :{b})")
    return ax


def template_axioms(rng):
    """NN cores: a chain or tree of blockable nodes that all point back to a
    nominal o, which bounds its incoming edges; converted nodes regrow the
    chain, so the NN step can be re-triggered."""
    t = rng.randint(0, 5)
    k = rng.randint(1, 3)
    r, s = rng.sample(ROLES, 2)
    ax = [f"ClassAssertion(:A :o)"]
    if t == 0:
        # o -r-> A -r-> A ...; each A -s-> o; o has at most k s-predecessors in A
        ax += [
            f"SubClassOf(:A ObjectSomeValuesFrom(:{r} :A))",
            f"SubClassOf(:A ObjectSomeValuesFrom(:{s} ObjectOneOf(:o)))",
            f"SubClassOf(ObjectOneOf(:o) ObjectMaxCardinality({k} ObjectInverseOf(:{s}) :A))",
        ]
    elif t == 1:
        # inverse chain towards o: the candidate is a predecessor of the nominal
        ax += [
            f"SubClassOf(:A ObjectSomeValuesFrom(ObjectInverseOf(:{r}) :B))",
            f"SubClassOf(:B ObjectSomeValuesFrom(ObjectInverseOf(:{r}) :B))",
            f"SubClassOf(:B ObjectSomeValuesFrom(:{s} ObjectOneOf(:o)))",
            f"SubClassOf(ObjectOneOf(:o) ObjectMaxCardinality({k} ObjectInverseOf(:{s}) :B))",
        ]
    elif t == 2:
        # functional: every node points to o by an inverse-functional role
        ax += [
            f"SubClassOf(:A ObjectMinCardinality({k + 1} :{r} :B))",
            f"SubClassOf(:B ObjectSomeValuesFrom(:{r} :B))",
            f"SubClassOf(:B ObjectSomeValuesFrom(:{s} ObjectOneOf(:o)))",
            f"InverseFunctionalObjectProperty(:{s})",
        ]
    elif t == 3:
        # two nominals that bound each other's predecessors, ≥ forcing many
        ax += [
            f"ClassAssertion(:C :p)",
            f"SubClassOf(:A ObjectMinCardinality({k + 1} :{r} :B))",
            f"SubClassOf(:C ObjectMinCardinality({k + 1} :{r} :B))",
            f"SubClassOf(:B ObjectSomeValuesFrom(:{r} :B))",
            f"SubClassOf(:B ObjectSomeValuesFrom(:{s} ObjectOneOf(:o :p)))",
            f"SubClassOf(ObjectOneOf(:o) ObjectMaxCardinality({k} ObjectInverseOf(:{s}) :B))",
            f"SubClassOf(ObjectOneOf(:p) ObjectMaxCardinality({k} ObjectInverseOf(:{s}) :B))",
        ]
    elif t == 4:
        # NN nominals that need their own NN step (levels)
        ax += [
            f"SubClassOf(:A ObjectSomeValuesFrom(:{r} :B))",
            f"SubClassOf(:B ObjectSomeValuesFrom(:{r} :B))",
            f"SubClassOf(:B ObjectSomeValuesFrom(:{s} :C))",
            f"SubClassOf(:C ObjectSomeValuesFrom(:{s} ObjectOneOf(:o)))",
            f"SubClassOf(ObjectOneOf(:o) ObjectMaxCardinality({k} ObjectInverseOf(:{s}) :C))",
            f"SubClassOf(:C ObjectMaxCardinality(1 ObjectInverseOf(:{s}) :B))",
            f"SubClassOf(:C ObjectMinCardinality(2 ObjectInverseOf(:{s}) :D))",
            f"SubClassOf(:D ObjectSomeValuesFrom(:{r} :B))",
        ]
    else:
        # functional at the nominal, unqualified ≤1
        ax += [
            f"SubClassOf(:A ObjectSomeValuesFrom(:{r} :B))",
            f"SubClassOf(:B ObjectSomeValuesFrom(:{r} :B))",
            f"SubClassOf(:B ObjectSomeValuesFrom(:{s} ObjectOneOf(:o)))",
            f"SubClassOf(ObjectOneOf(:o) ObjectMaxCardinality(1 ObjectInverseOf(:{s})))",
        ]
    # random extras, sometimes making the core unsatisfiable or disjunctive
    ax += random_axioms(rng)[: rng.randint(0, 4)]
    return ax


def render(axioms):
    decl = []
    for c in CLASSES:
        decl.append(f"Declaration(Class(:{c}))")
    for r in ROLES:
        decl.append(f"Declaration(ObjectProperty(:{r}))")
    for i in INDS:
        decl.append(f"Declaration(NamedIndividual(:{i}))")
    body = "\n".join(decl + axioms)
    return (
        f"Prefix(:=<{PFX}>)\n"
        "Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n"
        f"Ontology(<http://example.org/nn>\n{body}\n)\n"
    )


def main():
    out = sys.argv[1]
    count = int(sys.argv[2])
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    hard = len(sys.argv) > 4 and sys.argv[4] == "hard"
    os.makedirs(out, exist_ok=True)
    for i in range(count):
        rng = random.Random(seed * 1_000_003 + i)
        if hard:
            ax = []
            for _ in range(rng.randint(2, 3)):
                ax += template_axioms(rng)
            ax += random_axioms(rng, 2, 8)
            ax = list(dict.fromkeys(ax))
        else:
            ax = template_axioms(rng) if rng.random() < 0.35 else random_axioms(rng)
        if not any("ObjectOneOf" in a or "ClassAssertion" in a for a in ax):
            ax.append(f"ClassAssertion(:A :o)")
        with open(os.path.join(out, f"{i:04d}.ofn"), "w") as f:
            f.write(render(ax))


if __name__ == "__main__":
    main()
