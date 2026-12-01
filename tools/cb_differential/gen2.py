"""Random small ALCHI(+transitivity) ontologies aimed at KM's Succ departures.

Compared with gen.py: more told atomic subclass and subproperty axioms (the
one-premise clauses behind class-hypothesis dropping), disjunctions of
existentials with conjunctive fillers (conditional triggers with a shared
condition), reused fillers (shared successors, grown cores for the trigger
skip) and transitive roles with universals (reachability concepts)."""
import random, sys


def concept(r, d, C, R):
    if d == 0 or r.random() < 0.25:
        c = r.choice(C)
        return c if r.random() < 0.85 else f"ObjectComplementOf({c})"
    k = r.random()
    role = r.choice(R)
    if r.random() < 0.2:
        role = f"ObjectInverseOf({role})"
    if k < 0.35:
        return f"ObjectSomeValuesFrom({role} {concept(r, d - 1, C, R)})"
    if k < 0.55:
        return f"ObjectAllValuesFrom({role} {concept(r, d - 1, C, R)})"
    if k < 0.75:
        return f"ObjectIntersectionOf({concept(r, d - 1, C, R)} {concept(r, d - 1, C, R)})"
    return f"ObjectUnionOf({concept(r, d - 1, C, R)} {concept(r, d - 1, C, R)})"


seed = int(sys.argv[1])
r = random.Random(seed)
C = [f":C{i}" for i in range(7)]
R = [":r", ":s", ":t", ":u"]
ax = []
for _ in range(r.randint(3, 7)):
    ax.append(f"SubClassOf({concept(r, 2, C, R)} {concept(r, 2, C, R)})")
for _ in range(r.randint(1, 3)):
    a, b = r.sample(C, 2)
    ax.append(f"SubClassOf({a} {b})")
for _ in range(r.randint(0, 2)):
    a, b, e = r.sample(C, 3)
    role = r.choice(R)
    alt = r.choice(C)
    ax.append(
        f"SubClassOf({a} ObjectUnionOf({alt} ObjectSomeValuesFrom({role} ObjectIntersectionOf({b} {e}))))"
    )
if r.random() < 0.6:
    ax.append("TransitiveObjectProperty(:t)")
if r.random() < 0.5:
    ax.append("SubObjectPropertyOf(:r :t)")
if r.random() < 0.4:
    ax.append("SubObjectPropertyOf(:u :s)")
if r.random() < 0.25:
    ax.append("SubObjectPropertyOf(ObjectPropertyChain(:r :s) :t)")
if r.random() < 0.25:
    ax.append("InverseObjectProperties(:u :r)")
decl = "\n".join(f"Declaration(Class({c}))" for c in C) + "\n" + "\n".join(
    f"Declaration(ObjectProperty({x}))" for x in R
)
print(f"Prefix(:=<http://e/>)\nOntology(<http://e/o>\n{decl}\n" + "\n".join(ax) + "\n)")
