#!/usr/bin/env python3
"""Random small OWL 2 DL ontologies (functional syntax) for the anytime fuzz.
Constructs: conjunction, disjunction, negation, existential and universal
restrictions, inverse roles, number restrictions (on simple roles), role
hierarchies, disjointness, equivalences; TBox-only, with an ABox, or with
nominals. Usage: gen.py SEED OUT.ofn"""
import random, sys

seed, out = int(sys.argv[1]), sys.argv[2]
R = random.Random(seed)
mode = R.choices(["tbox", "abox", "nominal"], [0.55, 0.25, 0.20])[0]
nc = R.randint(4, 12)
nr = R.randint(1, 4)
ni = 0 if mode == "tbox" else R.randint(1, 4)
C = [f":A{i}" for i in range(nc)]
ROLES = [f":r{i}" for i in range(nr)]
IND = [f":i{i}" for i in range(ni)]
# One transitive role, never used in number restrictions and with no
# super-role used there (OWL 2 DL simple-role restriction).
trans = ":t" if R.random() < 0.3 else None

def role(allow_t=True):
    r = R.choice(ROLES + ([trans] if trans and allow_t else []))
    return f"ObjectInverseOf({r})" if R.random() < 0.25 else r

def expr(depth):
    if depth <= 0 or R.random() < 0.35:
        x = R.random()
        if x < 0.03:
            return "owl:Thing"
        if x < 0.04:
            return "owl:Nothing"
        if mode == "nominal" and x < 0.2:
            return f"ObjectOneOf({' '.join(R.sample(IND, R.randint(1, min(2, len(IND)))))})"
        return R.choice(C)
    k = R.choices(["and", "or", "not", "some", "all", "min", "max", "self"], [3, 3, 1.2, 4, 2, 1.5, 1.0, 0.3])[0]
    if k == "and":
        return f"ObjectIntersectionOf({expr(depth - 1)} {expr(depth - 1)})"
    if k == "or":
        return f"ObjectUnionOf({expr(depth - 1)} {expr(depth - 1)})"
    if k == "not":
        return f"ObjectComplementOf({expr(depth - 1)})"
    if k == "some":
        return f"ObjectSomeValuesFrom({role()} {expr(depth - 1)})"
    if k == "all":
        return f"ObjectAllValuesFrom({role()} {expr(depth - 1)})"
    if k == "min":
        return f"ObjectMinCardinality({R.randint(1, 3)} {role(False)} {expr(depth - 1)})"
    if k == "max":
        return f"ObjectMaxCardinality({R.randint(1, 2)} {role(False)} {expr(depth - 1)})"
    return f"ObjectHasSelf({R.choice(ROLES)})"

ax = []
for _ in range(R.randint(nc // 2, nc * 2)):
    k = R.random()
    if k < 0.45:
        ax.append(f"SubClassOf({R.choice(C)} {expr(2)})")
    elif k < 0.65:
        ax.append(f"SubClassOf({expr(2)} {R.choice(C)})")
    elif k < 0.75:
        ax.append(f"EquivalentClasses({R.choice(C)} {expr(2)})")
    elif k < 0.85:
        a, b = R.sample(C, 2)
        ax.append(f"DisjointClasses({a} {b})")
    else:
        ax.append(f"SubClassOf({expr(1)} {R.choice(C)})" if R.random() < 0.5 else f"SubClassOf({R.choice(C)} {expr(1)})")
# Role hierarchy (simple roles only under :r*; the transitive role below no one).
for _ in range(R.randint(0, nr)):
    if nr >= 2:
        a, b = R.sample(ROLES, 2)
        ax.append(f"SubObjectPropertyOf({a} {b})")
if nr >= 2 and R.random() < 0.3:
    a, b = R.sample(ROLES, 2)
    ax.append(f"InverseObjectProperties({a} {b})")
if trans:
    ax.append(f"TransitiveObjectProperty({trans})")
    if R.random() < 0.5:
        # Simple roles may be sub-roles of the transitive one.
        ax.append(f"SubObjectPropertyOf({R.choice(ROLES)} {trans})")
if R.random() < 0.15:
    ax.append(f"ObjectPropertyDomain({R.choice(ROLES)} {expr(1)})")
if R.random() < 0.15:
    ax.append(f"ObjectPropertyRange({R.choice(ROLES)} {expr(1)})")
# Unsatisfiable classes and inconsistency, on purpose now and then.
if R.random() < 0.25:
    a = R.choice(C)
    ax.append(f"SubClassOf({a} ObjectIntersectionOf({R.choice(C)} ObjectComplementOf({R.choice(C)})))")
if mode != "tbox":
    for i in IND:
        for _ in range(R.randint(0, 2)):
            ax.append(f"ClassAssertion({expr(1)} {i})")
        if R.random() < 0.5 and ni >= 1:
            ax.append(f"ObjectPropertyAssertion({R.choice(ROLES)} {i} {R.choice(IND)})")
    if ni >= 2 and R.random() < 0.2:
        a, b = R.sample(IND, 2)
        ax.append(R.choice([f"SameIndividual({a} {b})", f"DifferentIndividuals({a} {b})"]))
    if R.random() < 0.15:
        ax.append(f"ClassAssertion(owl:Nothing {R.choice(IND)})" if R.random() < 0.3 else f"ClassAssertion(ObjectComplementOf({R.choice(C)}) {R.choice(IND)})")

decl = [f"Declaration(Class({c}))" for c in C] + [f"Declaration(ObjectProperty({r}))" for r in ROLES]
if trans:
    decl.append(f"Declaration(ObjectProperty({trans}))")
decl += [f"Declaration(NamedIndividual({i}))" for i in IND]
with open(out, "w") as f:
    f.write("Prefix(:=<http://example.org/f#>)\nPrefix(owl:=<http://www.w3.org/2002/07/owl#>)\n")
    f.write(f"Ontology(<http://example.org/f{seed}>\n")
    f.write("\n".join(decl + ax))
    f.write("\n)\n")
