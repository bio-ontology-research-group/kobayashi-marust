"""Random small ontologies aimed at KM's role automata: equivalent roles,
inverse roles, role chains and transitivity, read by existentials, universals
over roles and inverses, domains and ranges (docs/FRONTEND-AUTOMATA.md)."""
import random, sys
seed = int(sys.argv[1]); r = random.Random(seed)
C = [f"C{i}" for i in range(5)]; R = ["r", "s", "t", "u", "v"]
def role():
    x = ":" + r.choice(R)
    return f"ObjectInverseOf({x})" if r.random() < 0.3 else x
def filler(d):
    if d == 0 or r.random() < 0.4:
        return ":" + r.choice(C)
    return f"ObjectSomeValuesFrom({role()} {filler(d - 1)})"
ax = []
# RBox: a chain order t > u > v > r, s keeps it regular (operands below target).
order = {"r": 0, "s": 0, "v": 1, "u": 2, "t": 3}
for _ in range(r.randint(1, 3)):
    t = r.choice(["t", "u", "v"])
    lower = [x for x in R if order[x] < order[t]]
    a, b = r.choice(lower + [t]), r.choice(lower)
    if r.random() < 0.5:
        a, b = b, a
    ax.append(f"SubObjectPropertyOf(ObjectPropertyChain(:{a} :{b}) :{t})")
for _ in range(r.randint(0, 2)):
    ax.append(f"TransitiveObjectProperty(:{r.choice(R)})")
if r.random() < 0.5:
    a = r.choice(["t", "u"]); b = a + "2"
    ax.append(f"SubObjectPropertyOf(:{a} :{b})"); ax.append(f"SubObjectPropertyOf(:{b} :{a})")
    R.append(b)
    if r.random() < 0.5:
        ax.append(f"SubObjectPropertyOf(ObjectPropertyChain(:{b} :{r.choice(['r', 's'])}) :{b})")
for _ in range(r.randint(0, 2)):
    a, b = r.sample(["r", "s", "v", "u"], 2)
    if order[a] <= order[b]:
        ax.append(f"SubObjectPropertyOf(:{a} :{b})")
if r.random() < 0.4:
    ax.append(f"InverseObjectProperties(:{r.choice(R)} :w)"); R.append("w")
# TBox
for _ in range(r.randint(3, 6)):
    k = r.random()
    a, b = r.sample(C, 2)
    if k < 0.3:
        ax.append(f"SubClassOf(:{a} {filler(3)})")
    elif k < 0.5:
        ax.append(f"SubClassOf(:{a} ObjectAllValuesFrom({role()} :{b}))")
    elif k < 0.7:
        ax.append(f"SubClassOf(ObjectSomeValuesFrom({role()} :{a}) :{b})")
    elif k < 0.8:
        ax.append(f"ObjectPropertyDomain({role()} :{a})")
    elif k < 0.9:
        ax.append(f"ObjectPropertyRange({role()} :{a})")
    else:
        ax.append(f"SubClassOf(ObjectIntersectionOf(:{a} :{b}) owl:Nothing)")
decl = [f"Declaration(Class(:{c}))" for c in C] + [f"Declaration(ObjectProperty(:{x}))" for x in R]
print("Prefix(:=<http://ex.org/>)\nPrefix(owl:=<http://www.w3.org/2002/07/owl#>)")
print(f"Ontology(<http://ex.org/ria{seed}>")
print("\n".join(decl + ax))
print(")")
