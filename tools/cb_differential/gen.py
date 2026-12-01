"""Random small ALCHI(+transitivity) ontologies for differential runs of km."""
import random, sys
def concept(r, d, C, R):
    if d == 0 or r.random() < 0.3:
        c = r.choice(C)
        return c if r.random() < 0.8 else f"ObjectComplementOf({c})"
    k = r.random()
    role = r.choice(R)
    if r.random() < 0.25: role = f"ObjectInverseOf({role})"
    if k < 0.3: return f"ObjectSomeValuesFrom({role} {concept(r,d-1,C,R)})"
    if k < 0.5: return f"ObjectAllValuesFrom({role} {concept(r,d-1,C,R)})"
    if k < 0.75: return f"ObjectIntersectionOf({concept(r,d-1,C,R)} {concept(r,d-1,C,R)})"
    return f"ObjectUnionOf({concept(r,d-1,C,R)} {concept(r,d-1,C,R)})"
seed = int(sys.argv[1]); r = random.Random(seed)
C = [f":C{i}" for i in range(6)]; R = [":r", ":s", ":t"]
ax = []
for _ in range(r.randint(4, 9)):
    ax.append(f"SubClassOf({concept(r,2,C,R)} {concept(r,2,C,R)})")
if r.random() < 0.6: ax.append("TransitiveObjectProperty(:t)")
if r.random() < 0.5: ax.append("SubObjectPropertyOf(:r :t)")
if r.random() < 0.3: ax.append("SubObjectPropertyOf(ObjectPropertyChain(:r :s) :t)")
decl = "\n".join(f"Declaration(Class({c}))" for c in C) + "\n" + "\n".join(f"Declaration(ObjectProperty({x}))" for x in R)
print(f"Prefix(:=<http://e/>)\nOntology(<http://e/o>\n{decl}\n" + "\n".join(ax) + "\n)")
