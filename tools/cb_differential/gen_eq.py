"""Random small SRIQ ontologies with number restrictions and functional roles."""
import random, sys
seed=int(sys.argv[1]); r=random.Random(seed)
C=[f"C{i}" for i in range(6)]; R=["r","s","t"]
def role():
    x=":"+r.choice(R)
    return f"ObjectInverseOf({x})" if r.random()<0.2 else x
def concept(d):
    if d==0 or r.random()<0.25:
        c=":"+r.choice(C)
        return c if r.random()<0.85 else f"ObjectComplementOf({c})"
    k=r.random()
    if k<0.2: return f"ObjectSomeValuesFrom({role()} {concept(d-1)})"
    if k<0.32: return f"ObjectAllValuesFrom({role()} {concept(d-1)})"
    if k<0.47: return f"ObjectMinCardinality({r.randint(1,3)} {role()} {concept(d-1)})"
    if k<0.62: return f"ObjectMaxCardinality({r.randint(1,2)} {role()} {concept(d-1)})"
    if k<0.8: return f"ObjectIntersectionOf({concept(d-1)} {concept(d-1)})"
    return f"ObjectUnionOf({concept(d-1)} {concept(d-1)})"
ax=[]
for _ in range(r.randint(3,7)): ax.append(f"SubClassOf({concept(2)} {concept(2)})")
for _ in range(r.randint(0,2)):
    a,b=r.sample(C,2); ax.append(f"SubClassOf(:{a} :{b})")
if r.random()<0.5: ax.append(f"FunctionalObjectProperty(:{r.choice(R)})")
if r.random()<0.3: ax.append(f"InverseFunctionalObjectProperty(:{r.choice(R)})")
if r.random()<0.4: ax.append("SubObjectPropertyOf(:r :s)")
if r.random()<0.2: ax.append("InverseObjectProperties(:s :t)")
decl="".join(f"Declaration(Class(:{c}))\n" for c in C)+"".join(f"Declaration(ObjectProperty(:{x}))\n" for x in R)
print("Prefix(:=<http://e.org/>)\nOntology(<http://e.org/o>\n"+decl+"\n".join(ax)+"\n)")
