"""Random small inputs with individuals, role assertions, functional roles, at-most restrictions, disjunctions."""
import random, sys
seed=int(sys.argv[1]); r=random.Random(seed)
C=[f"C{i}" for i in range(5)]; R=["r","s"]; I=["a","b","c","d"]
def role():
    x=":"+r.choice(R)
    return f"ObjectInverseOf({x})" if r.random()<0.15 else x
def concept(d):
    if d==0 or r.random()<0.3:
        c=":"+r.choice(C)
        return c if r.random()<0.85 else f"ObjectComplementOf({c})"
    k=r.random()
    if k<0.3: return f"ObjectSomeValuesFrom({role()} {concept(d-1)})"
    if k<0.42: return f"ObjectAllValuesFrom({role()} {concept(d-1)})"
    if k<0.62: return f"ObjectMaxCardinality({r.randint(1,2)} {role()} {concept(d-1)})"
    if k<0.75: return f"ObjectIntersectionOf({concept(d-1)} {concept(d-1)})"
    return f"ObjectUnionOf({concept(d-1)} {concept(d-1)})"
ax=[]
for _ in range(r.randint(2,6)): ax.append(f"SubClassOf({concept(1)} {concept(2)})")
for _ in range(r.randint(1,4)):
    ax.append(f"ClassAssertion({concept(2) if r.random()<0.5 else ':'+r.choice(C)} :{r.choice(I)})")
for _ in range(r.randint(1,4)):
    a,b=r.sample(I,2); ax.append(f"ObjectPropertyAssertion(:{r.choice(R)} :{a} :{b})")
if r.random()<0.6: ax.append(f"FunctionalObjectProperty(:{r.choice(R)})")
if r.random()<0.3: ax.append(f"InverseFunctionalObjectProperty(:{r.choice(R)})")
decl="".join(f"Declaration(Class(:{c}))\n" for c in C)+"".join(f"Declaration(ObjectProperty(:{x}))\n" for x in R)+"".join(f"Declaration(NamedIndividual(:{x}))\n" for x in I)
print("Prefix(:=<http://e.org/>)\nOntology(<http://e.org/o>\n"+decl+"\n".join(ax)+"\n)")
