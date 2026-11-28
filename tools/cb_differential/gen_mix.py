"""Random small ontologies with nominals/ABox (seed%3==0), Self and
reflexive/irreflexive roles (1), data properties (2)."""
import random, sys
seed=int(sys.argv[1]); r=random.Random(seed); kind=seed%3
C=[f"C{i}" for i in range(5)]; R=["r","s"]; I=["a","b","c"]
def role():
    x=":"+r.choice(R)
    return f"ObjectInverseOf({x})" if r.random()<0.2 else x
def dat():
    lo=r.randint(0,6)
    k=r.random()
    if k<0.4: return f'DataSomeValuesFrom(:d DatatypeRestriction(xsd:integer xsd:minInclusive "{lo}"^^xsd:integer))'
    if k<0.8: return f'DataAllValuesFrom(:d DatatypeRestriction(xsd:integer xsd:maxInclusive "{lo}"^^xsd:integer))'
    return f'DataHasValue(:d "{lo}"^^xsd:integer)'
def concept(d):
    if d==0 or r.random()<0.25:
        c=":"+r.choice(C)
        return c if r.random()<0.85 else f"ObjectComplementOf({c})"
    k=r.random()
    if kind==0 and k<0.15: return "ObjectOneOf("+" ".join(":"+i for i in r.sample(I,r.randint(1,2)))+")"
    if kind==0 and k<0.25: return f"ObjectHasValue({role()} :{r.choice(I)})"
    if kind==1 and k<0.2: return f"ObjectHasSelf(:{r.choice(R)})"
    if kind==2 and k<0.25: return dat()
    if k<0.45: return f"ObjectSomeValuesFrom({role()} {concept(d-1)})"
    if k<0.6: return f"ObjectAllValuesFrom({role()} {concept(d-1)})"
    if k<0.8: return f"ObjectIntersectionOf({concept(d-1)} {concept(d-1)})"
    return f"ObjectUnionOf({concept(d-1)} {concept(d-1)})"
ax=[]
for _ in range(r.randint(3,7)): ax.append(f"SubClassOf({concept(2)} {concept(2)})")
if kind==0:
    for _ in range(r.randint(1,3)): ax.append(f"ClassAssertion({concept(1)} :{r.choice(I)})")
    for _ in range(r.randint(0,2)): ax.append(f"ObjectPropertyAssertion(:{r.choice(R)} :{r.choice(I)} :{r.choice(I)})")
    if r.random()<0.3: ax.append("DifferentIndividuals(:a :b)")
if kind==1:
    if r.random()<0.5: ax.append(f"ReflexiveObjectProperty(:{r.choice(R)})")
    if r.random()<0.5: ax.append(f"IrreflexiveObjectProperty(:{r.choice(R)})")
if kind==2 and r.random()<0.5: ax.append("FunctionalDataProperty(:d)")
decl="".join(f"Declaration(Class(:{c}))\n" for c in C)+"".join(f"Declaration(ObjectProperty(:{x}))\n" for x in R)
decl+="".join(f"Declaration(NamedIndividual(:{i}))\n" for i in I)+"Declaration(DataProperty(:d))\n"
print("Prefix(:=<http://e.org/>)\nPrefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\nOntology(<http://e.org/o>\n"+decl+"\n".join(ax)+"\n)")
