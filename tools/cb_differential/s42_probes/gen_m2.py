"""Targeted: conditional merges of individuals plus Skolem successors and at-most 1..3."""
import random, sys
seed=int(sys.argv[1]); r=random.Random(seed)
C=[f"C{i}" for i in range(5)]+["X","Y"]; R=["r","s"]; I=["a","b","c","d"]
def cn(): 
    c=":"+r.choice(C); return c if r.random()<0.8 else f"ObjectComplementOf({c})"
def role():
    x=":"+r.choice(R); return f"ObjectInverseOf({x})" if r.random()<0.15 else x
ax=["ClassAssertion(ObjectUnionOf(:X :Y) :a)",
    f"SubClassOf(:X ObjectMaxCardinality({r.randint(1,2)} :r))"]
for x in r.sample(["b","c","d"], r.randint(2,3)): ax.append(f"ObjectPropertyAssertion(:r :a :{x})")
for x in I: 
    if r.random()<0.7: ax.append(f"ClassAssertion({cn()} :{x})")
for _ in range(r.randint(2,5)):
    k=r.random()
    if k<0.45: ax.append(f"SubClassOf({cn()} ObjectSomeValuesFrom({role()} {cn()}))")
    elif k<0.75: ax.append(f"SubClassOf({cn()} ObjectMaxCardinality({r.randint(1,3)} {role()} {cn() if r.random()<0.5 else 'owl:Thing'}))")
    elif k<0.9: ax.append(f"SubClassOf({cn()} ObjectAllValuesFrom({role()} {cn()}))")
    else: ax.append(f"SubClassOf({cn()} ObjectUnionOf({cn()} {cn()}))")
if r.random()<0.4: ax.append("FunctionalObjectProperty(:s)")
if r.random()<0.3: ax.append("ClassAssertion(ObjectUnionOf(:C0 :C1) :b)")
decl="".join(f"Declaration(Class(:{c}))\n" for c in C)+"".join(f"Declaration(ObjectProperty(:{x}))\n" for x in R)+"".join(f"Declaration(NamedIndividual(:{x}))\n" for x in I)
print("Prefix(:=<http://e.org/>)\nOntology(<http://e.org/o>\n"+decl+"\n".join(ax)+"\n)")
