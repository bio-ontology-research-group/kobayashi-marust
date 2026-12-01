import os, sys
out = sys.argv[1]
H = """Prefix(:=<http://example.org/e#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Ontology(<http://example.org/e>
"""
T = '"true"^^xsd:boolean'
F = '"false"^^xsd:boolean'
I1 = '"1"^^xsd:integer'
I2 = '"2"^^xsd:integer'
def decl(props, classes=("A", "Z", "C")):
    s = "".join(f"Declaration(Class(:{c}))\n" for c in classes)
    s += "".join(f"Declaration(DataProperty(:{p}))\n" for p in props)
    return s
def dj(props): return f"DisjointDataProperties({' '.join(':'+p for p in props)})\n"
int11 = 'DatatypeRestriction(xsd:integer xsd:minInclusive "1"^^xsd:integer xsd:maxInclusive "1"^^xsd:integer)'
int12 = 'DatatypeRestriction(xsd:integer xsd:minInclusive "1"^^xsd:integer xsd:maxInclusive "2"^^xsd:integer)'
P = {}
# e1: two disjoint booleans, both DataHasValue "true": A unsat
P["e1"] = (["p", "q"], dj(["p","q"]) + f"SubClassOf(:A DataHasValue(:p {T}))\nSubClassOf(:A DataHasValue(:q {T}))\nSubClassOf(:Z :A)\n", "A, Z unsat")
# e2: same with DataSomeValuesFrom DataOneOf(true)
P["e2"] = (["p", "q"], dj(["p","q"]) + f"SubClassOf(:A DataSomeValuesFrom(:p DataOneOf({T})))\nSubClassOf(:A DataSomeValuesFrom(:q DataOneOf({T})))\nSubClassOf(:Z :A)\n", "A, Z unsat")
# e3: one-value integer enumeration DataOneOf(1)
P["e3"] = (["p", "q"], dj(["p","q"]) + f"SubClassOf(:A DataSomeValuesFrom(:p DataOneOf({I1})))\nSubClassOf(:A DataSomeValuesFrom(:q DataOneOf({I1})))\nSubClassOf(:Z :A)\n", "A, Z unsat")
# e4: integer[1,1] facet restriction
P["e4"] = (["p", "q"], dj(["p","q"]) + f"SubClassOf(:A DataSomeValuesFrom(:p {int11}))\nSubClassOf(:A DataSomeValuesFrom(:q {int11}))\nSubClassOf(:Z :A)\n", "A, Z unsat")
# e5: three disjoint booleans, exists boolean each: 3 values > 2: unsat
P["e5"] = (["p", "q", "r"], dj(["p","q","r"]) + "".join(f"SubClassOf(:A DataSomeValuesFrom(:{x} xsd:boolean))\n" for x in "pqr") + "SubClassOf(:Z :A)\n", "A, Z unsat")
# e6: three disjoint booleans with >=1 each (min cardinality)
P["e6"] = (["p", "q", "r"], dj(["p","q","r"]) + "".join(f"SubClassOf(:A DataMinCardinality(1 :{x} xsd:boolean))\n" for x in "pqr") + "SubClassOf(:Z :A)\n", "A, Z unsat")
# e7: control: two disjoint booleans, exists boolean each: satisfiable
P["e7"] = (["p", "q"], dj(["p","q"]) + "".join(f"SubClassOf(:A DataSomeValuesFrom(:{x} xsd:boolean))\n" for x in "pq") + "SubClassOf(:Z :A)\n", "satisfiable, Z ⊑ A only")
# e8: mixed forall/exists: forall p.{true}, exists p literal; forall q.{true}, exists q literal
P["e8"] = (["p", "q"], dj(["p","q"]) + f"SubClassOf(:A DataAllValuesFrom(:p DataOneOf({T})))\nSubClassOf(:A DataSomeValuesFrom(:p rdfs:Literal))\nSubClassOf(:A DataAllValuesFrom(:q DataOneOf({T})))\nSubClassOf(:A DataSomeValuesFrom(:q rdfs:Literal))\nSubClassOf(:Z :A)\n", "A, Z unsat")
# e9: mixed: range boolean on both, forall p.{true}, exists p, exists q.{true}
P["e9"] = (["p", "q"], dj(["p","q"]) + f"DataPropertyRange(:p xsd:boolean)\nDataPropertyRange(:q xsd:boolean)\nSubClassOf(:A DataAllValuesFrom(:p DataOneOf({T})))\nSubClassOf(:A DataSomeValuesFrom(:p rdfs:Literal))\nSubClassOf(:A DataSomeValuesFrom(:q DataOneOf({T})))\nSubClassOf(:Z :A)\n", "A, Z unsat")
# e10: subsumption: exists q.{true}, exists p.boolean, p q disjoint => A ⊑ C ≡ exists p.{false}
P["e10"] = (["p", "q"], dj(["p","q"]) + f"SubClassOf(:A DataHasValue(:q {T}))\nSubClassOf(:A DataSomeValuesFrom(:p xsd:boolean))\nEquivalentClasses(:C DataHasValue(:p {F}))\nSubClassOf(:Z :A)\n", "A ⊑ C, Z ⊑ C")
# e11: three disjoint props over integer{1,2}: unsat
P["e11"] = (["p", "q", "r"], dj(["p","q","r"]) + "".join(f"SubClassOf(:A DataSomeValuesFrom(:{x} DataOneOf({I1} {I2})))\n" for x in "pqr") + "SubClassOf(:Z :A)\n", "A, Z unsat")
# e12: three disjoint props over integer[1,2] facets: unsat
P["e12"] = (["p", "q", "r"], dj(["p","q","r"]) + "".join(f"SubClassOf(:A DataSomeValuesFrom(:{x} {int12}))\n" for x in "pqr") + "SubClassOf(:Z :A)\n", "A, Z unsat")
# e13: >=2 boolean on p, >=1 boolean on q, disjoint: unsat
P["e13"] = (["p", "q"], dj(["p","q"]) + "SubClassOf(:A DataMinCardinality(2 :p xsd:boolean))\nSubClassOf(:A DataSomeValuesFrom(:q xsd:boolean))\nSubClassOf(:Z :A)\n", "A, Z unsat")
# e14: ABox: data assertions true on disjoint p, q: inconsistent
P["e14"] = (["p", "q"], dj(["p","q"]) + f"Declaration(NamedIndividual(:a))\nDataPropertyAssertion(:p :a {T})\nDataPropertyAssertion(:q :a {T})\nSubClassOf(:Z :A)\n", "inconsistent")
# e15: ABox: a : A with A forcing true on both: inconsistent
P["e15"] = (["p", "q"], dj(["p","q"]) + f"Declaration(NamedIndividual(:a))\nClassAssertion(:A :a)\nSubClassOf(:A DataHasValue(:p {T}))\nSubClassOf(:A DataSomeValuesFrom(:q DataOneOf({T})))\nSubClassOf(:Z :A)\n", "inconsistent")
# e16: equivalence form: A ≡ hasValue p true ⊓ hasValue q true (A unsat, no subsumers)
P["e16"] = (["p", "q"], dj(["p","q"]) + f"EquivalentClasses(:A ObjectIntersectionOf(DataHasValue(:p {T}) DataHasValue(:q {T})))\nSubClassOf(:Z :A)\n", "A, Z unsat")
for k, (props, body, exp) in P.items():
    with open(os.path.join(out, k + ".ofn"), "w") as f:
        f.write(f"# expected (by hand): {exp}\n" if False else "")
        f.write(H + decl(props) + body + ")\n")
    print(k, exp)
