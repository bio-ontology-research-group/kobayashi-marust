"""gen.py : random small ontologies (r1's generator r1fuzz.py, plus exact cardinalities, has-value and
individuals in every object mode). gen(seed, mode) -> functional syntax; mode in MODES."""
import random
MODES=['chain','merge','nom','self','plain','data']
TH='owl:Thing'
def gen(s, mode):
    r=random.Random(s)
    nc=r.randint(4,7); C=['C%d'%i for i in range(nc)]; F=['F%d'%i for i in range(r.randint(2,5))]
    C=[':'+c for c in C]; F=[':'+f for f in F]
    simp=[':s%d'%i for i in range(r.randint(1,3))]; comp=[':t%d'%i for i in range(r.randint(1,2))] if mode in('chain','nom') or r.random()<.3 else []
    A=[]; S=lambda a,b:A.append('SubClassOf(%s %s)'%(a,b)); U=lambda l:'ObjectUnionOf(%s)'%' '.join(l) if len(l)>1 else l[0]
    I=lambda l:'ObjectIntersectionOf(%s)'%' '.join(l); N=lambda c:'ObjectComplementOf(%s)'%c
    inv=.45 if mode in('merge','nom','self') else .3
    def ro(p=None):
        q=r.choice(p or simp+comp); return q if r.random()>inv else 'ObjectInverseOf(%s)'%q
    ex=lambda c,p=None:'ObjectSomeValuesFrom(%s %s)'%(ro(p),c); al=lambda c,p=None:'ObjectAllValuesFrom(%s %s)'%(ro(p),c)
    def cover(k=0):
        d=r.sample(F,min(len(F),r.randint(2,3)))
        if r.random()<.35: d.append(r.choice(C))
        if r.random()<.15: d.append(ex(r.choice(C+F)))
        if r.random()<.1: d.append(N(r.choice(C)))
        r.shuffle(d); return U(d)
    pos=lambda: r.choice([r.choice(C),r.choice(C),r.choice(F),cover(),cover()])
    # told superclasses of free names
    for f in F:
        if r.random()<.5:
            for q in r.sample(C,r.choice([1,1,2])): S(f,q)
    for i in range(r.randint(1,3)):
        P=r.choice(C)
        if r.random()<.4: A.append('EquivalentClasses(%s %s)'%(P,U(r.sample(F,min(len(F),r.randint(2,3)))+([r.choice([c for c in C if c!=P])] if r.random()<.3 else []))))
        else: S(P,cover())
    for i in range(r.randint(3,9)):
        x=r.choice(C); y=r.choice(C); k=r.random()
        if k<.27: S(x,ex(pos()))
        elif k<.42: S(x,al(pos()))
        elif k<.52: S(x,'ObjectMaxCardinality(%d %s %s)'%(r.choice([1,1,2]),ro(simp),r.choice([TH,TH,y])))
        elif k<.6: S(x,'ObjectMinCardinality(2 %s %s)'%(ro(simp),pos()))
        elif k<.7: A.append('DisjointClasses(%s %s)'%tuple(r.sample(C,2)))
        elif k<.78: S(I([x,r.choice([y,ex(y),al(y)])]),pos())
        elif k<.84: S(ex(x),pos())
        elif k<.9: S(x,U([y,r.choice([pos(),N(r.choice(C)),ex(y)])]))
        else: S(x,y)
    if r.random()<.25: S(r.choice(C),'ObjectExactCardinality(%d %s %s)'%(r.choice([1,1,2]),ro(simp),r.choice([TH,r.choice(C)])))
    if mode=='merge':
        for i in range(r.randint(1,2)): A.append(r.choice(['FunctionalObjectProperty(%s)','InverseFunctionalObjectProperty(%s)'])%r.choice(simp))
        q=r.choice(simp); x=r.choice(C); S(x,I(['ObjectSomeValuesFrom(%s %s)'%(q,'ObjectSomeValuesFrom(ObjectInverseOf(%s) %s)'%(q,cover())),r.choice(C)]))
        if r.random()<.6: S(x,'ObjectSomeValuesFrom(%s %s)'%(q,cover())); S(x,'ObjectSomeValuesFrom(%s %s)'%(q,pos()))
    if comp:
        for t in comp:
            if r.random()<.5: A.append('TransitiveObjectProperty(%s)'%t)
            if r.random()<.6: A.append('SubObjectPropertyOf(%s %s)'%(r.choice(simp),t))
            if r.random()<.6: A.append('SubObjectPropertyOf(ObjectPropertyChain(%s) %s)'%(' '.join(r.choice([[r.choice(simp),r.choice(simp)],[t,r.choice(simp)],[r.choice(simp),t]])),t))
        if len(comp)>1 and r.random()<.5: A.append('SubObjectPropertyOf(%s %s)'%tuple(comp))
        S(r.choice(C),'ObjectAllValuesFrom(%s %s)'%(r.choice(comp),pos()))
    if len(simp)>1 and r.random()<.4: A.append('SubObjectPropertyOf(%s %s)'%tuple(r.sample(simp,2)))
    if r.random()<.35: A.append('ObjectProperty%s(%s %s)'%(r.choice(['Range','Domain']),r.choice(simp+comp),pos()))
    if mode=='self':
        for i in range(r.randint(1,3)): S(r.choice(C),r.choice(['ObjectHasSelf(%s)','ObjectSomeValuesFrom(%s '+pos()+')'])%r.choice(simp))
        if r.random()<.4: S('ObjectHasSelf(%s)'%r.choice(simp),pos())
        for i in range(r.randint(1,2)):
            k=r.choice(['ReflexiveObjectProperty','IrreflexiveObjectProperty','AsymmetricObjectProperty','SymmetricObjectProperty','Disj'])
            if k=='Disj':
                if len(simp)>1: A.append('DisjointObjectProperties(%s %s)'%tuple(r.sample(simp,2)))
            else: A.append('%s(%s)'%(k,r.choice(simp)))
    Dn=[]
    if mode=='data':
        dt=['xsd:integer','xsd:string','xsd:boolean','xsd:decimal','xsd:nonNegativeInteger',':DT0',':DT1','xsd:dateTime']; ps=[':p0',':p1']; Dn=ps
        dr=lambda: r.choice([r.choice(dt),'DataUnionOf(%s)'%' '.join(r.sample(dt,r.randint(2,3))),'DataUnionOf(%s)'%' '.join(r.sample(dt,2)),'DataOneOf("1"^^xsd:integer "a")','DataComplementOf(%s)'%r.choice(dt),'DataIntersectionOf(%s)'%' '.join(r.sample(dt,2))])
        for i in range(r.randint(2,5)):
            a=r.choice(['DataSomeValuesFrom(%s %s)','DataSomeValuesFrom(%s %s)','DataAllValuesFrom(%s %s)','DataMinCardinality(2 %s %s)','DataMaxCardinality(1 %s %s)'])%(r.choice(ps),dr())
            if 'Max' in a and 'Intersection' in a: a='DataAllValuesFrom(%s %s)'%(r.choice(ps),r.choice(dt)) # HermiT is wrong there
            S(r.choice(C),a)
        if r.random()<.5: A.append('DataPropertyRange(%s %s)'%(r.choice(ps),dr()))
        if r.random()<.3: A.append('FunctionalDataProperty(%s)'%r.choice(ps))
        if r.random()<.3: A.append('SubDataPropertyOf(:p0 :p1)')
        if r.random()<.3: S('DataSomeValuesFrom(%s %s)'%(r.choice(ps),dr()),pos())
    O=[]
    if mode!='nom' and mode!='data' and r.random()<.35:
        O=[':o%d'%i for i in range(r.randint(1,2))]
        for i in range(r.randint(1,3)):
            k=r.random(); x=r.choice(C); o=r.choice(O); p=r.choice(O)
            if k<.5: A.append('ClassAssertion(%s %s)'%(r.choice([x,x,ex(x)]),o))
            elif k<.8: A.append('ObjectPropertyAssertion(%s %s %s)'%(r.choice(simp+comp),o,p))
            else: S(x,'ObjectHasValue(%s %s)'%(ro(),o))
    if mode=='nom':
        O=[':o%d'%i for i in range(r.randint(1,3))]
        for i in range(r.randint(2,6)):
            k=r.random(); x=r.choice(C); o=r.choice(O); p=r.choice(O)
            if k<.25: A.append('ClassAssertion(%s %s)'%(r.choice([x,x,ex(x),N(x)]),o))
            elif k<.45: A.append('ObjectPropertyAssertion(%s %s %s)'%(r.choice(simp+comp),o,p))
            elif k<.6: S(x,ex('ObjectOneOf(%s)'%o))
            elif k<.7: S(x,'ObjectOneOf(%s)'%' '.join(sorted({o,p})))
            elif k<.8: S(x,U(['ObjectOneOf(%s)'%o,pos()]))
            elif k<.9: S('ObjectOneOf(%s)'%o,r.choice([al(pos()),ex(pos()),'ObjectMaxCardinality(1 %s %s)'%(ro(simp),TH)]))
            elif o!=p: A.append('DifferentIndividuals(%s %s)'%(o,p))
    if r.random()<.12: # a use that takes the freedom away
        f=r.choice(F); c=r.choice(C); A.append(r.choice(['DisjointClasses(%s %s)'%(f,c),'SubClassOf(%s %s)'%(f,ex(c)),'SubClassOf(%s %s)'%(c,al(N(f))),'EquivalentClasses(%s %s)'%(c,ex(f)),'SubClassOf(%s ObjectMaxCardinality(1 %s %s))'%(c,ro(simp),f),'EquivalentClasses(%s %s)'%(f,I(r.sample(C,2)))]))
    d=['Declaration(Class(%s))'%c for c in C+F]+['Declaration(ObjectProperty(%s))'%x for x in simp+comp]+['Declaration(DataProperty(%s))'%p for p in Dn]+['Declaration(NamedIndividual(%s))'%o for o in O]
    if mode=='data': d+=['Declaration(Datatype(:DT0))','Declaration(Datatype(:DT1))','DatatypeDefinition(:DT0 xsd:boolean)','DatatypeDefinition(:DT1 DataUnionOf(xsd:string xsd:integer))']
    r.shuffle(A); return '\n'.join(['Prefix(:=<http://x.org/f#>)','Prefix(owl:=<http://www.w3.org/2002/07/owl#>)','Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)','Ontology(<http://x.org/f>']+d+A+[')'])+'\n'
