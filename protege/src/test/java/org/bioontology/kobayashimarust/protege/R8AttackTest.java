package org.bioontology.kobayashimarust.protege;

import org.junit.After;
import org.junit.BeforeClass;
import org.junit.Test;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.io.StringDocumentSource;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.OWLReasoner;
import org.semanticweb.owlapi.vocab.OWL2Datatype;

import java.util.ArrayList;
import java.util.List;

import static org.junit.Assert.assertTrue;

/** r8 review: the shape "range of an unknown datatype D + asserted value", which the session now answers. Expected: the answer
 *  under every reading of D (entailed = in all readings, satisfiable = in some). A refusal is accepted. */
public class R8AttackTest {
    private static final String NS = "http://ex.org/";
    private static final String HEAD = "Prefix(:=<" + NS + ">)\nPrefix(owl:=<http://www.w3.org/2002/07/owl#>)\n"
            + "Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)\nPrefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)\nPrefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n"
            + "Ontology(<" + NS + "r8>\nDeclaration(Class(:A)) Declaration(Class(:B))\n"
            + "Declaration(DataProperty(:p)) Declaration(DataProperty(:q))\nDeclaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))\n";

    @BeforeClass
    public static void setUp() { HermitDifferentialTest.locateKm(); }

    private final List<OWLReasoner> open = new ArrayList<>();
    private static final List<String> wrong = new ArrayList<>();
    @After
    public void closeReasoners() { for (OWLReasoner r : open) r.dispose(); }

    private OWLDataFactory df; private OWLDataProperty p, q; private OWLNamedIndividual a, b; private OWLDatatype d, plain, lit, str, integer;
    private OWLLiteral xen, one; private String tag;

    private OWLReasoner load(String dIri, String dName, String axioms) throws Exception {
        String decl = dName.startsWith(":") ? "Declaration(Datatype(" + dName + "))\n" : "";
        OWLOntology o = OWLManager.createOWLOntologyManager().loadOntologyFromOntologyDocument(new StringDocumentSource(HEAD + decl + axioms.replace("@D@", dName) + "\n)\n"));
        df = o.getOWLOntologyManager().getOWLDataFactory();
        p = df.getOWLDataProperty(IRI.create(NS + "p")); q = df.getOWLDataProperty(IRI.create(NS + "q"));
        a = df.getOWLNamedIndividual(IRI.create(NS + "a")); b = df.getOWLNamedIndividual(IRI.create(NS + "b"));
        d = df.getOWLDatatype(IRI.create(dIri));
        plain = df.getOWLDatatype(OWL2Datatype.RDF_PLAIN_LITERAL.getIRI()); lit = df.getTopDatatype();
        str = df.getOWLDatatype(OWL2Datatype.XSD_STRING.getIRI()); integer = df.getOWLDatatype(OWL2Datatype.XSD_INTEGER.getIRI());
        xen = df.getOWLLiteral("x", "en"); one = df.getOWLLiteral(1); tag = dName;
        OWLReasoner km = new KMReasonerFactory().createReasoner(o);
        open.add(km);
        return km;
    }
    private interface Q { Boolean get() throws Exception; }
    private void check(String name, boolean right, Q query) {
        Boolean got;
        try { got = query.get(); } catch (Exception | Error refused) { got = null; System.err.println("R8: " + tag + " " + name + " refused: " + String.valueOf(refused).replace('\n', ' ')); }
        String verdict = got == null ? "REFUSED" : got == right ? "right" : "WRONG";
        System.err.println("R8: " + tag + " " + name + " expected " + right + " got " + got + " " + verdict);
        if ("WRONG".equals(verdict)) wrong.add(tag + " " + name);
    }
    private OWLAxiom ca(OWLClassExpression c, OWLIndividual i) { return df.getOWLClassAssertionAxiom(c, i); }
    private OWLAxiom sub(OWLClassExpression c, OWLClassExpression e) { return df.getOWLSubClassOfAxiom(c, e); }
    private OWLClassExpression some(OWLDataProperty r, OWLDataRange x) { return df.getOWLDataSomeValuesFrom(r, x); }
    private OWLClassExpression all(OWLDataProperty r, OWLDataRange x) { return df.getOWLDataAllValuesFrom(r, x); }

    private void family(String dIri, String dName) throws Exception {
        { OWLReasoner km = load(dIri, dName, "DataPropertyRange(:p @D@) DataPropertyAssertion(:p :a \"x\"@en)");
          OWLDataRange notD = df.getOWLDataComplementOf(d);
          check("1a consistent", true, () -> km.isConsistent());
          check("1b a in some p D", true, () -> km.isEntailed(ca(some(p, d), a)));
          check("1c range p D", true, () -> km.isEntailed(df.getOWLDataPropertyRangeAxiom(p, d)));
          check("1d range p string", false, () -> km.isEntailed(df.getOWLDataPropertyRangeAxiom(p, str)));
          check("1e range p PlainLiteral", false, () -> km.isEntailed(df.getOWLDataPropertyRangeAxiom(p, plain)));
          check("1f a in all p D", true, () -> km.isEntailed(ca(all(p, d), a)));
          check("1g some p notD satisfiable", false, () -> km.isSatisfiable(some(p, notD)));
          check("1h some p integer satisfiable", true, () -> km.isSatisfiable(some(p, integer)));
          check("1i some p Literal sub some p D", true, () -> km.isEntailed(sub(some(p, lit), some(p, d))));
          check("1j some p D sub some p string", false, () -> km.isEntailed(sub(some(p, d), some(p, str))));
          check("1k values of a contain x@en", true, () -> km.getDataPropertyValues(a, p).contains(xen));
          check("1l values of a contain plain x", false, () -> km.getDataPropertyValues(a, p).contains(df.getOWLLiteral("x")));
          check("1m neg assertion y", false, () -> km.isEntailed(df.getOWLNegativeDataPropertyAssertionAxiom(p, a, df.getOWLLiteral("y"))));
          check("1n some q notD satisfiable", true, () -> km.isSatisfiable(some(q, notD)));
          check("1o a in all q D", false, () -> km.isEntailed(ca(all(q, d), a)));
          check("1p some q Literal sub some q D", false, () -> km.isEntailed(sub(some(q, lit), some(q, d))));
          check("1q range q D", false, () -> km.isEntailed(df.getOWLDataPropertyRangeAxiom(q, d)));
          check("1r some q string sub some q D", false, () -> km.isEntailed(sub(some(q, str), some(q, d))));
          check("1s some q (notD and integer) satisfiable", true, () -> km.isSatisfiable(some(q, df.getOWLDataIntersectionOf(notD, integer))));
          check("1t q has x@en sub some q D", true, () -> km.isEntailed(sub(df.getOWLDataHasValue(q, xen), some(q, d))));
          check("1u q has 1 sub some q D", false, () -> km.isEntailed(sub(df.getOWLDataHasValue(q, one), some(q, d))));
          check("1v some q D satisfiable", true, () -> km.isSatisfiable(some(q, d)));
          check("1w some q D sub Nothing", false, () -> km.isEntailed(sub(some(q, d), df.getOWLNothing())));
          check("1x Thing sub all q D", false, () -> km.isEntailed(sub(df.getOWLThing(), all(q, d))));
          check("1y p,q disjoint", false, () -> km.getDisjointDataProperties(p).containsEntity(q));
          check("1z some q (D and notD) satisfiable", false, () -> km.isSatisfiable(some(q, df.getOWLDataIntersectionOf(d, notD)))); }
        { OWLReasoner km = load(dIri, dName, "FunctionalDataProperty(:p) DataPropertyRange(:p @D@) DataPropertyAssertion(:p :a \"x\"@en)");
          check("2a consistent", true, () -> km.isConsistent());
          check("2b neg assertion y", true, () -> km.isEntailed(df.getOWLNegativeDataPropertyAssertionAxiom(p, a, df.getOWLLiteral("y"))));
          check("2c a has value x@en", true, () -> km.isEntailed(ca(df.getOWLDataHasValue(p, xen), a)));
          check("2d a in max 1 p D", true, () -> km.isEntailed(ca(df.getOWLDataMaxCardinality(1, p, d), a)));
          check("2e a in min 2 p", false, () -> km.isEntailed(ca(df.getOWLDataMinCardinality(2, p), a)));
          check("2f a in some p (D and string)", false, () -> km.isEntailed(ca(some(p, df.getOWLDataIntersectionOf(d, str)), a)));
          check("2g a in some p (D and PlainLiteral)", true, () -> km.isEntailed(ca(some(p, df.getOWLDataIntersectionOf(d, plain)), a))); }
        { OWLReasoner km = load(dIri, dName, "FunctionalDataProperty(:p) DataPropertyRange(:p @D@) DataPropertyAssertion(:p :a \"1\"^^xsd:integer) DataPropertyAssertion(:p :a \"x\")");
          check("3a two values functional: consistent", false, () -> km.isConsistent()); }
        { OWLReasoner km = load(dIri, dName, "DataPropertyRange(:p @D@) DataPropertyRange(:q @D@) DataPropertyAssertion(:p :a \"1\"^^xsd:integer) DataPropertyAssertion(:q :b \"s\") DifferentIndividuals(:a :b)");
          check("4a consistent", true, () -> km.isConsistent());
          check("4b some p D sub some q D", false, () -> km.isEntailed(sub(some(p, d), some(q, d))));
          check("4c some p D equivalent some p Literal", true, () -> km.isEntailed(df.getOWLEquivalentClassesAxiom(some(p, d), some(p, lit))));
          check("4d some q string sub some q D", true, () -> km.isEntailed(sub(some(q, str), some(q, d))));
          check("4e b in some p D", false, () -> km.isEntailed(ca(some(p, d), b)));
          check("4f a in some p (D and integer)", true, () -> km.isEntailed(ca(some(p, df.getOWLDataIntersectionOf(d, integer)), a)));
          check("4g b in some q (D and integer)", false, () -> km.isEntailed(ca(some(q, df.getOWLDataIntersectionOf(d, integer)), b)));
          check("4h b types contain B", false, () -> km.getTypes(b, false).containsEntity(df.getOWLClass(IRI.create(NS + "B"))));
          check("4i a,b different", true, () -> km.getDifferentIndividuals(a).containsEntity(b));
          check("4j a same as b", false, () -> km.getSameIndividuals(a).contains(b));
          check("4k q values of b contain s", true, () -> km.getDataPropertyValues(b, q).contains(df.getOWLLiteral("s")));
          check("4l unsat only Nothing", true, () -> km.getUnsatisfiableClasses().getSize() == 1); }
        { OWLReasoner km = load(dIri, dName, "DataPropertyRange(:p @D@) DataPropertyAssertion(:p :a \"x\") DisjointClasses(:B ObjectComplementOf(DataSomeValuesFrom(:p @D@)) ObjectComplementOf(DataSomeValuesFrom(:p rdfs:Literal))) ClassAssertion(DataMaxCardinality(0 :p) :b)");
          check("5a three-operand disjointness: consistent", false, () -> km.isConsistent()); }
        { OWLReasoner km = load(dIri, dName, "DataPropertyRange(:p @D@) DataPropertyAssertion(:p :a \"x\") DisjointClasses(:B ObjectComplementOf(DataSomeValuesFrom(:p @D@)) ObjectComplementOf(DataSomeValuesFrom(:p rdfs:Literal))) SubClassOf(:A DataMaxCardinality(0 :p))");
          check("6a consistent", true, () -> km.isConsistent());
          check("6b A satisfiable", false, () -> km.isSatisfiable(df.getOWLClass(IRI.create(NS + "A"))));
          check("6c a in some p", true, () -> km.isEntailed(ca(some(p, lit), a)));
          check("6d b in some p", true, () -> km.isEntailed(ca(some(p, lit), b))); }
    }

    @Test
    public void attacks() throws Exception {
        family("http://www.w3.org/1999/02/22-rdf-syntax-ns#langString", "rdf:langString");
        family("http://www.w3.org/2001/XMLSchema#date", "xsd:date");
        family(NS + "U", ":U");
        assertTrue("R8 wrong answers: " + wrong, wrong.isEmpty());
    }
}
