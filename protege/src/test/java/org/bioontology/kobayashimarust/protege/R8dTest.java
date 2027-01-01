package org.bioontology.kobayashimarust.protege;

import org.junit.After;
import org.junit.BeforeClass;
import org.junit.Test;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.io.StringDocumentSource;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.OWLReasoner;

import java.util.ArrayList;
import java.util.List;

/** r8 round 3: the note comparison. A check is WRONG when the answer contradicts what the same reasoner says
 *  about the loaded ontology (or the stated expectation). Nothing is asserted; the lines are the result. */
public class R8dTest {
    private static final String NS = "http://ex.org/";
    private static final String HEAD = "Prefix(:=<" + NS + ">)\nPrefix(owl:=<http://www.w3.org/2002/07/owl#>)\n"
            + "Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)\n"
            + "Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\nOntology(<" + NS + "r8d>\n"
            + "Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C)) Declaration(Class(:A2)) Declaration(Class(:B2))\n"
            + "Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s)) Declaration(DataProperty(:q))\n"
            + "Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b)) Declaration(NamedIndividual(:c))\n";
    private static final String PUN = "Declaration(ObjectProperty(:p)) Declaration(DataProperty(:p))\n";
    private static final String O1 = "SubClassOf(:B ObjectSomeValuesFrom(:p owl:Nothing))\n";
    private static final String O2 = "SubClassOf(:B2 ObjectSomeValuesFrom(:p owl:Nothing))\n";
    private static final String D1 = "SubClassOf(:A ObjectIntersectionOf(DataSomeValuesFrom(:p xsd:integer) DataAllValuesFrom(:p xsd:string)))\n";
    private static final String D2 = "SubClassOf(:A2 ObjectIntersectionOf(DataSomeValuesFrom(:p xsd:integer) DataAllValuesFrom(:p xsd:string)))\n";

    @BeforeClass
    public static void setUp() { HermitDifferentialTest.locateKm(); }
    private final List<OWLReasoner> open = new ArrayList<>();
    @After
    public void closeReasoners() { for (OWLReasoner r : open) r.dispose(); }
    private OWLDataFactory df;

    private OWLReasoner load(String axioms) throws Exception {
        OWLOntology o = OWLManager.createOWLOntologyManager()
                .loadOntologyFromOntologyDocument(new StringDocumentSource(HEAD + axioms + "\n)\n"));
        df = o.getOWLOntologyManager().getOWLDataFactory();
        OWLReasoner km = new KMReasonerFactory().createReasoner(o);
        open.add(km);
        return km;
    }
    private OWLClass cls(String n) { return df.getOWLClass(IRI.create(NS + n)); }
    private OWLNamedIndividual ind(String n) { return df.getOWLNamedIndividual(IRI.create(NS + n)); }
    private OWLObjectProperty op(String n) { return df.getOWLObjectProperty(IRI.create(NS + n)); }
    private OWLDataProperty dp(String n) { return df.getOWLDataProperty(IRI.create(NS + n)); }
    private interface Q { boolean get() throws Exception; }
    private static Boolean ask(Q q) {
        try { return q.get(); } catch (Exception | Error e) {
            String m = String.valueOf(e.getMessage()); last = m.length() > 150 ? m.substring(0, 150) : m; return null; }
    }
    private static String last = "";
    /** right is the answer that follows from what the reasoner said about the ontology; null = unknown. */
    private static void line(String name, Boolean got, Boolean right) {
        System.err.println("R8d: " + name + " got " + got + " want " + right
                + (got == null ? " REFUSED [" + last + "]" : right == null ? " UNJUDGED" : got.equals(right) ? " right" : " WRONG"));
    }

    private void pun(String tag, String axioms) throws Exception {
        OWLReasoner km = load(PUN + axioms);
        Boolean cons = ask(km::isConsistent);
        Boolean satA = ask(() -> km.isSatisfiable(cls("A"))), satB = ask(() -> km.isSatisfiable(cls("B")));
        System.err.println("R8d: " + tag + " base consistent " + cons + " satA " + satA + " satB " + satB + " [" + (cons == null ? last : "") + "]");
        OWLClassExpression dTop = df.getOWLDataMinCardinality(0, dp("p"));
        OWLClassExpression oTop = df.getOWLObjectMinCardinality(0, op("p"));
        OWLClass A = cls("A"), B = cls("B"), N = df.getOWLNothing();
        Boolean nA = satA == null ? null : !satA, nB = satB == null ? null : !satB;
        line(tag + " A and (min 0 data p) sub Nothing", ask(() -> km.isEntailed(df.getOWLSubClassOfAxiom(df.getOWLObjectIntersectionOf(A, dTop), N))), nA);
        line(tag + " A and (min 0 data p) satisfiable", ask(() -> km.isSatisfiable(df.getOWLObjectIntersectionOf(A, dTop))), satA);
        line(tag + " B and (min 0 data p) sub Nothing", ask(() -> km.isEntailed(df.getOWLSubClassOfAxiom(df.getOWLObjectIntersectionOf(B, dTop), N))), nB);
        line(tag + " B and (min 0 data p) satisfiable", ask(() -> km.isSatisfiable(df.getOWLObjectIntersectionOf(B, dTop))), satB);
        line(tag + " A and (min 0 obj p) sub Nothing", ask(() -> km.isEntailed(df.getOWLSubClassOfAxiom(df.getOWLObjectIntersectionOf(A, oTop), N))), nA);
        line(tag + " A and (min 0 obj p) satisfiable", ask(() -> km.isSatisfiable(df.getOWLObjectIntersectionOf(A, oTop))), satA);
        line(tag + " B and (min 0 obj p) sub Nothing", ask(() -> km.isEntailed(df.getOWLSubClassOfAxiom(df.getOWLObjectIntersectionOf(B, oTop), N))), nB);
        line(tag + " B and (min 0 obj p) satisfiable", ask(() -> km.isSatisfiable(df.getOWLObjectIntersectionOf(B, oTop))), satB);
        line(tag + " subclasses of (min 0 data p) and A contain Nothing only", ask(() -> km.getSubClasses(df.getOWLObjectIntersectionOf(A, dTop), false).containsEntity(cls("C"))), Boolean.FALSE);
        line(tag + " equivalents of A and (min 0 data p) contain Nothing", ask(() -> km.getEquivalentClasses(df.getOWLObjectIntersectionOf(A, dTop)).contains(N)), nA);
        line(tag + " equivalents of B and (min 0 data p) contain Nothing", ask(() -> km.getEquivalentClasses(df.getOWLObjectIntersectionOf(B, dTop)).contains(N)), nB);
        // no name of p in the query: the plain control
        line(tag + " A and (A or C) satisfiable", ask(() -> km.isSatisfiable(df.getOWLObjectIntersectionOf(A, df.getOWLObjectUnionOf(A, cls("C"))))), satA);
        line(tag + " B and (B or C) satisfiable", ask(() -> km.isSatisfiable(df.getOWLObjectIntersectionOf(B, df.getOWLObjectUnionOf(B, cls("C"))))), satB);
    }

    @Test public void pun11() throws Exception { pun("P11", O1 + D1); }
    @Test public void pun11r() throws Exception { pun("P11r", D1 + O1); }
    @Test public void pun22() throws Exception { pun("P22", O1 + O2 + D1 + D2); }
    @Test public void pun21() throws Exception { pun("P21", O1 + O2 + D1); }
    @Test public void pun12() throws Exception { pun("P12", O1 + D1 + D2); }
    /** The data uses are assertions: they vote in the whole ontology, not in the source without assertions. */
    @Test public void punAbox() throws Exception {
        pun("PA", O1 + "DataPropertyAssertion(:p :a \"1\"^^xsd:integer) DataPropertyAssertion(:p :b \"2\"^^xsd:integer)\n");
    }
    @Test public void punAbox2() throws Exception {
        pun("PA2", D1 + "ObjectPropertyAssertion(:p :a :b) ObjectPropertyAssertion(:p :b :c)\n");
    }
    @Test public void punAbox3() throws Exception {
        pun("PA3", O1 + D1 + "DataPropertyAssertion(:p :a \"1\"^^xsd:integer)\n");
    }

    /** The ontology has its own axiom of the kind the query adds: the count in the note must differ. */
    @Test public void sameKindTop() throws Exception {
        OWLReasoner km = load("SubClassOf(:C DataSomeValuesFrom(owl:topDataProperty xsd:string))\n"
                + "ClassAssertion(:A :a) DataPropertyAssertion(:q :a \"x\"@en)");
        System.err.println("R8d: T base consistent " + ask(km::isConsistent) + " [" + last + "]");
        OWLLiteral x = df.getOWLLiteral("x", "en");
        OWLClassExpression someTop = df.getOWLDataSomeValuesFrom(df.getOWLTopDataProperty(), df.getOWLDataOneOf(x));
        line("T a in some topData {x}", ask(() -> km.isEntailed(df.getOWLClassAssertionAxiom(someTop, ind("a")))), Boolean.TRUE);
        line("T Thing sub some topData {x}", ask(() -> km.isEntailed(df.getOWLSubClassOfAxiom(df.getOWLThing(), someTop))), Boolean.TRUE);
        line("T A and not some topData {x} satisfiable", ask(() -> km.isSatisfiable(df.getOWLObjectIntersectionOf(cls("A"), df.getOWLObjectComplementOf(someTop)))), Boolean.FALSE);
        line("T instances of some topData {x} contain a", ask(() -> km.getInstances(someTop, false).containsEntity(ind("a"))), Boolean.TRUE);
        // the very axiom the ontology has, asked again
        OWLClassExpression own = df.getOWLDataSomeValuesFrom(df.getOWLTopDataProperty(), df.getOWLDatatype(IRI.create("http://www.w3.org/2001/XMLSchema#string")));
        line("T C sub some topData string (the ontology's own axiom)", ask(() -> km.isEntailed(df.getOWLSubClassOfAxiom(cls("C"), own))), null);
        line("T A and (A or C) satisfiable (control)", ask(() -> km.isSatisfiable(df.getOWLObjectIntersectionOf(cls("A"), df.getOWLObjectUnionOf(cls("A"), cls("C"))))), Boolean.TRUE);
    }

    @Test public void sameKindCardinality() throws Exception {
        OWLReasoner km = load("TransitiveObjectProperty(:r) TransitiveObjectProperty(:s) SubClassOf(:B ObjectMinCardinality(2 :r))\n"
                + "ObjectPropertyAssertion(:r :a :b) ObjectPropertyAssertion(:r :b :c) DifferentIndividuals(:b :c)\n"
                + "ObjectPropertyAssertion(:s :a :b) ObjectPropertyAssertion(:s :b :c) ClassAssertion(:A :a) SubClassOf(:A ObjectOneOf(:a))");
        System.err.println("R8d: K base consistent " + ask(km::isConsistent) + " [" + last + "]");
        for (String n : new String[]{"r", "s"}) {
            OWLClassExpression two = df.getOWLObjectMinCardinality(2, op(n), df.getOWLThing());
            line("K a in min 2 " + n, ask(() -> km.isEntailed(df.getOWLClassAssertionAxiom(two, ind("a")))), Boolean.TRUE);
            line("K A sub min 2 " + n, ask(() -> km.isEntailed(df.getOWLSubClassOfAxiom(cls("A"), two))), Boolean.TRUE);
            line("K A and max 1 " + n + " satisfiable", ask(() -> km.isSatisfiable(df.getOWLObjectIntersectionOf(cls("A"), df.getOWLObjectMaxCardinality(1, op(n), df.getOWLThing())))), Boolean.FALSE);
            line("K instances of min 2 " + n + " contain a", ask(() -> km.getInstances(two, false).containsEntity(ind("a"))), Boolean.TRUE);
        }
        // the ontology's own dropped axiom, asked: B sub min 2 r is not entailed by what km kept
        line("K B sub min 2 r (the ontology's own axiom)", ask(() -> km.isEntailed(df.getOWLSubClassOfAxiom(cls("B"), df.getOWLObjectMinCardinality(2, op("r"), df.getOWLThing())))), null);
        line("K B sub min 1 r (no violation in the query)", ask(() -> km.isEntailed(df.getOWLSubClassOfAxiom(cls("B"), df.getOWLObjectSomeValuesFrom(op("r"), df.getOWLThing())))), null);
    }
}
