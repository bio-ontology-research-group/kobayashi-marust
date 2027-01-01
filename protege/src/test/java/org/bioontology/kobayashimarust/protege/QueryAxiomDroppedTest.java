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

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertTrue;

/**
 * The plugin runs km in its lenient mode, which leaves out axioms that are not OWL 2 DL. When that happens to
 * an axiom the plugin added for a query, the rows answer the ontology without the query; read as the answer
 * they gave "not entailed" for entailed axioms (review r8, F2). Each query here is outside OWL 2 DL and
 * entailed: the plugin may decline it or answer true, never false. The controls check that an ontology which
 * itself has such an axiom still gets its ordinary queries answered.
 */
public class QueryAxiomDroppedTest {
    private static final String NS = "http://ex.org/";
    private static final String HEAD = "Prefix(:=<" + NS + ">)\nPrefix(owl:=<http://www.w3.org/2002/07/owl#>)\n"
            + "Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\nOntology(<" + NS + "dropped>\n"
            + "Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C))\n"
            + "Declaration(ObjectProperty(:r)) Declaration(DataProperty(:p))\n"
            + "Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b)) Declaration(NamedIndividual(:c))\n";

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
    private interface Q { boolean get() throws Exception; }

    /** The value of an entailed (or unsatisfiable) query: the right answer, or declined. */
    private static void neverThe(boolean wrong, String name, Q query) {
        Boolean got;
        try { got = query.get(); } catch (Exception | Error declined) { got = null; }
        System.err.println("QAD: " + name + " got " + got + (got == null ? " REFUSED" : got == wrong ? " WRONG" : " right"));
        assertTrue(name + ": answered " + got, got == null || got != wrong);
    }

    @Test
    public void topDataPropertyInAQueryExpression() throws Exception {
        OWLReasoner km = load("ClassAssertion(:A :a) DataPropertyAssertion(:p :a \"x\"@en)");
        OWLLiteral x = df.getOWLLiteral("x", "en");
        OWLClassExpression someTop = df.getOWLDataSomeValuesFrom(df.getOWLTopDataProperty(), df.getOWLDataOneOf(x));
        neverThe(false, "{a} sub some topData {x}", () -> km.isEntailed(df.getOWLSubClassOfAxiom(df.getOWLObjectOneOf(ind("a")), someTop)));
        neverThe(false, "Thing sub some topData {x}", () -> km.isEntailed(df.getOWLSubClassOfAxiom(df.getOWLThing(), someTop)));
        neverThe(false, "A sub some topData {x}", () -> km.isEntailed(df.getOWLSubClassOfAxiom(cls("A"), someTop)));
        neverThe(false, "a in some topData {x}", () -> km.isEntailed(df.getOWLClassAssertionAxiom(someTop, ind("a"))));
        neverThe(true, "A and not some topData {x} satisfiable", () -> km.isSatisfiable(
                df.getOWLObjectIntersectionOf(cls("A"), df.getOWLObjectComplementOf(someTop))));
        neverThe(false, "instances of some topData {x} contain a", () -> km.getInstances(someTop, false).containsEntity(ind("a")));
        neverThe(false, "subclasses of some topData {x} contain A", () -> km.getSubClasses(someTop, false).containsEntity(cls("A")));
        neverThe(false, "equivalents of some topData {x} contain Thing", () -> km.getEquivalentClasses(someTop).contains(df.getOWLThing()));
    }

    @Test
    public void cardinalityOnATransitivePropertyInAQuery() throws Exception {
        OWLReasoner km = load("TransitiveObjectProperty(:r) ObjectPropertyAssertion(:r :a :b) ObjectPropertyAssertion(:r :b :c)"
                + " DifferentIndividuals(:b :c) ClassAssertion(:A :a) SubClassOf(:A ObjectOneOf(:a))");
        OWLObjectProperty r = df.getOWLObjectProperty(IRI.create(NS + "r"));
        OWLClassExpression two = df.getOWLObjectMinCardinality(2, r, df.getOWLThing());
        neverThe(false, "a in min 2 r", () -> km.isEntailed(df.getOWLClassAssertionAxiom(two, ind("a"))));
        neverThe(false, "{a} sub min 2 r", () -> km.isEntailed(df.getOWLSubClassOfAxiom(df.getOWLObjectOneOf(ind("a")), two)));
        neverThe(false, "A sub min 2 r", () -> km.isEntailed(df.getOWLSubClassOfAxiom(cls("A"), two)));
        neverThe(true, "A and max 1 r satisfiable", () -> km.isSatisfiable(
                df.getOWLObjectIntersectionOf(cls("A"), df.getOWLObjectMaxCardinality(1, r, df.getOWLThing()))));
        neverThe(false, "instances of min 2 r contain a", () -> km.getInstances(two, false).containsEntity(ind("a")));
    }

    @Test
    public void anOntologyWithSuchAnAxiomStillAnswersOrdinaryQueries() throws Exception {
        // The cardinality on the transitive property is outside OWL 2 DL: km leaves it out of the
        // ontology and says so. The same note comes back with every query, and must not decline them.
        OWLReasoner km = load("TransitiveObjectProperty(:r) SubClassOf(:B ObjectMinCardinality(2 :r))"
                + " SubClassOf(:A :C) ClassAssertion(:A :a)");
        assertTrue(km.isConsistent());
        assertEquals(true, km.isEntailed(df.getOWLSubClassOfAxiom(
                df.getOWLObjectIntersectionOf(cls("A"), cls("B")), cls("C"))));
        assertEquals(false, km.isEntailed(df.getOWLSubClassOfAxiom(
                df.getOWLObjectIntersectionOf(cls("C"), cls("B")), cls("A"))));
        assertEquals(true, km.isSatisfiable(df.getOWLObjectIntersectionOf(cls("A"), cls("B"))));
        assertTrue(km.getInstances(df.getOWLObjectUnionOf(cls("C"), cls("B")), false).containsEntity(ind("a")));
    }
}
