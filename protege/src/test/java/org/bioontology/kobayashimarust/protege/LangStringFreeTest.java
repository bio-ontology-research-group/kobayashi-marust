package org.bioontology.kobayashimarust.protege;

import org.junit.After;
import org.junit.BeforeClass;
import org.junit.Test;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.io.StringDocumentSource;
import org.semanticweb.owlapi.model.IRI;
import org.semanticweb.owlapi.model.OWLAxiom;
import org.semanticweb.owlapi.model.OWLClass;
import org.semanticweb.owlapi.model.OWLDataFactory;
import org.semanticweb.owlapi.model.OWLDataProperty;
import org.semanticweb.owlapi.model.OWLDatatype;
import org.semanticweb.owlapi.model.OWLNamedIndividual;
import org.semanticweb.owlapi.model.OWLOntology;
import org.semanticweb.owlapi.reasoner.OWLReasoner;
import org.semanticweb.owlapi.vocab.OWL2Datatype;

import java.util.ArrayList;
import java.util.List;

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertTrue;

/**
 * {@code rdf:langString} is not a datatype of the OWL 2 datatype map (issue
 * #15). The reasoner reads it as a free datatype: an arbitrary set of data
 * values, and it reports what holds under every reading. Until 2.1.5 the
 * plugin's shortcuts for range and assertion queries took the integers to
 * lie outside it, while the reasoner behind them did not.
 *
 * <p>An answer is {@code TRUE}, {@code FALSE} or a refusal (an exception);
 * a refusal is accepted, the other answer never.
 */
public class LangStringFreeTest {

    private static final String NS = "http://ex.org/";
    private static final String HEAD = "Prefix(:=<" + NS + ">)\n"
            + "Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n"
            + "Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)\n"
            + "Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n"
            + "Ontology(<" + NS + "langstring>\n"
            + "Declaration(Class(:A)) Declaration(Class(:B))\n"
            + "Declaration(DataProperty(:p)) Declaration(DataProperty(:q))\n"
            + "Declaration(NamedIndividual(:a))\n";

    @BeforeClass
    public static void setUp() {
        HermitDifferentialTest.locateKm();
    }

    private final List<OWLReasoner> open = new ArrayList<>();

    @After
    public void closeReasoners() {
        for (OWLReasoner r : open) r.dispose();
    }

    private OWLDataFactory df;
    private OWLDataProperty p;
    private OWLNamedIndividual a;
    private OWLDatatype langString;

    private OWLReasoner load(String axioms) throws Exception {
        OWLOntology o = OWLManager.createOWLOntologyManager()
                .loadOntologyFromOntologyDocument(new StringDocumentSource(HEAD + axioms + "\n)\n"));
        df = o.getOWLOntologyManager().getOWLDataFactory();
        p = df.getOWLDataProperty(IRI.create(NS + "p"));
        a = df.getOWLNamedIndividual(IRI.create(NS + "a"));
        langString = df.getOWLDatatype(IRI.create("http://www.w3.org/1999/02/22-rdf-syntax-ns#langString"));
        OWLReasoner km = new KMReasonerFactory().createReasoner(o);
        open.add(km);
        return km;
    }

    /** TRUE, FALSE, or null when the reasoner refuses the query. */
    private static Boolean ask(OWLReasoner km, OWLAxiom axiom) {
        try {
            return km.isEntailed(axiom);
        } catch (RuntimeException refused) {
            System.err.println("LangStringFreeTest: refused " + axiom + ": " + refused);
            return null;
        }
    }

    private static void never(Boolean wrong, Boolean got, String what) {
        assertTrue(what + ": got " + got, got == null || !got.equals(wrong));
    }

    /** A range stated on a super-property holds for the sub-property under every reading. */
    @Test
    public void rangeOfASuperPropertyIsEntailed() throws Exception {
        OWLReasoner km = load("SubDataPropertyOf(:p :q) DataPropertyRange(:q rdf:langString) ClassAssertion(:A :a)");
        assertTrue(km.isConsistent());
        never(Boolean.FALSE, ask(km, df.getOWLDataPropertyRangeAxiom(p, langString)), "range of the sub-property");
    }

    /** The same range written as a class axiom. */
    @Test
    public void rangeWrittenAsAClassAxiomIsEntailed() throws Exception {
        OWLReasoner km = load("SubDataPropertyOf(:p :q) SubClassOf(owl:Thing DataAllValuesFrom(:q rdf:langString)) "
                + "ClassAssertion(:A :a)");
        assertTrue(km.isConsistent());
        never(Boolean.FALSE, ask(km, df.getOWLDataPropertyRangeAxiom(p, langString)), "range of the sub-property");
    }

    /** No range follows where none is stated. */
    @Test
    public void rangeIsNotEntailedWithoutAReason() throws Exception {
        OWLReasoner km = load("SubDataPropertyOf(:p :q) ClassAssertion(:A :a)");
        never(Boolean.TRUE, ask(km, df.getOWLDataPropertyRangeAxiom(p, langString)), "range without an axiom");
    }

    /**
     * The set may contain the integer 1: an integer value with this range is
     * consistent, and neither the assertion nor its negation follows.
     */
    @Test
    public void anIntegerIsNotKnownToLieOutside() throws Exception {
        OWLReasoner km = load("DataPropertyRange(:p rdf:langString) ClassAssertion(:A :a)");
        assertTrue(km.isConsistent());
        never(Boolean.TRUE, ask(km, df.getOWLNegativeDataPropertyAssertionAxiom(p, a,
                df.getOWLLiteral("1", OWL2Datatype.XSD_INTEGER))), "negative assertion of an integer");
        never(Boolean.TRUE, ask(km, df.getOWLDataPropertyAssertionAxiom(p, a,
                df.getOWLLiteral("1", OWL2Datatype.XSD_INTEGER))), "assertion of an integer");
    }

    /** TRUE, FALSE, or null when the reasoner refuses the ontology. */
    private Boolean consistent(String axioms) throws Exception {
        try {
            return load(axioms).isConsistent();
        } catch (RuntimeException refused) {
            System.err.println("LangStringFreeTest: refused consistency of " + axioms + ": " + refused);
            return null;
        }
    }

    /** An integer may lie in the set: consistent under the free reading. */
    @Test
    public void anIntegerValueWithTheRangeIsNotInconsistent() throws Exception {
        never(Boolean.FALSE, consistent("DataPropertyRange(:p rdf:langString) DataPropertyAssertion(:p :a \"1\"^^xsd:integer)"),
                "an integer value with the range rdf:langString");
    }

    /** A language-tagged string with the range: consistent under every reading. */
    @Test
    public void aLanguageTaggedValueWithTheRangeIsNotInconsistent() throws Exception {
        never(Boolean.FALSE, consistent("DataPropertyRange(:p rdf:langString) DataPropertyAssertion(:p :a \"x\"@en)"),
                "a language-tagged value with the range rdf:langString");
    }

    /**
     * Two ranges, one of them {@code rdf:langString}: the set may contain
     * integers, so the property is not known to be empty.
     */
    @Test
    public void aPropertyWithASecondRangeIsNotEmpty() throws Exception {
        Boolean bottom;
        try {
            OWLReasoner km = load("DataPropertyRange(:p rdf:langString) DataPropertyRange(:p xsd:integer) ClassAssertion(:A :a)");
            bottom = km.getBottomDataPropertyNode().contains(p);
        } catch (RuntimeException refused) {
            System.err.println("LangStringFreeTest: refused the data property hierarchy: " + refused);
            bottom = null;
        }
        never(Boolean.TRUE, bottom, "p is equivalent to owl:bottomDataProperty");
    }

    /** Nor are two properties disjoint because one has the range {@code rdf:langString}. */
    @Test
    public void propertiesAreNotDisjointByThisRange() throws Exception {
        Boolean disjoint;
        try {
            OWLReasoner km = load("DataPropertyRange(:p rdf:langString) DataPropertyRange(:q xsd:integer) ClassAssertion(:A :a)");
            OWLDataProperty q = df.getOWLDataProperty(IRI.create(NS + "q"));
            disjoint = km.getDisjointDataProperties(p).containsEntity(q);
        } catch (RuntimeException refused) {
            System.err.println("LangStringFreeTest: refused disjoint data properties: " + refused);
            disjoint = null;
        }
        never(Boolean.TRUE, disjoint, "p and q are disjoint");
    }

    /** The ontology of the issue: classified, with the expected hierarchy. */
    @Test
    public void theIssueOntologyIsClassified() throws Exception {
        StringBuilder names = new StringBuilder();
        for (int i = 1; i <= 11; i++) names.append(" :i").append(i);
        OWLReasoner km = load("Declaration(Class(:Role)) Declaration(Class(:Form)) Declaration(Class(:C)) "
                + "Declaration(ObjectProperty(:argument)) "
                + "SubClassOf(:Role ObjectSomeValuesFrom(:argument :A)) "
                + "EquivalentClasses(:A ObjectUnionOf(:B :C)) "
                + "SubClassOf(:B ObjectOneOf(" + names + ")) "
                + "SubClassOf(:Form DataMinCardinality(1 :p rdf:langString))");
        assertTrue(km.isConsistent());
        OWLClass ca = df.getOWLClass(IRI.create(NS + "A"));
        OWLClass cb = df.getOWLClass(IRI.create(NS + "B"));
        OWLClass form = df.getOWLClass(IRI.create(NS + "Form"));
        assertTrue(km.getSuperClasses(cb, false).containsEntity(ca));
        assertFalse(km.getSuperClasses(form, false).containsEntity(ca));
        assertEquals(1, km.getUnsatisfiableClasses().getSize());
    }
}
