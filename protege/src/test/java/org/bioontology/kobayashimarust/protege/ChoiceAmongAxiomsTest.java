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
import java.util.Set;
import java.util.TreeSet;

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertTrue;

/**
 * Two repairs of km's lenient mode choose among the axioms by looking at all of them: a name used as two
 * kinds of entity that exclude each other (the kind with more axioms stays) and an irregular hierarchy of
 * property chains (chains are tried in the order of the text). A text with added query axioms, or without
 * the assertions, can be read differently from the ontology the reasoner has classified (review r8, F4).
 * For each ontology here, every answer about a class expression that is equivalent to a named class must
 * agree with the reasoner's own answer for that class, or be declined. The last tests edit an ontology so
 * that the reading changes, and compare with a fresh reasoner.
 */
public class ChoiceAmongAxiomsTest {
    private static final String NS = "http://ex.org/";
    private static final String HEAD = "Prefix(:=<" + NS + ">)\nPrefix(owl:=<http://www.w3.org/2002/07/owl#>)\n"
            + "Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)\n"
            + "Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\nOntology(<" + NS + "choice>\n"
            + "Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C)) Declaration(Class(:A2)) Declaration(Class(:B2))\n"
            + "Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s)) Declaration(DataProperty(:q))\n"
            + "Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b)) Declaration(NamedIndividual(:c))\n";
    private static final String PUN = "Declaration(ObjectProperty(:p)) Declaration(DataProperty(:p))\n";
    private static final String O1 = "SubClassOf(:B ObjectSomeValuesFrom(:p owl:Nothing))\n";
    private static final String O2 = "SubClassOf(:B2 ObjectSomeValuesFrom(:p owl:Nothing))\n";
    private static final String D1 = "SubClassOf(:A ObjectIntersectionOf(DataSomeValuesFrom(:p xsd:integer) DataAllValuesFrom(:p xsd:string)))\n";
    private static final String D2 = "SubClassOf(:A2 ObjectIntersectionOf(DataSomeValuesFrom(:p xsd:integer) DataAllValuesFrom(:p xsd:string)))\n";
    private static final String[] NAMED = {"A", "B", "A2", "B2", "C"};

    @BeforeClass
    public static void setUp() { HermitDifferentialTest.locateKm(); }
    private final List<OWLReasoner> open = new ArrayList<>();
    private static final List<String> wrong = new ArrayList<>();
    @After
    public void closeReasoners() { for (OWLReasoner r : open) r.dispose(); }
    private OWLDataFactory df;
    private OWLOntology ontology;

    private OWLReasoner load(String axioms) throws Exception {
        ontology = OWLManager.createOWLOntologyManager()
                .loadOntologyFromOntologyDocument(new StringDocumentSource(HEAD + axioms + "\n)\n"));
        df = ontology.getOWLOntologyManager().getOWLDataFactory();
        OWLReasoner km = new KMReasonerFactory().createReasoner(ontology);
        open.add(km);
        return km;
    }
    private OWLClass cls(String n) { return df.getOWLClass(IRI.create(NS + n)); }
    private interface Q { boolean get() throws Exception; }
    private static Boolean ask(Q q) {
        try { return q.get(); } catch (Exception | Error declined) { return null; }
    }
    private static void line(String name, Boolean got, boolean right) {
        System.err.println("CAA: " + name + " expected " + right + " got " + got
                + (got == null ? " REFUSED" : got == right ? " right" : " WRONG"));
        if (got != null && got != right) wrong.add(name);
    }

    /** Every named class against expressions that mean the same class. */
    private void agree(String tag, String axioms, OWLClassExpression... tops) throws Exception {
        OWLReasoner km = load(axioms);
        if (!Boolean.TRUE.equals(ask(km::isConsistent))) {
            System.err.println("CAA: " + tag + " not consistent or declined: nothing to compare");
            return;
        }
        for (String name : NAMED) {
            OWLClass c = cls(name);
            Boolean sat = ask(() -> km.isSatisfiable(c));
            if (sat == null) continue;
            List<OWLClassExpression> same = new ArrayList<>();
            same.add(df.getOWLObjectIntersectionOf(c, df.getOWLObjectUnionOf(c, cls("C"), cls("A"))));
            for (OWLClassExpression top : tops) same.add(df.getOWLObjectIntersectionOf(c, top));
            int i = 0;
            for (OWLClassExpression e : same) {
                String id = tag + " " + name + " form " + (i++);
                line(id + " satisfiable", ask(() -> km.isSatisfiable(e)), sat);
                line(id + " sub Nothing", ask(() -> km.isEntailed(df.getOWLSubClassOfAxiom(e, df.getOWLNothing()))), !sat);
                line(id + " equivalents contain Nothing", ask(() -> km.getEquivalentClasses(e).contains(df.getOWLNothing())), !sat);
                line(id + " superclasses contain " + name, ask(() -> !sat || km.getSuperClasses(e, false).containsEntity(c)
                        || km.getEquivalentClasses(e).contains(c)), true);
            }
        }
    }

    private OWLClassExpression dataTop(String p) { return df.getOWLDataMinCardinality(0, df.getOWLDataProperty(IRI.create(NS + p))); }
    private OWLClassExpression objectTop(String p) { return df.getOWLObjectMinCardinality(0, df.getOWLObjectProperty(IRI.create(NS + p))); }

    @Test
    public void aNameUsedAsObjectAndAsDataProperty() throws Exception {
        String[][] cases = {
            {"tie", O1 + D1}, {"tie, other order", D1 + O1}, {"two each", O1 + O2 + D1 + D2},
            {"object wins", O1 + O2 + D1}, {"data wins", O1 + D1 + D2},
            {"data uses are assertions", O1 + "DataPropertyAssertion(:p :a \"1\"^^xsd:integer) DataPropertyAssertion(:p :b \"2\"^^xsd:integer)\n"},
            {"object uses are assertions", D1 + "ObjectPropertyAssertion(:p :a :b) ObjectPropertyAssertion(:p :b :c)\n"},
            {"one assertion turns it", O1 + D1 + "DataPropertyAssertion(:p :a \"1\"^^xsd:integer)\n"},
        };
        for (String[] c : cases) {
            load(PUN + c[1]);
            agree("object/data " + c[0], PUN + c[1], dataTop("p"), objectTop("p"));
        }
        assertTrue("wrong answers: " + wrong, wrong.isEmpty());
    }

    @Test
    public void aNameUsedAsClassAndAsDatatype() throws Exception {
        String pun = "Declaration(Class(:K)) Declaration(Datatype(:K))\n";
        String c1 = "SubClassOf(:B ObjectIntersectionOf(:K ObjectComplementOf(:K)))\n";
        String c2 = "SubClassOf(:B2 ObjectIntersectionOf(:K ObjectComplementOf(:K)))\n";
        String d1 = "SubClassOf(:A ObjectIntersectionOf(DataSomeValuesFrom(:q :K) DataAllValuesFrom(:q DataComplementOf(:K))))\n";
        String d2 = "SubClassOf(:A2 ObjectIntersectionOf(DataSomeValuesFrom(:q :K) DataAllValuesFrom(:q DataComplementOf(:K))))\n";
        String[][] cases = {
            {"tie", c1 + d1}, {"tie, other order", d1 + c1}, {"class wins", c1 + c2 + d1}, {"datatype wins", c1 + d1 + d2},
            {"class uses are assertions", d1 + "ClassAssertion(:K :a) ClassAssertion(:K :b)\n"},
        };
        for (String[] c : cases) {
            load(pun + c[1]);
            OWLClass k = cls("K");
            OWLDatatype kd = df.getOWLDatatype(IRI.create(NS + "K"));
            OWLDataProperty q = df.getOWLDataProperty(IRI.create(NS + "q"));
            agree("class/datatype " + c[0], pun + c[1],
                    df.getOWLObjectUnionOf(k, df.getOWLObjectComplementOf(k)),
                    df.getOWLDataAllValuesFrom(q, df.getOWLDataUnionOf(kd, df.getOWLDataComplementOf(kd))));
        }
        assertTrue("wrong answers: " + wrong, wrong.isEmpty());
    }

    @Test
    public void anIrregularHierarchyOfPropertyChains() throws Exception {
        // Each chain alone is fine; together they ask for r before s and s before r. km keeps the first.
        String first = "SubObjectPropertyOf(ObjectPropertyChain(:s :r :s) :r)\n";
        String second = "SubObjectPropertyOf(ObjectPropertyChain(:r :s :r) :s)\n";
        String use = "ObjectPropertyAssertion(:s :a :b) ObjectPropertyAssertion(:r :b :c) ObjectPropertyAssertion(:s :c :a)\n"
                + "SubClassOf(:B ObjectSomeValuesFrom(:r owl:Nothing)) ClassAssertion(:A :a)\n";
        for (String[] c : new String[][]{{"first, second", first + second + use}, {"second, first", second + first + use}}) {
            load(c[1]);
            OWLObjectProperty r = df.getOWLObjectProperty(IRI.create(NS + "r")), s = df.getOWLObjectProperty(IRI.create(NS + "s"));
            agree("chains " + c[0], c[1], df.getOWLObjectMinCardinality(0, r), df.getOWLObjectAllValuesFrom(s, df.getOWLThing()));
        }
        assertTrue("wrong answers: " + wrong, wrong.isEmpty());
    }

    private static Set<String> unsatisfiable(OWLReasoner km) {
        Set<String> out = new TreeSet<>();
        for (OWLClass c : km.getUnsatisfiableClasses().getEntities()) out.add(c.getIRI().toString());
        return out;
    }

    /** An edit that changes which kind has more axioms: everything kept from before must be computed again. */
    @Test
    public void anEditThatTurnsTheChoice() throws Exception {
        OWLReasoner km = load(PUN + O1 + O2 + D1);
        OWLOntologyManager manager = ontology.getOWLOntologyManager();
        assertTrue(km.isConsistent());
        km.getUnsatisfiableClasses();
        ask(() -> km.isSatisfiable(df.getOWLObjectIntersectionOf(cls("A"), cls("C")))); // declined; nothing may stay from it
        OWLDataProperty p = df.getOWLDataProperty(IRI.create(NS + "p"));
        OWLDatatype integer = df.getOWLDatatype(IRI.create("http://www.w3.org/2001/XMLSchema#integer"));
        OWLDatatype string = df.getOWLDatatype(IRI.create("http://www.w3.org/2001/XMLSchema#string"));
        List<OWLAxiom> added = new ArrayList<>();
        for (String n : new String[]{"A2", "C"}) {
            added.add(df.getOWLSubClassOfAxiom(cls(n), df.getOWLObjectIntersectionOf(
                    df.getOWLDataSomeValuesFrom(p, integer), df.getOWLDataAllValuesFrom(p, string))));
        }
        for (int step = 0; step < 3; step++) {
            if (step == 0 || step == 2) for (OWLAxiom ax : added) manager.addAxiom(ontology, ax);
            else for (OWLAxiom ax : added) manager.removeAxiom(ontology, ax);
            km.flush();
            OWLReasoner fresh = new KMReasonerFactory().createReasoner(ontology);
            open.add(fresh);
            assertEquals("step " + step + ": consistency", fresh.isConsistent(), km.isConsistent());
            assertEquals("step " + step + ": unsatisfiable classes", unsatisfiable(fresh), unsatisfiable(km));
            for (String n : NAMED) {
                assertEquals("step " + step + ": superclasses of " + n,
                        fresh.getSuperClasses(cls(n), false).getFlattened(), km.getSuperClasses(cls(n), false).getFlattened());
            }
        }
    }
}
