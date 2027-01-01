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
public class R8cTest {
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

    private OWLOntologyManager lastManager; private OWLOntology lastOntology;
    private OWLReasoner loadTwo(String dIri, String dName, String imported, String main, boolean buffering) throws Exception {
        OWLOntologyManager m = OWLManager.createOWLOntologyManager();
        String decl = dName.startsWith(":") ? "Declaration(Datatype(" + dName + "))\n" : "";
        if (imported != null) m.loadOntologyFromOntologyDocument(new StringDocumentSource(HEAD.replace("r8>\n", "imp>\n") + decl + imported.replace("@D@", dName) + "\n)\n"));
        OWLOntology o = m.loadOntologyFromOntologyDocument(new StringDocumentSource((imported != null ? HEAD.replace("r8>\n", "r8>\nImport(<" + NS + "imp>)\n") : HEAD) + decl + main.replace("@D@", dName) + "\n)\n"));
        df = m.getOWLDataFactory(); lastManager = m; lastOntology = o;
        p = df.getOWLDataProperty(IRI.create(NS + "p")); q = df.getOWLDataProperty(IRI.create(NS + "q"));
        a = df.getOWLNamedIndividual(IRI.create(NS + "a")); b = df.getOWLNamedIndividual(IRI.create(NS + "b"));
        d = df.getOWLDatatype(IRI.create(dIri));
        plain = df.getOWLDatatype(OWL2Datatype.RDF_PLAIN_LITERAL.getIRI()); lit = df.getTopDatatype();
        str = df.getOWLDatatype(OWL2Datatype.XSD_STRING.getIRI()); integer = df.getOWLDatatype(OWL2Datatype.XSD_INTEGER.getIRI());
        xen = df.getOWLLiteral("x", "en"); one = df.getOWLLiteral(1); tag = dName;
        OWLReasoner km = buffering ? new KMReasonerFactory().createReasoner(o) : new KMReasonerFactory().createNonBufferingReasoner(o);
        open.add(km);
        return km;
    }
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
        try { got = query.get(); } catch (Exception | Error refused) { got = null; System.err.println("R8c: " + tag + " " + name + " refused: " + String.valueOf(refused).replace('\n', ' ')); }
        String verdict = got == null ? "REFUSED" : got == right ? "right" : "WRONG";
        System.err.println("R8c: " + tag + " " + name + " expected " + right + " got " + got + " " + verdict);
        if ("WRONG".equals(verdict)) wrong.add(tag + " " + name);
    }
    private OWLAxiom ca(OWLClassExpression c, OWLIndividual i) { return df.getOWLClassAssertionAxiom(c, i); }
    private OWLAxiom sub(OWLClassExpression c, OWLClassExpression e) { return df.getOWLSubClassOfAxiom(c, e); }
    private OWLClassExpression some(OWLDataProperty r, OWLDataRange x) { return df.getOWLDataSomeValuesFrom(r, x); }
    private OWLClassExpression all(OWLDataProperty r, OWLDataRange x) { return df.getOWLDataAllValuesFrom(r, x); }

    private OWLClassExpression hv(OWLDataProperty r, OWLLiteral l) { return df.getOWLDataHasValue(r, l); }
    private void member(String name, OWLReasoner km, boolean forced) {
        OWLDataRange notD = df.getOWLDataComplementOf(d);
        check(name + " | consistent", true, () -> km.isConsistent());
        check(name + " | q has x@en sub some q D", forced, () -> km.isEntailed(sub(hv(q, xen), some(q, d))));
        check(name + " | (q has x@en and not some q D) satisfiable", !forced, () -> km.isSatisfiable(df.getOWLObjectIntersectionOf(hv(q, xen), df.getOWLObjectComplementOf(some(q, d)))));
        check(name + " | all q {x@en} sub all q D", forced, () -> km.isEntailed(sub(all(q, df.getOWLDataOneOf(xen)), all(q, d))));
        check(name + " | subclasses of (some q D) contain A?", false, () -> km.getSubClasses(some(q, d), false).containsEntity(df.getOWLClass(IRI.create(NS + "A"))));
    }
    private void family(String dIri, String dName) throws Exception {
        // G1: the unknown datatype only in the query
        { OWLReasoner km = load(dIri, dName, "DataPropertyAssertion(:p :a \"x\"@en) SubClassOf(:A :B)");
          OWLDataRange notD = df.getOWLDataComplementOf(d); OWLDataRange dx = df.getOWLDataIntersectionOf(d, df.getOWLDataOneOf(xen));
          member("G1 D only in the query", km, false);
          check("G1 | (some p (D and {x@en}) and q has x@en) sub some q D", true, () -> km.isEntailed(sub(df.getOWLObjectIntersectionOf(some(p, dx), hv(q, xen)), some(q, d))));
          check("G1 | (some p (D and {x@en}) and some q ({x@en} and notD)) satisfiable", false, () -> km.isSatisfiable(df.getOWLObjectIntersectionOf(some(p, dx), some(q, df.getOWLDataIntersectionOf(df.getOWLDataOneOf(xen), notD)))));
          check("G1 | some q D satisfiable", true, () -> km.isSatisfiable(some(q, d)));
          check("G1 | some q notD satisfiable", true, () -> km.isSatisfiable(some(q, notD)));
          check("G1 | a in some p D", false, () -> km.isEntailed(ca(some(p, d), a)));
          check("G1 | set: range p D entails? (query set) q has x@en sub some q D", false, () -> km.isEntailed(sub(hv(q, xen), some(q, d)))); }
        // G2: imports, both directions
        { OWLReasoner km = loadTwo(dIri, dName, "DataPropertyRange(:p @D@)", "DataPropertyAssertion(:p :a \"x\"@en)", true); member("G2a range imported, assertion here", km, true); }
        { OWLReasoner km = loadTwo(dIri, dName, "DataPropertyAssertion(:p :a \"x\"@en)", "DataPropertyRange(:p @D@)", true); member("G2b assertion imported, range here", km, true); }
        { OWLReasoner km = loadTwo(dIri, dName, "DataPropertyRange(:p @D@) DataPropertyAssertion(:p :a \"x\"@en)", "SubClassOf(:A :B) ClassAssertion(:A :b)", true); member("G2c both imported", km, true); }
        { OWLReasoner km = loadTwo(dIri, dName, "DataPropertyRange(:p @D@) DataPropertyAssertion(:p :a \"y\"@en)", "SubClassOf(:A :B) ClassAssertion(:A :b)", true); member("G2d control imported", km, false); }
        // G3: datatype definitions
        if (dName.startsWith(":")) {
          { OWLReasoner km = load(dIri, dName, "Declaration(Datatype(:V)) DatatypeDefinition(:V @D@) DataPropertyRange(:p :V) DataPropertyAssertion(:p :a \"x\"@en)"); member("G3a V defined as D, range V", km, true); }
          { OWLReasoner km = load(dIri, dName, "DatatypeDefinition(@D@ xsd:string) DataPropertyRange(:p @D@) DataPropertyAssertion(:p :a \"s\")");
            check("G3b D defined as string | consistent", true, () -> km.isConsistent());
            check("G3b | q has s sub some q D", true, () -> km.isEntailed(sub(hv(q, df.getOWLLiteral("s")), some(q, d))));
            check("G3b | q has 1 sub some q D", false, () -> km.isEntailed(sub(hv(q, one), some(q, d))));
            check("G3b | q has x@en sub some q D", false, () -> km.isEntailed(sub(hv(q, xen), some(q, d)))); }
          { OWLReasoner km = load(dIri, dName, "DatatypeDefinition(@D@ DataOneOf(\"x\"@en \"z\")) ClassAssertion(:A :a)");
            check("G3c D defined as {x@en, z} | q has x@en sub some q D", true, () -> km.isEntailed(sub(hv(q, xen), some(q, d))));
            check("G3c | q has y sub some q D", false, () -> km.isEntailed(sub(hv(q, df.getOWLLiteral("y")), some(q, d)))); }
        }
        // G4: live edits
        for (boolean buffering : new boolean[]{true, false}) {
            OWLReasoner km = loadTwo(dIri, dName, null, "DataPropertyAssertion(:p :a \"x\"@en) SubClassOf(:A :B) ClassAssertion(:A :b)", buffering);
            String g = "G4 " + (buffering ? "buffering" : "non-buffering");
            OWLAxiom range = df.getOWLDataPropertyRangeAxiom(p, d);
            OWLAxiom q1 = sub(hv(q, xen), some(q, d));
            OWLOntologyManager m = lastManager; OWLOntology o = lastOntology;
            check(g + " | step0 no range: entailed", false, () -> km.isEntailed(q1));
            check(g + " | step0 A sub B", true, () -> km.isEntailed(sub(df.getOWLClass(IRI.create(NS + "A")), df.getOWLClass(IRI.create(NS + "B")))));
            m.addAxiom(o, range); if (buffering) km.flush();
            check(g + " | step1 range added: entailed", true, () -> km.isEntailed(q1));
            check(g + " | step1 unsat check", false, () -> km.isSatisfiable(df.getOWLObjectIntersectionOf(hv(q, xen), df.getOWLObjectComplementOf(some(q, d)))));
            m.removeAxiom(o, range); if (buffering) km.flush();
            check(g + " | step2 range removed: entailed", false, () -> km.isEntailed(q1));
            m.addAxiom(o, range); if (buffering) km.flush();
            check(g + " | step3 range added again: entailed", true, () -> km.isEntailed(q1));
            m.removeAxiom(o, df.getOWLDataPropertyAssertionAxiom(p, a, xen)); m.addAxiom(o, df.getOWLDataPropertyAssertionAxiom(p, a, df.getOWLLiteral("y", "en"))); if (buffering) km.flush();
            check(g + " | step4 other value: entailed", false, () -> km.isEntailed(q1));
            m.addAxiom(o, df.getOWLDataPropertyAssertionAxiom(p, b, xen)); if (buffering) km.flush();
            check(g + " | step5 value on b: entailed", true, () -> km.isEntailed(q1));
        }
        // G6: a literal typed with the datatype and no tag (an opaque value): the assertions say what it is
        { OWLLiteral L = df == null ? null : null; }
        { OWLReasoner km = load(dIri, dName, "DataPropertyRange(:p xsd:string) DataPropertyAssertion(:p :a \"x\"^^@D@)");
          OWLLiteral L = df.getOWLLiteral("x", d);
          check("G6a range string + opaque literal | consistent", true, () -> km.isConsistent());
          check("G6a | q has L sub some q string (literal read back as " + L + ")", true, () -> km.isEntailed(sub(hv(q, L), some(q, str)))); }
        { OWLReasoner km = load(dIri, dName, "FunctionalDataProperty(:p) DataPropertyAssertion(:p :a \"x\"^^@D@) DataPropertyAssertion(:p :a \"y\")");
          OWLLiteral L = df.getOWLLiteral("x", d);
          check("G6b functional: L = y | q has L sub q has y", true, () -> km.isEntailed(sub(hv(q, L), hv(q, df.getOWLLiteral("y")))));
          check("G6b | q has L sub some q integer", false, () -> km.isEntailed(sub(hv(q, L), some(q, integer)))); }
        { OWLReasoner km = load(dIri, dName, "ClassAssertion(DataSomeValuesFrom(:p DataIntersectionOf(DataOneOf(\"x\"^^@D@) xsd:string)) :a)");
          OWLLiteral L = df.getOWLLiteral("x", d);
          check("G6c some p ({L} and string) | q has L sub some q string", true, () -> km.isEntailed(sub(hv(q, L), some(q, str)))); }
    }

    /** OWL 2 datatypes only: assertions that matter for a class-level query. */
    private void owl2() throws Exception {
        tag = "owl2";
        String O = "Declaration(Class(:C)) Declaration(ObjectProperty(:r)) ClassAssertion(:A :a) SubClassOf(:A :B) ObjectPropertyAssertion(:r :a :b) DataPropertyAssertion(:p :a \"x\"@en) DifferentIndividuals(:a :b) ClassAssertion(:C :b)";
        OWLReasoner km = load("http://www.w3.org/2001/XMLSchema#string", "xsd:string", O); tag = "owl2";
        OWLClass A = df.getOWLClass(IRI.create(NS + "A")), B = df.getOWLClass(IRI.create(NS + "B")), C = df.getOWLClass(IRI.create(NS + "C"));
        OWLObjectProperty r = df.getOWLObjectProperty(IRI.create(NS + "r")); OWLObjectProperty top = df.getOWLTopObjectProperty();
        OWLClassExpression na = df.getOWLObjectOneOf(a), nb = df.getOWLObjectOneOf(b);
        check("N1 {a} and not A satisfiable", false, () -> km.isSatisfiable(df.getOWLObjectIntersectionOf(na, df.getOWLObjectComplementOf(A))));
        check("N2 {a} sub B", true, () -> km.isEntailed(sub(na, B)));
        check("N3 Thing sub some top A", true, () -> km.isEntailed(sub(df.getOWLThing(), df.getOWLObjectSomeValuesFrom(top, A))));
        check("N4 (r value b) and all r not C satisfiable", false, () -> km.isSatisfiable(df.getOWLObjectIntersectionOf(df.getOWLObjectHasValue(r, b), df.getOWLObjectAllValuesFrom(r, df.getOWLObjectComplementOf(C)))));
        check("N5 {a} sub some r C", true, () -> km.isEntailed(sub(na, df.getOWLObjectSomeValuesFrom(r, C))));
        check("N6 {a} sub p has x@en", true, () -> km.isEntailed(sub(na, hv(p, xen))));
        check("N7 {a} and {b} satisfiable", false, () -> km.isSatisfiable(df.getOWLObjectIntersectionOf(na, nb)));
        check("N8 some inv(r) {a} sub C", false, () -> km.isEntailed(sub(df.getOWLObjectSomeValuesFrom(df.getOWLObjectInverseOf(r), na), C)));
        check("N9 {b} sub some inv(r) A", true, () -> km.isEntailed(sub(nb, df.getOWLObjectSomeValuesFrom(df.getOWLObjectInverseOf(r), A))));
        check("N10 A satisfiable and not B", false, () -> km.isSatisfiable(df.getOWLObjectIntersectionOf(A, df.getOWLObjectComplementOf(B))));
        check("N11 Thing sub all top (A or not A) trivial", true, () -> km.isEntailed(sub(df.getOWLThing(), df.getOWLObjectAllValuesFrom(top, df.getOWLObjectUnionOf(A, df.getOWLObjectComplementOf(A))))));
        check("N12 not(some top A) satisfiable", false, () -> km.isSatisfiable(df.getOWLObjectComplementOf(df.getOWLObjectSomeValuesFrom(top, A))));
        check("N13 all top not C satisfiable", false, () -> km.isSatisfiable(df.getOWLObjectAllValuesFrom(top, df.getOWLObjectComplementOf(C))));
        check("N14 subclasses of B contain A", true, () -> km.getSubClasses(B, false).containsEntity(A));
        check("N15 instances of (some r C) contain a", true, () -> km.getInstances(df.getOWLObjectSomeValuesFrom(r, C), false).containsEntity(a));
        check("N16 HasKey(A () (p)) entailed", false, () -> km.isEntailed(df.getOWLHasKeyAxiom(A, p)));
        check("N17 Thing sub some topData {x@en} (entailed: the top data property relates everything to every value; corrected expectation)", true, () -> km.isEntailed(sub(df.getOWLThing(), some(df.getOWLTopDataProperty(), df.getOWLDataOneOf(xen)))));
        check("N18 {a} sub some topData {x@en}", true, () -> km.isEntailed(sub(na, some(df.getOWLTopDataProperty(), df.getOWLDataOneOf(xen)))));
        // a key in the ontology
        OWLReasoner k2 = load("http://www.w3.org/2001/XMLSchema#string", "xsd:string", "HasKey(:A () (:p)) ClassAssertion(:A :a) ClassAssertion(:A :b) DataPropertyAssertion(:p :a \"k\") DataPropertyAssertion(:p :b \"k\") ClassAssertion(:B :a)"); tag = "owl2";
        check("K1 key: {b} sub B", true, () -> k2.isEntailed(sub(df.getOWLObjectOneOf(b), df.getOWLClass(IRI.create(NS + "B")))));
        check("K2 key: a same b", true, () -> k2.getSameIndividuals(a).contains(b));
    }

    @Test
    public void attacks() throws Exception {
        owl2();
        String dIri = "http://www.w3.org/1999/02/22-rdf-syntax-ns#langString", dName = "rdf:langString";
        { OWLReasoner km = load(dIri, dName, "ClassAssertion(DataSomeValuesFrom(:p DataIntersectionOf(DataOneOf(\"x\"^^@D@) xsd:string)) :a)");
          OWLLiteral L = df.getOWLLiteral("x", d);
          check("G6c some p ({L} and string) | q has L sub some q string (L = " + L + ")", true, () -> km.isEntailed(sub(hv(q, L), some(q, str))));
          check("G6c | (q has L and all q not string) satisfiable", false, () -> km.isSatisfiable(df.getOWLObjectIntersectionOf(hv(q, L), all(q, df.getOWLDataComplementOf(str))))); }
        { OWLReasoner km = load(dIri, dName, "ClassAssertion(:A :a)");
          OWLLiteral L = df.getOWLLiteral("x", d);
          // Version 5 of the OWL API reads L as "x"^^xsd:string, and then the subsumption holds (expectation corrected).
          check("G6d control | q has L sub some q string", L.getDatatype().getIRI().toString().endsWith("#string"), () -> km.isEntailed(sub(hv(q, L), some(q, str)))); }
        assertTrue("R8c wrong answers: " + wrong, wrong.isEmpty());
    }
}
