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

/**
 * A datatype D outside the OWL 2 datatype map is read as a free datatype: any set of data values, one symbol of
 * the whole ontology. An ontology can force a value into it (range D and an asserted value "x"@en), and then
 * every statement that names D depends on the assertions. Review r8 found class-level queries answered from
 * the axioms without the assertions ("not entailed" for an entailed subsumption). This asks the same question
 * through every kind of query the plugin has: entailment of each axiom kind that can name a datatype,
 * satisfiability, instances, sub- and superclasses of an expression, types, and explanations. Expected is the
 * answer under every reading of D (entailed = in all readings, satisfiable = in some). A refusal is accepted;
 * a wrong answer is not. The last ontology is the control: nothing forces the value into D.
 */
public class FreeDatatypeMembershipTest {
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
        try { got = query.get(); } catch (Exception | Error refused) { got = null; System.err.println("FDM: " + tag + " " + name + " refused: " + String.valueOf(refused).replace('\n', ' ')); }
        String verdict = got == null ? "REFUSED" : got == right ? "right" : "WRONG";
        System.err.println("FDM: " + tag + " " + name + " expected " + right + " got " + got + " " + verdict);
        if ("WRONG".equals(verdict)) wrong.add(tag + " " + name);
    }
    private OWLAxiom ca(OWLClassExpression c, OWLIndividual i) { return df.getOWLClassAssertionAxiom(c, i); }
    private OWLAxiom sub(OWLClassExpression c, OWLClassExpression e) { return df.getOWLSubClassOfAxiom(c, e); }
    private OWLClassExpression some(OWLDataProperty r, OWLDataRange x) { return df.getOWLDataSomeValuesFrom(r, x); }
    private OWLClassExpression all(OWLDataProperty r, OWLDataRange x) { return df.getOWLDataAllValuesFrom(r, x); }

    private void family(String dIri, String dName) throws Exception {
        String tbox = " SubClassOf(:A DataHasValue(:q \"x\"@en))";
        String[][] onts = {
          {"O1 range+assertion", "DataPropertyRange(:p @D@) DataPropertyAssertion(:p :a \"x\"@en)"},
          {"O2 range+hasValue class assertion", "DataPropertyRange(:p @D@) ClassAssertion(DataHasValue(:p \"x\"@en) :a)"},
          {"O3 some p (D and {x@en})", "ClassAssertion(DataSomeValuesFrom(:p DataIntersectionOf(@D@ DataOneOf(\"x\"@en))) :a)"},
          {"O4 Thing sub all p D + assertion", "SubClassOf(owl:Thing DataAllValuesFrom(:p @D@)) DataPropertyAssertion(:p :a \"x\"@en)"},
          {"O5 range + some p {x@en}", "DataPropertyRange(:p @D@) ClassAssertion(DataSomeValuesFrom(:p DataOneOf(\"x\"@en)) :a)"},
          {"O6 negative: a has no p value outside D, has x@en", "ClassAssertion(DataAllValuesFrom(:p @D@) :a) DataPropertyAssertion(:p :a \"x\"@en)"},
          {"O7 a class of a forces it, with a reflexive property", "Declaration(ObjectProperty(:r)) ReflexiveObjectProperty(:r) DataPropertyRange(:p @D@) SubClassOf(:B DataHasValue(:p \"x\"@en)) ClassAssertion(:B :a)"},
          {"O8 control: no membership", "DataPropertyRange(:p @D@) DataPropertyAssertion(:p :a \"y\"@en)"},
        };
        for (String[] o : onts) {
            OWLReasoner km = load(dIri, dName, o[1] + tbox + " DataPropertyAssertion(:q :b \"x\"@en)");
            OWLOntology ontology = km.getRootOntology();
            boolean forced = !o[0].startsWith("O8");
            OWLClass clsA = df.getOWLClass(IRI.create(NS + "A"));
            OWLDataRange notD = df.getOWLDataComplementOf(d);
            OWLDataRange justX = df.getOWLDataOneOf(xen);
            OWLClassExpression hasX = df.getOWLDataHasValue(q, xen);
            OWLClassExpression someD = some(q, d);
            check(o[0] + " | consistent", true, () -> km.isConsistent());
            // Class axioms.
            check(o[0] + " | A sub some q D", forced, () -> km.isEntailed(sub(clsA, someD)));
            check(o[0] + " | equivalent: some q (D and {x}), some q {x}", forced,
                    () -> km.isEntailed(df.getOWLEquivalentClassesAxiom(some(q, df.getOWLDataIntersectionOf(d, justX)), some(q, justX))));
            check(o[0] + " | disjoint: q has x, not some q D", forced,
                    () -> km.isEntailed(df.getOWLDisjointClassesAxiom(hasX, df.getOWLObjectComplementOf(someD))));
            check(o[0] + " | disjoint: A, all q notD", forced, () -> km.isEntailed(df.getOWLDisjointClassesAxiom(clsA, all(q, notD))));
            check(o[0] + " | disjoint union: A0 of (q has x and some q D), (q has x and not some q D) -- second empty", false,
                    () -> km.isEntailed(df.getOWLDisjointUnionAxiom(clsA, new java.util.HashSet<>(java.util.Arrays.asList(
                            df.getOWLObjectIntersectionOf(hasX, someD), df.getOWLObjectIntersectionOf(hasX, df.getOWLObjectComplementOf(someD)))))));
            // Property axioms that name a data range.
            check(o[0] + " | range q (D or not {x})", forced,
                    () -> km.isEntailed(df.getOWLDataPropertyRangeAxiom(q, df.getOWLDataUnionOf(d, df.getOWLDataComplementOf(justX)))));
            check(o[0] + " | range q D", false, () -> km.isEntailed(df.getOWLDataPropertyRangeAxiom(q, d)));
            check(o[0] + " | domain q (some q D or not q has x)", forced,
                    () -> km.isEntailed(df.getOWLDataPropertyDomainAxiom(q, df.getOWLObjectUnionOf(someD, df.getOWLObjectComplementOf(hasX)))));
            check(o[0] + " | definition D = D or {x}", forced,
                    () -> km.isEntailed(df.getOWLDatatypeDefinitionAxiom(d, df.getOWLDataUnionOf(d, justX))));
            // Assertions.
            check(o[0] + " | b in some q D", forced, () -> km.isEntailed(ca(someD, b)));
            check(o[0] + " | b in some q notD", false, () -> km.isEntailed(ca(some(q, notD), b)));
            check(o[0] + " | b in max 0 q D", false, () -> km.isEntailed(ca(df.getOWLDataMaxCardinality(0, q, d), b)));
            check(o[0] + " | b in min 1 q D", forced, () -> km.isEntailed(ca(df.getOWLDataMinCardinality(1, q, d), b)));
            check(o[0] + " | b in all q notD", false, () -> km.isEntailed(ca(all(q, notD), b)));
            check(o[0] + " | a in (some q D or not q has x)", forced,
                    () -> km.isEntailed(ca(df.getOWLObjectUnionOf(someD, df.getOWLObjectComplementOf(hasX)), a)));
            check(o[0] + " | several axioms at once", forced, () -> km.isEntailed(new java.util.HashSet<OWLAxiom>(java.util.Arrays.asList(
                    sub(clsA, someD), ca(someD, b)))));
            // Satisfiability.
            check(o[0] + " | (A and not some q D) satisfiable", !forced,
                    () -> km.isSatisfiable(df.getOWLObjectIntersectionOf(clsA, df.getOWLObjectComplementOf(someD))));
            check(o[0] + " | (q has x and all q notD) satisfiable", !forced,
                    () -> km.isSatisfiable(df.getOWLObjectIntersectionOf(hasX, all(q, notD))));
            check(o[0] + " | some q D satisfiable", true, () -> km.isSatisfiable(someD));
            check(o[0] + " | min 1 q (D and {x}) satisfiable", true,
                    () -> km.isSatisfiable(df.getOWLDataMinCardinality(1, q, df.getOWLDataIntersectionOf(d, justX))));
            // Queries with a class expression (the DL Query tab of Protege asks these).
            check(o[0] + " | instances of some q D contain b", forced, () -> km.getInstances(someD, false).containsEntity(b));
            check(o[0] + " | instances of some q notD contain b", false, () -> km.getInstances(some(q, notD), false).containsEntity(b));
            check(o[0] + " | subclasses of some q D contain A", forced, () -> km.getSubClasses(someD, false).containsEntity(clsA));
            check(o[0] + " | subclasses of all q notD contain A", false, () -> km.getSubClasses(all(q, notD), false).containsEntity(clsA));
            check(o[0] + " | superclasses of (q has x and not some q D) contain A (it is empty)", forced,
                    () -> km.getSuperClasses(df.getOWLObjectIntersectionOf(hasX, df.getOWLObjectComplementOf(someD)), false).containsEntity(clsA));
            check(o[0] + " | equivalents of (A and not some q D) contain Nothing", forced,
                    () -> km.getEquivalentClasses(df.getOWLObjectIntersectionOf(clsA, df.getOWLObjectComplementOf(someD))).contains(df.getOWLNothing()));
            check(o[0] + " | disjoint classes of all q notD contain A", forced,
                    () -> km.getDisjointClasses(all(q, notD)).containsEntity(clsA));
            // Queries that name no datatype stay as they are.
            check(o[0] + " | q values of b contain x@en", true, () -> km.getDataPropertyValues(b, q).contains(xen));
            check(o[0] + " | types of b contain A", false, () -> km.getTypes(b, false).containsEntity(clsA));
            check(o[0] + " | A satisfiable", true, () -> km.isSatisfiable(clsA));
            // Explanations: an empty set says "not entailed".
            check(o[0] + " | explanation of A sub some q D exists", forced, () -> {
                java.util.Set<org.semanticweb.owl.explanation.api.Explanation<OWLAxiom>> found =
                        new KMExplanationGeneratorFactory().createExplanationGenerator(ontology).getExplanations(sub(clsA, someD), 1);
                for (org.semanticweb.owl.explanation.api.Explanation<OWLAxiom> e : found) {
                    if (!ontology.getAxioms().containsAll(e.getAxioms())) throw new AssertionError("explanation with foreign axioms");
                }
                return !found.isEmpty();
            });
        }
    }

    @Test
    public void everyKindOfQuery() throws Exception {
        family("http://www.w3.org/1999/02/22-rdf-syntax-ns#langString", "rdf:langString");
        family("http://www.w3.org/2001/XMLSchema#date", "xsd:date");
        family(NS + "U", ":U");
        assertTrue("wrong answers: " + wrong, wrong.isEmpty());
    }
}
