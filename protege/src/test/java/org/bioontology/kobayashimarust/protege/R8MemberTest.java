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
public class R8MemberTest {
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
        try { got = query.get(); } catch (Exception | Error refused) { got = null; System.err.println("R8M: " + tag + " " + name + " refused: " + String.valueOf(refused).replace('\n', ' ')); }
        String verdict = got == null ? "REFUSED" : got == right ? "right" : "WRONG";
        System.err.println("R8M: " + tag + " " + name + " expected " + right + " got " + got + " " + verdict);
        if ("WRONG".equals(verdict)) wrong.add(tag + " " + name);
    }
    private OWLAxiom ca(OWLClassExpression c, OWLIndividual i) { return df.getOWLClassAssertionAxiom(c, i); }
    private OWLAxiom sub(OWLClassExpression c, OWLClassExpression e) { return df.getOWLSubClassOfAxiom(c, e); }
    private OWLClassExpression some(OWLDataProperty r, OWLDataRange x) { return df.getOWLDataSomeValuesFrom(r, x); }
    private OWLClassExpression all(OWLDataProperty r, OWLDataRange x) { return df.getOWLDataAllValuesFrom(r, x); }

    private void family(String dIri, String dName) throws Exception {
        String[][] onts = {
          {"O1 range+assertion", "DataPropertyRange(:p @D@) DataPropertyAssertion(:p :a \"x\"@en)"},
          {"O2 range+hasValue class assertion", "DataPropertyRange(:p @D@) ClassAssertion(DataHasValue(:p \"x\"@en) :a)"},
          {"O3 some p (D and {x@en})", "ClassAssertion(DataSomeValuesFrom(:p DataIntersectionOf(@D@ DataOneOf(\"x\"@en))) :a)"},
          {"O4 Thing sub all p D + assertion", "SubClassOf(owl:Thing DataAllValuesFrom(:p @D@)) DataPropertyAssertion(:p :a \"x\"@en)"},
          {"O5 range + some p {x@en}", "DataPropertyRange(:p @D@) ClassAssertion(DataSomeValuesFrom(:p DataOneOf(\"x\"@en)) :a)"},
          {"O6 range + A sub hasValue, A(a)", "DataPropertyRange(:p @D@) SubClassOf(:A DataHasValue(:p \"x\"@en)) ClassAssertion(:A :a)"},
          {"O7 range+assertion, q(b,x@en)", "DataPropertyRange(:p @D@) DataPropertyAssertion(:p :a \"x\"@en) DataPropertyAssertion(:q :b \"x\"@en)"},
          {"O8 control: no membership", "DataPropertyRange(:p @D@) DataPropertyAssertion(:p :a \"y\"@en)"},
        };
        for (String[] o : onts) {
            OWLReasoner km = load(dIri, dName, o[1]);
            boolean forced = !o[0].startsWith("O8");
            OWLDataRange notD = df.getOWLDataComplementOf(d);
            check(o[0] + " | consistent", true, () -> km.isConsistent());
            check(o[0] + " | q has x@en sub some q D", forced, () -> km.isEntailed(sub(df.getOWLDataHasValue(q, xen), some(q, d))));
            check(o[0] + " | some q {x@en} sub some q D", forced, () -> km.isEntailed(sub(some(q, df.getOWLDataOneOf(xen)), some(q, d))));
            check(o[0] + " | (q has x@en and not some q D) satisfiable", !forced, () -> km.isSatisfiable(df.getOWLObjectIntersectionOf(df.getOWLDataHasValue(q, xen), df.getOWLObjectComplementOf(some(q, d)))));
            check(o[0] + " | some q ({x@en} and notD) satisfiable", !forced, () -> km.isSatisfiable(some(q, df.getOWLDataIntersectionOf(df.getOWLDataOneOf(xen), notD))));
            check(o[0] + " | q has x@en sub all q D", false, () -> km.isEntailed(sub(df.getOWLDataHasValue(q, xen), all(q, d))));
            check(o[0] + " | all q {x@en} sub all q D", forced, () -> km.isEntailed(sub(all(q, df.getOWLDataOneOf(xen)), all(q, d))));
            check(o[0] + " | range q {x@en} entails? range q D (not entailed: q has no such range)", false, () -> km.isEntailed(df.getOWLDataPropertyRangeAxiom(q, d)));
            if (o[0].startsWith("O7")) {
                check(o[0] + " | b in some q D", true, () -> km.isEntailed(ca(some(q, d), b)));
                check(o[0] + " | b in some q notD", false, () -> km.isEntailed(ca(some(q, notD), b)));
                check(o[0] + " | b in max 0 q D", false, () -> km.isEntailed(ca(df.getOWLDataMaxCardinality(0, q, d), b)));
            }
        }
    }

    @Test
    public void attacks() throws Exception {
        family("http://www.w3.org/1999/02/22-rdf-syntax-ns#langString", "rdf:langString");
        family("http://www.w3.org/2001/XMLSchema#date", "xsd:date");
        family(NS + "U", ":U");
        assertTrue("R8 wrong answers: " + wrong, wrong.isEmpty());
    }
}
