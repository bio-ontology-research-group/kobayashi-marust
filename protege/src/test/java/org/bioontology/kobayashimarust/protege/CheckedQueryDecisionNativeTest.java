package org.bioontology.kobayashimarust.protege;

import org.junit.Assume;
import org.junit.Before;
import org.junit.Test;
import static org.junit.Assert.*;

/** Opt-in original-source decisions. These do not enable reasoner collections. */
public class CheckedQueryDecisionNativeTest {
    private static String doc(String body) { return "Prefix(:=<urn:decision:>)\nOntology(\n"+body+"\n)\n"; }
    @Before public void enabled() { Assume.assumeTrue(Boolean.getBoolean("km.checked.query.native")); }
    @Test public void sixFamiliesReturnTheirActualTrueAndFalseAnswers() throws Exception {
        String[] queries={"SubClassOf(:A :B)","ClassAssertion(:A :a)","SameIndividual(:a :b)",
            "DifferentIndividuals(:a :b)","ObjectPropertyAssertion(:r :a :b)",
            "NegativeObjectPropertyAssertion(:r :a :b)"};
        for(String query:queries) {
            assertTrue(CheckedQuery.decide(doc(query),doc(query)));
            assertFalse(CheckedQuery.decide(doc(""),doc(query)));
        }
    }
    @Test public void queryNamesDoNotEnlargeOriginalRuleDomain() throws Exception {
        String rule="DLSafeRule(Body(ClassAtom(owl:Thing Variable(<urn:x>))) Head(ClassAtom(:B Variable(<urn:x>))))";
        assertFalse(CheckedQuery.decide(doc(rule),doc("ClassAssertion(:B :fresh)")));
        assertFalse(CheckedQuery.decide(doc("Declaration(NamedIndividual(:a)) "+rule),doc("ClassAssertion(:B :fresh)")));
        assertTrue(CheckedQuery.decide(doc("Declaration(NamedIndividual(:a)) "+rule),doc("ClassAssertion(:B :a)")));
    }
    @Test public void actualBuiltinsUnicodeAndAnonymousNamesRemainDistinct() throws Exception {
        assertTrue(CheckedQuery.decide(doc(""),doc("ClassAssertion(owl:Thing :a)")));
        assertFalse(CheckedQuery.decide(doc(""),doc("ClassAssertion(owl:Nothing :a)")));
        assertTrue(CheckedQuery.decide(doc("ClassAssertion(<owl:Nothing> :a)"),doc("ClassAssertion(<owl:Nothing> :a)")));
        assertTrue(CheckedQuery.decide(doc("ClassAssertion(<urn:α> _:x)"),doc("ClassAssertion(<urn:α> _:x)")));
        assertFalse(CheckedQuery.decide(doc("ClassAssertion(<urn:α> _:x)"),doc("ClassAssertion(<urn:α> <_:x>)")));
    }
    @Test public void RefusalsAndMalformedInputsAreNotFalseAnswers() {
        for(String query:new String[]{"SubObjectPropertyOf(:r :s)","SubClassOf(owl:Thing :A)",
            "ClassAssertion(owl:Thing :a) ClassAssertion(owl:Thing :b)"}) {
            assertThrows(java.io.IOException.class,()->CheckedQuery.decide(doc(""),doc(query)));
        }
        assertThrows(java.io.IOException.class,()->CheckedQuery.decide("Ontology(",doc("ClassAssertion(owl:Thing :a)")));
    }
}
