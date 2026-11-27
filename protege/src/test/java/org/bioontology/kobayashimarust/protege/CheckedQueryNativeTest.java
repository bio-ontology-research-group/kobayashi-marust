package org.bioontology.kobayashimarust.protege;

import org.junit.Assume;
import org.junit.Test;
import static org.junit.Assert.*;

/** Invoke with -Dkm.checked.query.native=true and a built km plus Lean checker. */
public class CheckedQueryNativeTest {
    private static final String DECLARATIONS = "Declaration(Class(<urn:q:A>)) "
            + "Declaration(Class(<urn:q:B>)) Declaration(ObjectProperty(<urn:q:r>)) "
            + "Declaration(NamedIndividual(<urn:q:a>)) Declaration(NamedIndividual(<urn:q:b>)) ";
    private static String ontology(String body) { return "Ontology(" + DECLARATIONS + body + ")"; }
    private static void check(String source, String query, boolean answer) throws Exception {
        assertEquals(answer, CheckedQuery.verify(source, "Ontology(" + query + ")", answer));
    }

    @Test public void sixFamiliesAndBothAnswerPolaritiesUseTheRealChecker() throws Exception {
        Assume.assumeTrue(Boolean.getBoolean("km.checked.query.native"));
        String source = ontology("SubClassOf(<urn:q:A> <urn:q:B>) ClassAssertion(<urn:q:A> <urn:q:a>) "
                + "ObjectPropertyAssertion(<urn:q:r> <urn:q:a> <urn:q:b>)");
        check(source, "SubClassOf(<urn:q:A> <urn:q:B>)", true);
        check(source, "SubClassOf(<urn:q:B> <urn:q:A>)", false);
        check(source, "ClassAssertion(<urn:q:B> <urn:q:a>)", true);
        check(source, "ClassAssertion(<urn:q:B> _:fresh)", false);
        check(source, "SameIndividual(<urn:q:a> <urn:q:a>)", true);
        check(source, "SameIndividual(<urn:q:a> <urn:q:b>)", false);
        check(ontology("DifferentIndividuals(<urn:q:a> <urn:q:b>)"),
                "DifferentIndividuals(<urn:q:a> <urn:q:b>)", true);
        check(source, "DifferentIndividuals(<urn:q:a> <urn:q:b>)", false);
        check(source, "ObjectPropertyAssertion(<urn:q:r> <urn:q:a> <urn:q:b>)", true);
        check(source, "ObjectPropertyAssertion(<urn:q:r> <urn:q:b> <urn:q:a>)", false);
        check(ontology("NegativeObjectPropertyAssertion(<urn:q:r> <urn:q:a> <urn:q:b>)"),
                "NegativeObjectPropertyAssertion(<urn:q:r> <urn:q:a> <urn:q:b>)", true);
        check(source, "NegativeObjectPropertyAssertion(<urn:q:r> <urn:q:a> <urn:q:b>)", false);
        try {
            check(source, "SubClassOf(<urn:q:B> <urn:q:A>)", true);
            fail("A wrong candidate must not be published");
        } catch (java.io.IOException expected) { }
    }
}
