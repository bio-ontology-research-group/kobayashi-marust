package org.bioontology.kobayashimarust.protege;

import org.junit.*;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.vocab.OWL2Datatype;
import java.util.*;
import static org.junit.Assert.*;

/** Semantic reductions use the real source-bound checker for both Boolean bits. */
public class StrictQueryReductionNativeTest {
    private final OWLDataFactory df=OWLManager.getOWLDataFactory();
    private final OWLClass a=df.getOWLClass(IRI.create("urn:reduced:A"));
    private final OWLClass b=df.getOWLClass(IRI.create("urn:reduced:B"));
    private final OWLNamedIndividual x=df.getOWLNamedIndividual(IRI.create("urn:reduced:x"));
    private final OWLDataProperty p=df.getOWLDataProperty(IRI.create("urn:reduced:p"));
    private KMReasoner reasoner;
    @Before public void strict() {Assume.assumeTrue(Boolean.getBoolean("km.checked.query.native"));assertTrue(Classifier.strictMode());}
    @After public void close(){if(reasoner!=null)reasoner.dispose();}
    private OWLOntology open(OWLAxiom... axioms) throws Exception {
        if(reasoner!=null)reasoner.dispose();
        OWLOntology o=OWLManager.createOWLOntologyManager().createOntology(new HashSet<>(Arrays.asList(axioms)));
        reasoner=(KMReasoner)new KMReasonerFactory().createReasoner(o);return o;
    }
    @Test public void positiveNegativeDataAssertionsRespectAliasesAndOpenWorld() throws Exception {
        OWLLiteral one=df.getOWLLiteral("1",OWL2Datatype.XSD_INTEGER);
        OWLLiteral alias=df.getOWLLiteral("01",OWL2Datatype.XSD_INTEGER);
        OWLAxiom pos=df.getOWLDataPropertyAssertionAxiom(p,x,one);
        OWLAxiom neg=df.getOWLNegativeDataPropertyAssertionAxiom(p,x,one);
        open(df.getOWLDataPropertyAssertionAxiom(p,x,alias));
        assertTrue(reasoner.isEntailed(pos));assertFalse(reasoner.isEntailed(neg));
        open(neg);
        assertTrue(reasoner.isEntailed(neg));assertFalse(reasoner.isEntailed(pos));
        open();
        assertFalse(reasoner.isEntailed(pos));assertFalse(reasoner.isEntailed(neg));
    }
    @Test public void anonymousDataSubjectsAndBufferedChangesKeepIdentity() throws Exception {
        OWLAnonymousIndividual anon=df.getOWLAnonymousIndividual("reducedAnon");
        OWLAxiom pos=df.getOWLDataPropertyAssertionAxiom(p,anon,df.getOWLLiteral("text"));
        OWLAxiom neg=df.getOWLNegativeDataPropertyAssertionAxiom(p,anon,df.getOWLLiteral("text"));
        OWLOntology o=open(pos);
        assertTrue(reasoner.isEntailed(pos));assertFalse(reasoner.isEntailed(neg));
        o.getOWLOntologyManager().removeAxiom(o,pos);
        assertTrue(reasoner.isEntailed(pos));
        reasoner.flush();assertFalse(reasoner.isEntailed(pos));assertFalse(reasoner.isEntailed(neg));
    }
    @Test public void arbitrarySubclassIncludesBuiltinsAndDuplicateDisjuncts() throws Exception {
        open(df.getOWLDeclarationAxiom(a),df.getOWLDeclarationAxiom(b));
        assertTrue(reasoner.isEntailed(df.getOWLSubClassOfAxiom(a,df.getOWLThing())));
        assertTrue(reasoner.isEntailed(df.getOWLSubClassOfAxiom(df.getOWLNothing(),a)));
        assertFalse(reasoner.isEntailed(df.getOWLSubClassOfAxiom(df.getOWLThing(),a)));
        assertFalse(reasoner.isEntailed(df.getOWLSubClassOfAxiom(a,df.getOWLNothing())));
        assertTrue(reasoner.isEntailed(df.getOWLSubClassOfAxiom(df.getOWLObjectIntersectionOf(a,b),a)));
        assertFalse(reasoner.isEntailed(df.getOWLSubClassOfAxiom(a,df.getOWLObjectIntersectionOf(a,b))));
        // The canonical union has two identical operands; text must retain both.
        assertFalse(reasoner.isEntailed(df.getOWLSubClassOfAxiom(a,df.getOWLObjectComplementOf(a))));
        open(df.getOWLSubClassOfAxiom(a,df.getOWLNothing()));
        assertTrue(reasoner.isEntailed(df.getOWLSubClassOfAxiom(a,df.getOWLObjectComplementOf(a))));
    }
    @Test public void queryNominalsAndSourceRulesDoNotCaptureFreshWitness() throws Exception {
        OWLNamedIndividual queryOnly=df.getOWLNamedIndividual(IRI.create("urn:reduced:queryOnly"));
        SWRLVariable v=df.getSWRLVariable(IRI.create("urn:reduced:v"));
        open(df.getSWRLRule(Collections.singleton(df.getSWRLClassAtom(df.getOWLThing(),v)),
                Collections.singleton(df.getSWRLClassAtom(a,v))));
        // A named counterexample used to enlarge the rule domain and yield a
        // wrong candidate. Direct original-source decisions return the correct false bit.
        assertFalse(reasoner.isEntailed(df.getOWLSubClassOfAxiom(df.getOWLThing(),a)));
        assertFalse(reasoner.isEntailed(df.getOWLClassAssertionAxiom(a,queryOnly)));
        assertTrue(reasoner.isEntailed(df.getOWLSubClassOfAxiom(a,df.getOWLThing())));
        assertTrue(reasoner.getCommittedOntologySnapshot().getIndividualsInSignature().isEmpty());
        open();
        assertTrue(reasoner.isEntailed(df.getOWLSubClassOfAxiom(df.getOWLObjectOneOf(queryOnly),df.getOWLThing())));
        assertFalse(reasoner.isEntailed(df.getOWLSubClassOfAxiom(df.getOWLThing(),df.getOWLObjectOneOf(queryOnly))));
        assertTrue(reasoner.getCommittedOntologySnapshot().getIndividualsInSignature().isEmpty());
    }
    @Test public void unsupportedDataBuiltinsRefuseInsteadOfReturningABit() throws Exception {
        open();
        assertThrows(RuntimeException.class,()->reasoner.isEntailed(df.getOWLDataPropertyAssertionAxiom(
                df.getOWLTopDataProperty(),x,df.getOWLLiteral("value"))));
        assertThrows(RuntimeException.class,()->reasoner.isEntailed(df.getOWLNegativeDataPropertyAssertionAxiom(
                df.getOWLBottomDataProperty(),x,df.getOWLLiteral("value"))));
        OWLDataProperty literal=df.getOWLDataProperty(IRI.create("owl:topDataProperty"));
        OWLAxiom ordinary=df.getOWLDataPropertyAssertionAxiom(literal,x,df.getOWLLiteral("value"));
        open(ordinary);
        assertTrue(reasoner.isEntailed(ordinary));
    }
}
