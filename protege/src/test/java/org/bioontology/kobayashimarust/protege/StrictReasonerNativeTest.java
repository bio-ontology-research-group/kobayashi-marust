package org.bioontology.kobayashimarust.protege;

import org.junit.*;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import java.util.*;
import static org.junit.Assert.*;

/** Real source-bound classification and final query checker integration. */
public class StrictReasonerNativeTest {
    private final OWLDataFactory df=OWLManager.getOWLDataFactory();
    private final OWLClass a=df.getOWLClass(IRI.create("urn:strict-native:A"));
    private final OWLClass b=df.getOWLClass(IRI.create("urn:strict-native:B"));
    private final OWLNamedIndividual x=df.getOWLNamedIndividual(IRI.create("urn:strict-native:x"));
    private final OWLNamedIndividual y=df.getOWLNamedIndividual(IRI.create("urn:strict-native:y"));
    private final OWLObjectProperty role=df.getOWLObjectProperty(IRI.create("urn:strict-native:r"));
    private KMReasoner reasoner;
    @Before public void strict() {Assume.assumeTrue(Boolean.getBoolean("km.checked.query.native")); assertTrue(Classifier.strictMode());}
    @After public void dispose(){if(reasoner!=null)reasoner.dispose();}
    private OWLOntology open(OWLAxiom... axioms) throws Exception {
        OWLOntology o=OWLManager.createOWLOntologyManager().createOntology(new HashSet<>(Arrays.asList(axioms)));
        reasoner=(KMReasoner)new KMReasonerFactory().createReasoner(o);return o;
    }
    @Test public void classificationSubsumptionAndBufferedRevision() throws Exception {
        OWLAxiom sub=df.getOWLSubClassOfAxiom(a,b);
        OWLOntology o=open(df.getOWLDeclarationAxiom(a),df.getOWLDeclarationAxiom(b));
        assertTrue(reasoner.isConsistent());assertTrue(reasoner.isSatisfiable(a));
        assertFalse(reasoner.isEntailed(sub));
        o.getOWLOntologyManager().addAxiom(o,sub);
        assertFalse(reasoner.isEntailed(sub)); // old committed bytes
        reasoner.flush();assertTrue(reasoner.isEntailed(sub));
        assertFalse(reasoner.isEntailed(df.getOWLSubClassOfAxiom(b,a)));
        Classifier.Result oneShot=Classifier.classify(o);
        assertTrue(oneShot.consistent);assertEquals(0,oneShot.dropped);
        assertTrue(oneShot.subsumptions.stream().anyMatch(p->p[0].contains("urn:strict-native:A")&&p[1].contains("urn:strict-native:B")));
    }
    @Test public void assertionBuiltinsAndCompoundExpression() throws Exception {
        open(df.getOWLClassAssertionAxiom(a,x),df.getOWLDeclarationAxiom(b));
        assertTrue(reasoner.isEntailed(df.getOWLClassAssertionAxiom(a,x)));
        assertFalse(reasoner.isEntailed(df.getOWLClassAssertionAxiom(b,x)));
        assertTrue(reasoner.isEntailed(df.getOWLClassAssertionAxiom(df.getOWLThing(),x)));
        assertFalse(reasoner.isEntailed(df.getOWLClassAssertionAxiom(df.getOWLNothing(),x)));
        assertTrue(reasoner.isEntailed(df.getOWLClassAssertionAxiom(df.getOWLObjectUnionOf(a,b),x)));
    }
    @Test public void literalBuiltinLookingIriRemainsAnOrdinaryClass() throws Exception {
        OWLClass literal=df.getOWLClass(IRI.create("owl:Nothing"));
        open(df.getOWLClassAssertionAxiom(literal,x));
        assertTrue(reasoner.isConsistent());
        assertTrue(reasoner.isEntailed(df.getOWLClassAssertionAxiom(literal,x)));
        assertFalse(reasoner.isEntailed(df.getOWLClassAssertionAxiom(df.getOWLNothing(),x)));
    }
    @Test public void identityAndDifferenceCheckBothBits() throws Exception {
        open(df.getOWLDifferentIndividualsAxiom(x,y));
        assertFalse(reasoner.isEntailed(df.getOWLSameIndividualAxiom(x,y)));
        assertTrue(reasoner.isEntailed(df.getOWLDifferentIndividualsAxiom(x,y)));
        reasoner.dispose();reasoner=null;
        open(df.getOWLSameIndividualAxiom(x,y));
        assertTrue(reasoner.isEntailed(df.getOWLSameIndividualAxiom(x,y)));
        assertFalse(reasoner.isEntailed(df.getOWLDifferentIndividualsAxiom(x,y)));
    }
    @Test public void positiveAndNegativeRoleAssertionsCheckBothBits() throws Exception {
        open(df.getOWLObjectPropertyAssertionAxiom(role,x,y));
        assertTrue(reasoner.isEntailed(df.getOWLObjectPropertyAssertionAxiom(role,x,y)));
        assertFalse(reasoner.isEntailed(df.getOWLNegativeObjectPropertyAssertionAxiom(role,x,y)));
        reasoner.dispose();reasoner=null;
        open(df.getOWLNegativeObjectPropertyAssertionAxiom(role,x,y));
        assertFalse(reasoner.isEntailed(df.getOWLObjectPropertyAssertionAxiom(role,x,y)));
        assertTrue(reasoner.isEntailed(df.getOWLNegativeObjectPropertyAssertionAxiom(role,x,y)));
    }
    @Test public void completeNamedHierarchyIncludesCheckedTopAndBottomBits() throws Exception {
        OWLClass c=df.getOWLClass(IRI.create("urn:strict-native:C"));
        OWLClass d=df.getOWLClass(IRI.create("urn:strict-native:D"));
        OWLClass e=df.getOWLClass(IRI.create("urn:strict-native:E"));
        open(df.getOWLSubClassOfAxiom(df.getOWLThing(),a),df.getOWLSubClassOfAxiom(b,a),
            df.getOWLSubClassOfAxiom(c,b),df.getOWLEquivalentClassesAxiom(b,e),
            df.getOWLSubClassOfAxiom(d,df.getOWLNothing()));
        assertEquals(new HashSet<>(Arrays.asList(a,df.getOWLThing())),reasoner.getTopClassNode().getEntities());
        assertTrue(reasoner.getEquivalentClasses(b).contains(e));
        assertTrue(reasoner.getBottomClassNode().contains(d));
        assertEquals(new HashSet<>(Arrays.asList(b,e)),reasoner.getSuperClasses(c,true).getFlattened());
        assertEquals(new HashSet<>(Arrays.asList(a,b,e,df.getOWLThing())),reasoner.getSuperClasses(c,false).getFlattened());
        assertEquals(new HashSet<>(Arrays.asList(b,e)),reasoner.getSubClasses(a,true).getFlattened());
        assertTrue(reasoner.getSubClasses(a,false).containsEntity(c));
        assertTrue(reasoner.getSubClasses(a,false).containsEntity(d));
        reasoner.precomputeInferences(org.semanticweb.owlapi.reasoner.InferenceType.CLASS_HIERARCHY);
        assertTrue(reasoner.isPrecomputed(org.semanticweb.owlapi.reasoner.InferenceType.CLASS_HIERARCHY));
    }
    @Test public void topBitsFollowCommittedRevisionAndImportedAxioms() throws Exception {
        OWLOntology o=open(df.getOWLDeclarationAxiom(a),df.getOWLDeclarationAxiom(b));
        OWLOntologyManager manager=o.getOWLOntologyManager();
        OWLOntology imported=manager.createOntology(IRI.create("urn:strict-native:import"));
        manager.addAxiom(imported,df.getOWLSubClassOfAxiom(df.getOWLThing(),b));
        manager.applyChange(new AddImport(o,df.getOWLImportsDeclaration(IRI.create("urn:strict-native:import"))));
        assertTrue(reasoner.getTopClassNode().contains(b));
        assertFalse(reasoner.getTopClassNode().contains(a));
        OWLAxiom top=df.getOWLSubClassOfAxiom(df.getOWLThing(),a);
        manager.addAxiom(o,top);
        assertFalse(reasoner.getTopClassNode().contains(a));
        reasoner.flush();assertTrue(reasoner.getTopClassNode().contains(a));
        manager.removeAxiom(o,top);
        assertTrue(reasoner.getTopClassNode().contains(a));
        reasoner.flush();assertFalse(reasoner.getTopClassNode().contains(a));
    }
    @Test public void ruleOnlyClassWithEmptyNamedDomainIsNotTop() throws Exception {
        SWRLVariable v=df.getSWRLVariable(IRI.create("urn:strict-native:v"));
        SWRLRule rule=df.getSWRLRule(Collections.singleton(df.getSWRLClassAtom(df.getOWLThing(),v)),
            Collections.singleton(df.getSWRLClassAtom(a,v)));
        open(rule);
        assertFalse(reasoner.getTopClassNode().contains(a));
        assertTrue(reasoner.getSuperClasses(a,true).isTopSingleton());
        assertTrue(reasoner.getCommittedOntologySnapshot().getIndividualsInSignature().isEmpty());
    }

    @Test public void originalNamedRuleDomainDeterminesQueriesWithoutAddingWitnesses() throws Exception {
        SWRLVariable v=df.getSWRLVariable(IRI.create("urn:strict-native:v"));
        SWRLRule rule=df.getSWRLRule(Collections.singleton(df.getSWRLClassAtom(b,v)),
            Collections.singleton(df.getSWRLClassAtom(a,v)));
        // Ordinary class atoms are admitted by the production rule frontend.
        // B is universal, so only the original named domain controls A.
        OWLOntology o=open(df.getOWLSubClassOfAxiom(df.getOWLThing(),b),df.getOWLDeclarationAxiom(x),rule);
        assertTrue(reasoner.isEntailed(df.getOWLClassAssertionAxiom(a,x)));
        assertFalse(reasoner.isEntailed(df.getOWLClassAssertionAxiom(a,y)));
        assertFalse(reasoner.isEntailed(df.getOWLSubClassOfAxiom(df.getOWLThing(),a)));
        assertFalse(reasoner.getTopClassNode().contains(a));
        assertEquals(Collections.singleton(x),reasoner.getCommittedOntologySnapshot().getIndividualsInSignature());
        o.getOWLOntologyManager().addAxiom(o,df.getOWLDeclarationAxiom(y));
        assertFalse(reasoner.isEntailed(df.getOWLClassAssertionAxiom(a,y))); // buffered source
        reasoner.flush();
        assertTrue(reasoner.isEntailed(df.getOWLClassAssertionAxiom(a,y)));
        assertFalse(reasoner.isEntailed(df.getOWLSubClassOfAxiom(df.getOWLThing(),a)));
        assertFalse(reasoner.getTopClassNode().contains(a));
    }

}
