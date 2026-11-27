package org.bioontology.kobayashimarust.protege;

import org.junit.*;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.SimpleConfiguration;
import static org.junit.Assert.*;

/** Unsupported finite-cover Java policy must fail before shortcuts or native work. */
public class FiniteCoverJavaBoundaryTest {
    private OWLOntology ontology;
    private String oldBin;
    private boolean active;
    @Before public void setUp() throws Exception {
        Assume.assumeTrue(Boolean.getBoolean("km.finite.cover.boundary"));
        assertEquals("1",System.getenv("KM_FINITE_COVER_CHECK"));
        ontology=OWLManager.createOWLOntologyManager().createOntology();
        oldBin=System.getProperty("km.bin");active=true;
        System.setProperty("km.bin","/no/native/process/may/start");
    }
    @After public void restore() {
        if(!active)return;
        if(oldBin==null)System.clearProperty("km.bin");else System.setProperty("km.bin",oldBin);
    }
    @Test public void allReasonerFactoriesRefuseBeforeConstruction() {
        KMReasonerFactory factory=new KMReasonerFactory();
        assertThrows(UnsupportedOperationException.class,()->factory.createReasoner(ontology));
        assertThrows(UnsupportedOperationException.class,()->factory.createReasoner(ontology,new SimpleConfiguration()));
        assertThrows(UnsupportedOperationException.class,()->factory.createNonBufferingReasoner(ontology));
        assertThrows(UnsupportedOperationException.class,()->factory.createNonBufferingReasoner(ontology,new SimpleConfiguration()));
    }
    @Test public void directClassifierEntryPointsRefuseBeforeNativeWork() {
        assertThrows(UnsupportedOperationException.class,()->Classifier.classify(ontology));
        assertThrows(UnsupportedOperationException.class,()->new Classifier.Session(ontology));
        assertThrows(UnsupportedOperationException.class,()->new Classifier.Session("Ontology()"));
        assertThrows(UnsupportedOperationException.class,()->Classifier.realize("Ontology()",null));
        assertThrows(UnsupportedOperationException.class,()->Classifier.properties("Ontology()",null));
        assertThrows(UnsupportedOperationException.class,()->Classifier.dataProperties("Ontology()",null));
        assertThrows(UnsupportedOperationException.class,()->Classifier.values("Ontology()",null));
        assertThrows(UnsupportedOperationException.class,()->Classifier.topClasses("Ontology()",null));
    }
    @Test public void directExplanationFactoryRefuses() {
        assertThrows(UnsupportedOperationException.class,()->new KMExplanationGeneratorFactory().createExplanationGenerator(ontology));
    }
}
