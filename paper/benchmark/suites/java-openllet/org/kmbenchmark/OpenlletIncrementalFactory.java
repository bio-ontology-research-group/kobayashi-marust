package org.kmbenchmark;

import openllet.modularity.IncrementalClassifier;
import org.semanticweb.owlapi.model.OWLOntology;
import org.semanticweb.owlapi.reasoner.OWLReasoner;
import org.semanticweb.owlapi.reasoner.OWLReasonerConfiguration;
import org.semanticweb.owlapi.reasoner.OWLReasonerFactory;

/** OWLReasonerFactory for Openllet's module-based incremental classifier (openllet-modularity 2.6.5),
 *  which has none of its own: new IncrementalClassifier(ontology). It listens to ontology changes and
 *  re-classifies only the modules they touch. */
public final class OpenlletIncrementalFactory implements OWLReasonerFactory {
    @Override public String getReasonerName() { return "Openllet IncrementalClassifier"; }
    @Override public OWLReasoner createNonBufferingReasoner(OWLOntology o) { return new IncrementalClassifier(o); }
    @Override public OWLReasoner createReasoner(OWLOntology o) { return new IncrementalClassifier(o); }
    @Override public OWLReasoner createNonBufferingReasoner(OWLOntology o, OWLReasonerConfiguration c) { return new IncrementalClassifier(o, c); }
    @Override public OWLReasoner createReasoner(OWLOntology o, OWLReasonerConfiguration c) { return new IncrementalClassifier(o, c); }
}
