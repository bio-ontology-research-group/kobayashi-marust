package org.kmbenchmark;
import java.io.File;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.OWLOntology;
import org.semanticweb.owlapi.model.OWLOntologyManager;
import org.semanticweb.owlapi.reasoner.OWLReasoner;
import org.semanticweb.owlapi.reasoner.OWLReasonerFactory;
/** Consistency-only counterpart of FullIriClassifier: load, create the reasoner, isConsistent(). Prints "C\ttrue|false" then "Z\tcomplete". */
public final class ConsistencyCheck {
    private ConsistencyCheck() {}
    public static void main(String[] args) throws Exception {
        if (args.length != 2) {
            System.err.println("Usage: ConsistencyCheck <factory-class> <ontology>");
            System.exit(2);
        }
        File file = new File(args[1]);
        if (!file.isFile() || file.length() == 0) throw new IllegalArgumentException("missing or empty ontology: " + file);
        OWLOntologyManager manager = OWLManager.createOWLOntologyManager();
        OWLOntology ontology = manager.loadOntologyFromOntologyDocument(file);
        OWLReasonerFactory factory = (OWLReasonerFactory) Class.forName(args[0]).getDeclaredConstructor().newInstance();
        OWLReasoner reasoner = factory.createReasoner(ontology);
        try {
            boolean consistent = reasoner.isConsistent();
            System.out.println("C\t" + consistent);
            System.out.println("Z\tcomplete");
        } finally {
            reasoner.dispose();
        }
    }
}
