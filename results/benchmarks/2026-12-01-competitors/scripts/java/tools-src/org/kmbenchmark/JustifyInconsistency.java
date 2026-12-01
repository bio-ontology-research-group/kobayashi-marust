package org.kmbenchmark;
import java.io.File;
import java.util.ArrayList;
import java.util.Comparator;
import java.util.HashSet;
import java.util.List;
import java.util.Set;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.formats.FunctionalSyntaxDocumentFormat;
import org.semanticweb.owlapi.model.IRI;
import org.semanticweb.owlapi.model.OWLAxiom;
import org.semanticweb.owlapi.model.OWLOntology;
import org.semanticweb.owlapi.model.OWLOntologyManager;
import org.semanticweb.owlapi.reasoner.OWLReasoner;
import org.semanticweb.owlapi.reasoner.OWLReasonerFactory;
/** Untimed: one minimal inconsistent subset (QuickXplain) of the logical axioms, as judged by the given reasoner.
 *  Usage: JustifyInconsistency <factory> <ontology> <out.ofn>. Declarations of the source are kept in the output. */
public final class JustifyInconsistency {
    static OWLReasonerFactory factory;
    static int checks = 0;
    public static void main(String[] args) throws Exception {
        factory = (OWLReasonerFactory) Class.forName(args[0]).getDeclaredConstructor().newInstance();
        OWLOntologyManager m = OWLManager.createOWLOntologyManager();
        OWLOntology o = m.loadOntologyFromOntologyDocument(new File(args[1]));
        List<OWLAxiom> all = new ArrayList<>(o.getLogicalAxioms());
        all.sort(Comparator.comparing(Object::toString));
        if (consistent(new ArrayList<>())) {}
        if (consistent(all)) { System.out.println("CONSISTENT according to " + args[0]); return; }
        List<OWLAxiom> just = qx(new ArrayList<>(), new ArrayList<>(), all);
        System.out.println("M\tchecks\t" + checks);
        System.out.println("M\tjustification_axioms\t" + just.size());
        Set<OWLAxiom> out = new HashSet<>(just);
        for (OWLAxiom a : o.getAxioms()) if (!a.isLogicalAxiom()) out.add(a);
        OWLOntology j = m.createOntology(out, IRI.create("urn:km:inconsistency-justification"));
        m.saveOntology(j, new FunctionalSyntaxDocumentFormat(), IRI.create(new File(args[2]).toURI()));
        for (OWLAxiom a : just) System.out.println("A\t" + a);
    }
    static boolean consistent(List<OWLAxiom> axioms) throws Exception {
        checks++;
        OWLOntologyManager m = OWLManager.createOWLOntologyManager();
        OWLOntology o = m.createOntology(new HashSet<>(axioms));
        OWLReasoner r = factory.createReasoner(o);
        try { return r.isConsistent(); } finally { r.dispose(); }
    }
    // QuickXplain (Junker 2004): minimal subset of c that is inconsistent together with b
    static List<OWLAxiom> qx(List<OWLAxiom> b, List<OWLAxiom> d, List<OWLAxiom> c) throws Exception {
        if (!d.isEmpty() && !consistent(b)) return new ArrayList<>();
        if (c.size() == 1) return new ArrayList<>(c);
        List<OWLAxiom> c1 = new ArrayList<>(c.subList(0, c.size() / 2)), c2 = new ArrayList<>(c.subList(c.size() / 2, c.size()));
        List<OWLAxiom> b1 = new ArrayList<>(b); b1.addAll(c1);
        List<OWLAxiom> d2 = qx(b1, c1, c2);
        List<OWLAxiom> b2 = new ArrayList<>(b); b2.addAll(d2);
        List<OWLAxiom> d1 = qx(b2, d2, c1);
        d1.addAll(d2);
        return d1;
    }
}
