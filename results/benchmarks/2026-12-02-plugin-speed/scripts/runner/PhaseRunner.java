package org.kmbenchmark;

import java.io.File;
import java.lang.management.ManagementFactory;
import java.nio.file.Path;
import java.util.*;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.model.parameters.Imports;
import org.semanticweb.owlapi.reasoner.*;

/**
 * Plugin phase timer. Prints one TSV line:
 * jvm_start load cold_classify cold_read warm_classify warm_read edit_add edit_remove (seconds).
 * cold_*: first reasoner in this JVM (benchmark harness view, after load);
 * warm_*: a second, fresh reasoner in the same JVM (Protégé view: JIT warm, ontology loaded);
 * edit_*: one SubClassOf between named classes added, flushed and reclassified, then removed.
 * Writes the FullIriClassifier snapshot of the cold and warm runs to OUT/cold.tsv, OUT/warm.tsv.
 */
public final class PhaseRunner {
    static double s(long ns) { return ns / 1e9; }
    public static void main(String[] a) throws Exception {
        long jvm = System.currentTimeMillis() - ManagementFactory.getRuntimeMXBean().getStartTime();
        OWLReasonerFactory f = (OWLReasonerFactory) Class.forName(a[0]).getDeclaredConstructor().newInstance();
        Path out = new File(a[2]).toPath().toAbsolutePath();
        boolean edits = a.length < 4 || !a[3].equals("--no-edit");
        long t = System.nanoTime();
        OWLOntologyManager m = OWLManager.createOWLOntologyManager();
        OWLOntology o = m.loadOntologyFromOntologyDocument(new File(a[1]));
        long load = System.nanoTime() - t;
        long[] cold = run(f, o, out.resolve("cold.tsv"), false, m);
        long[] warm = run(f, o, out.resolve("warm.tsv"), edits, m);
        System.out.printf(Locale.ROOT, "%s\t%.3f\t%.3f\t%.3f\t%.3f\t%.3f\t%.3f\t%.3f\t%.3f%n",
                new File(a[1]).getName(), jvm / 1e3, s(load), s(cold[0]), s(cold[1]), s(warm[0]), s(warm[1]),
                s(warm[2]), s(warm[3]));
    }
    static long[] run(OWLReasonerFactory f, OWLOntology o, Path out, boolean edits, OWLOntologyManager m) throws Exception {
        long[] r = new long[]{-1, -1, -1, -1};
        long t = System.nanoTime();
        OWLReasoner reasoner = f.createReasoner(o);
        try {
            boolean consistent = reasoner.isConsistent();
            if (consistent) reasoner.precomputeInferences(InferenceType.CLASS_HIERARCHY);
            r[0] = System.nanoTime() - t;
            t = System.nanoTime();
            FullIriClassifier.writeSnapshot(reasoner, o, f, out);
            r[1] = System.nanoTime() - t;
            if (edits && consistent) {
                List<OWLClass> cs = new ArrayList<>(o.getClassesInSignature(Imports.INCLUDED));
                cs.removeIf(c -> c.isOWLThing() || c.isOWLNothing());
                Collections.sort(cs);
                if (cs.size() >= 2) {
                    OWLDataFactory df = m.getOWLDataFactory();
                    OWLAxiom ax = df.getOWLSubClassOfAxiom(cs.get(cs.size() - 1), cs.get(0));
                    if (!o.containsAxiom(ax)) {
                        t = System.nanoTime();
                        m.addAxiom(o, ax);
                        reasoner.flush();
                        reasoner.precomputeInferences(InferenceType.CLASS_HIERARCHY);
                        reasoner.getSuperClasses(cs.get(cs.size() - 1), false);
                        r[2] = System.nanoTime() - t;
                        t = System.nanoTime();
                        m.removeAxiom(o, ax);
                        reasoner.flush();
                        reasoner.precomputeInferences(InferenceType.CLASS_HIERARCHY);
                        reasoner.getSuperClasses(cs.get(cs.size() - 1), false);
                        r[3] = System.nanoTime() - t;
                    }
                }
            }
        } finally {
            reasoner.dispose();
        }
        return r;
    }
}
