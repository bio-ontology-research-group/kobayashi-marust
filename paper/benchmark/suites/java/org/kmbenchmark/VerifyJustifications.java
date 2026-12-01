package org.kmbenchmark;

import java.io.BufferedWriter;
import java.io.File;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.HashSet;
import java.util.List;
import java.util.Set;

import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.IRI;
import org.semanticweb.owlapi.model.OWLAxiom;
import org.semanticweb.owlapi.model.OWLDataFactory;
import org.semanticweb.owlapi.model.OWLOntology;
import org.semanticweb.owlapi.model.OWLOntologyManager;
import org.semanticweb.owlapi.reasoner.OWLReasoner;
import org.semanticweb.owlapi.reasoner.OWLReasonerFactory;

/**
 * Untimed check of justifications: every axiom occurs in the source (annotations ignored),
 * the set entails SUB SubClassOf SUPER, and no axiom can be dropped (subset-minimal).
 *
 *   VerifyJustifications FACTORY SOURCE.ofn SUB SUPER OUT.tsv J1.ofn [J2.ofn ...]
 *
 * One line per justification: file, size, in_source, entailed, minimal, removable
 * (axioms whose removal keeps the entailment), checks, an error, and the sorted axiom renderings.
 */
public final class VerifyJustifications {
    private VerifyJustifications() {}
    static OWLReasonerFactory factory;
    /** source axiom by equality: renders an axiom the way the source does, whatever tool wrote the justification file */
    static final java.util.Map<OWLAxiom, OWLAxiom> SOURCE = new java.util.HashMap<>();
    static OWLAxiom query;
    static int checks;

    public static void main(String[] args) throws Exception {
        factory = (OWLReasonerFactory) Class.forName(args[0]).getDeclaredConstructor().newInstance();
        OWLOntologyManager m = OWLManager.createOWLOntologyManager();
        OWLOntology source = m.loadOntologyFromOntologyDocument(new File(args[1]));
        OWLDataFactory df = m.getOWLDataFactory();
        query = df.getOWLSubClassOfAxiom(df.getOWLClass(IRI.create(args[2])), df.getOWLClass(IRI.create(args[3])));
        Set<OWLAxiom> sourceAxioms = new HashSet<>();
        for (OWLAxiom a : source.getLogicalAxioms()) {
            sourceAxioms.add(a.getAxiomWithoutAnnotations());
            SOURCE.put(a.getAxiomWithoutAnnotations(), a.getAxiomWithoutAnnotations());
        }
        Path out = new File(args[4]).toPath();
        try (BufferedWriter w = Files.newBufferedWriter(out, StandardCharsets.UTF_8)) {
            w.write("file\tsize\tin_source\tentailed\tminimal\tremovable\tchecks\terror\taxioms\n");
            for (int i = 5; i < args.length; i++) {
                checks = 0;
                String name = new File(args[i]).getName();
                try {
                    OWLOntology j = OWLManager.createOWLOntologyManager().loadOntologyFromOntologyDocument(new File(args[i]));
                    List<OWLAxiom> axioms = new ArrayList<>();
                    for (OWLAxiom a : j.getLogicalAxioms()) axioms.add(a.getAxiomWithoutAnnotations());
                    boolean inSource = sourceAxioms.containsAll(axioms);
                    boolean entailed = entails(new HashSet<>(axioms), j);
                    int removable = 0;
                    if (entailed) {
                        for (OWLAxiom a : axioms) {
                            Set<OWLAxiom> rest = new HashSet<>(axioms);
                            rest.remove(a);
                            if (entails(rest, j)) removable++;
                        }
                    }
                    w.write(name + "\t" + axioms.size() + "\t" + inSource + "\t" + entailed + "\t"
                        + (entailed && removable == 0) + "\t" + removable + "\t" + checks + "\t\t" + render(axioms) + "\n");
                } catch (Throwable e) {
                    w.write(name + "\t\t\t\t\t\t" + checks + "\t" + String.valueOf(e).replace('\t', ' ').replace('\n', ' ') + "\n");
                }
                w.flush();
            }
        }
        System.exit(0);
    }

    /** Sorted OWL API renderings (full IRIs, annotations dropped): the same justification found by two tools has the same string. */
    static String render(List<OWLAxiom> axioms) {
        java.util.TreeSet<String> t = new java.util.TreeSet<>();
        for (OWLAxiom a : axioms) t.add(SOURCE.getOrDefault(a, a).toString().replace('\t', ' ').replace('\n', ' '));
        return String.join(" ;; ", t);
    }

    static boolean entails(Set<OWLAxiom> logical, OWLOntology withDeclarations) throws Exception {
        checks++;
        OWLOntologyManager m = OWLManager.createOWLOntologyManager();
        Set<OWLAxiom> all = new HashSet<>(logical);
        for (OWLAxiom a : withDeclarations.getAxioms()) if (!a.isLogicalAxiom()) all.add(a);
        OWLOntology o = m.createOntology(all);
        OWLReasoner r = factory.createReasoner(o);
        try {
            if (!r.isConsistent()) return true;
            return r.isEntailed(query);
        } finally {
            r.dispose();
        }
    }
}
