package org.kmbenchmark;

import java.io.BufferedWriter;
import java.io.File;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.security.MessageDigest;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashSet;
import java.util.List;
import java.util.Set;

import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.formats.FunctionalSyntaxDocumentFormat;
import org.semanticweb.owlapi.model.IRI;
import org.semanticweb.owlapi.model.OWLAxiom;
import org.semanticweb.owlapi.model.OWLClass;
import org.semanticweb.owlapi.model.OWLDataFactory;
import org.semanticweb.owlapi.model.OWLEntity;
import org.semanticweb.owlapi.model.OWLOntology;
import org.semanticweb.owlapi.model.OWLOntologyManager;
import org.semanticweb.owlapi.model.parameters.Imports;
import org.semanticweb.owlapi.reasoner.InferenceType;
import org.semanticweb.owlapi.reasoner.OWLReasoner;
import org.semanticweb.owlapi.reasoner.OWLReasonerFactory;
import uk.ac.manchester.cs.owlapi.modularity.ModuleType;
import uk.ac.manchester.cs.owlapi.modularity.SyntacticLocalityModuleExtractor;

/**
 * Pick up to K explanation queries of a source ontology, fixed before any measured run.
 *
 *   PickQueries FACTORY SOURCE K MAX_MODULE OUTDIR
 *
 * The reference reasoner (HermiT) classifies SOURCE. Candidates are entailed, non-asserted
 * named subsumptions A SubClassOf B (B not owl:Thing, A satisfiable) and unsatisfiable named
 * classes (A SubClassOf owl:Nothing). Candidates are ranked by SHA-256 of "A B"; the first
 * 400 get their STAR module for {A, B}; those with 2..MAX_MODULE logical axioms are kept and
 * the K with the largest modules (ties by rank) are written, at most one unsatisfiability
 * query among them. Output: OUTDIR/queries.tsv and OUTDIR/NNN.ofn (the module, which every
 * explanation run gets as its input).
 */
public final class PickQueries {
    private PickQueries() {}

    public static void main(String[] args) throws Exception {
        OWLReasonerFactory factory = (OWLReasonerFactory) Class.forName(args[0]).getDeclaredConstructor().newInstance();
        OWLOntologyManager m = OWLManager.createOWLOntologyManager();
        OWLOntology o = m.loadOntologyFromOntologyDocument(new File(args[1]));
        int k = Integer.parseInt(args[2]);
        int maxModule = Integer.parseInt(args[3]);
        Path out = new File(args[4]).toPath();
        Files.createDirectories(out);
        OWLDataFactory df = m.getOWLDataFactory();
        OWLReasoner r = factory.createReasoner(o);
        List<String[]> cand = new ArrayList<>();
        Set<OWLAxiom> asserted = new HashSet<>();
        for (OWLAxiom a : o.getLogicalAxioms()) asserted.add(a.getAxiomWithoutAnnotations());
        String nothing = df.getOWLNothing().getIRI().toString();
        if (!r.isConsistent()) {
            write(out, new ArrayList<>(), "inconsistent");
            System.exit(0);
        }
        r.precomputeInferences(InferenceType.CLASS_HIERARCHY);
        Set<OWLClass> unsat = r.getUnsatisfiableClasses().getEntitiesMinusBottom();
        for (OWLClass a : o.getClassesInSignature(Imports.INCLUDED)) {
            if (a.isBuiltIn()) continue;
            if (unsat.contains(a)) {
                if (!asserted.contains(df.getOWLSubClassOfAxiom(a, df.getOWLNothing())))
                    cand.add(new String[] {rank(a.getIRI() + " " + nothing), a.getIRI().toString(), nothing});
                continue;
            }
            Set<OWLClass> sups = new HashSet<>(r.getSuperClasses(a, false).getFlattened());
            sups.addAll(r.getEquivalentClasses(a).getEntitiesMinus(a));
            for (OWLClass b : sups) {
                if (b.isBuiltIn()) continue;
                if (asserted.contains(df.getOWLSubClassOfAxiom(a, b))) continue;
                cand.add(new String[] {rank(a.getIRI() + " " + b.getIRI()), a.getIRI().toString(), b.getIRI().toString()});
            }
        }
        r.dispose();
        cand.sort((x, y) -> x[0].compareTo(y[0]));
        SyntacticLocalityModuleExtractor ex = new SyntacticLocalityModuleExtractor(m, o, ModuleType.STAR);
        List<Object[]> kept = new ArrayList<>();
        for (int i = 0; i < Math.min(400, cand.size()); i++) {
            String[] c = cand.get(i);
            Set<OWLEntity> sig = new HashSet<>();
            sig.add(df.getOWLClass(IRI.create(c[1])));
            if (!c[2].equals(nothing)) sig.add(df.getOWLClass(IRI.create(c[2])));
            Set<OWLAxiom> mod = ex.extract(sig);
            int logical = 0;
            for (OWLAxiom a : mod) if (a.isLogicalAxiom()) logical++;
            if (logical >= 2 && logical <= maxModule) kept.add(new Object[] {c, logical, mod});
        }
        kept.sort((x, y) -> {
            int d = Integer.compare((Integer) y[1], (Integer) x[1]);
            return d != 0 ? d : ((String[]) x[0])[0].compareTo(((String[]) y[0])[0]);
        });
        List<String> rows = new ArrayList<>();
        boolean haveUnsat = false;
        int n = 0;
        for (Object[] kv : kept) {
            if (n >= k) break;
            String[] c = (String[]) kv[0];
            boolean isUnsat = c[2].equals(nothing);
            if (isUnsat && haveUnsat) continue;
            haveUnsat |= isUnsat;
            @SuppressWarnings("unchecked")
            Set<OWLAxiom> mod = new HashSet<>((Set<OWLAxiom>) kv[2]);
            for (OWLAxiom a : new ArrayList<>(mod))
                for (OWLEntity en : a.getSignature())
                    if (!en.isBuiltIn()) mod.add(df.getOWLDeclarationAxiom(en));
            OWLOntologyManager m2 = OWLManager.createOWLOntologyManager();
            OWLOntology mo = m2.createOntology(mod, IRI.create("urn:km:query-module:" + n));
            Path file = out.resolve(String.format("%03d.ofn", n));
            m2.saveOntology(mo, new FunctionalSyntaxDocumentFormat(), IRI.create(file.toUri()));
            rows.add(String.format("%03d", n) + "\t" + c[1] + "\t" + c[2] + "\t" + kv[1] + "\t" + sha(Files.readAllBytes(file)));
            n++;
        }
        write(out, rows, "candidates=" + cand.size() + " modules_checked=" + Math.min(400, cand.size()) + " kept=" + kept.size());
        System.exit(0);
    }

    static void write(Path out, List<String> rows, String note) throws Exception {
        try (BufferedWriter w = Files.newBufferedWriter(out.resolve("queries.tsv"), StandardCharsets.UTF_8)) {
            w.write("query\tsub_iri\tsuper_iri\tmodule_logical_axioms\tmodule_sha256\n");
            for (String row : rows) w.write(row + "\n");
        }
        Files.write(out.resolve("note.txt"), (note + "\n").getBytes(StandardCharsets.UTF_8));
    }

    static String rank(String s) throws Exception {
        return sha(s.getBytes(StandardCharsets.UTF_8));
    }

    static String sha(byte[] b) throws Exception {
        byte[] d = MessageDigest.getInstance("SHA-256").digest(b);
        StringBuilder sb = new StringBuilder();
        for (byte x : d) sb.append(String.format("%02x", x));
        return sb.toString();
    }
}
