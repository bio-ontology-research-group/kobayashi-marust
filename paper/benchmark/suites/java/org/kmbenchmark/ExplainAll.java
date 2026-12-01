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
import java.util.TreeSet;
import java.util.function.Supplier;

import org.semanticweb.owl.explanation.api.Explanation;
import org.semanticweb.owl.explanation.api.ExplanationGenerator;
import org.semanticweb.owl.explanation.api.ExplanationGeneratorFactory;
import org.semanticweb.owl.explanation.api.ExplanationManager;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.formats.FunctionalSyntaxDocumentFormat;
import org.semanticweb.owlapi.model.IRI;
import org.semanticweb.owlapi.model.OWLAxiom;
import org.semanticweb.owlapi.model.OWLDataFactory;
import org.semanticweb.owlapi.model.OWLEntity;
import org.semanticweb.owlapi.model.OWLOntology;
import org.semanticweb.owlapi.model.OWLOntologyManager;
import org.semanticweb.owlapi.reasoner.OWLReasonerFactory;

/**
 * Up to LIMIT justifications of SUB SubClassOf SUPER through the OWL Explanation API,
 * as Protégé's explanation panel asks for them.
 *
 *   ExplainAll owlexpl:FACTORY|generator:FACTORY ONTOLOGY SUB SUPER LIMIT OUTDIR
 *
 * owlexpl:F   OWL Explanation's default black-box generator (module extraction, hitting-set
 *             tree, ExplanationManager.createExplanationGeneratorFactory) over the OWLReasonerFactory F;
 * generator:G an ExplanationGeneratorFactory G with a no-argument constructor (KM's Protégé
 *             plugin: org.bioontology.kobayashimarust.protege.KMExplanationGeneratorFactory).
 *
 * SUPER may be owl:Nothing (unsatisfiability). Writes OUTDIR/result.tsv (M records, then
 * J<TAB>index<TAB>size and A<TAB>index<TAB>axiom) and OUTDIR/j-NNN.ofn, one ontology per
 * justification with the declarations of its signature. Timing covers only the
 * generator calls (load excluded and reported separately).
 */
public final class ExplainAll {
    private ExplainAll() {}

    @SuppressWarnings("unchecked")
    public static void main(String[] args) throws Exception {
        if (args.length != 6) {
            System.err.println("Usage: ExplainAll owlexpl:FACTORY|generator:FACTORY ONTOLOGY SUB SUPER LIMIT OUTDIR");
            System.exit(2);
        }
        long t0 = System.nanoTime();
        Path outDir = new File(args[5]).toPath().toAbsolutePath();
        Files.createDirectories(outDir);
        OWLOntologyManager manager = OWLManager.createOWLOntologyManager();
        OWLOntology ontology = manager.loadOntologyFromOntologyDocument(new File(args[1]));
        OWLDataFactory df = manager.getOWLDataFactory();
        OWLAxiom entailment = df.getOWLSubClassOfAxiom(df.getOWLClass(IRI.create(args[2])), df.getOWLClass(IRI.create(args[3])));
        int limit = Integer.parseInt(args[4]);
        ExplanationGeneratorFactory<OWLAxiom> factory;
        String spec = args[0];
        if (spec.startsWith("owlexpl:")) {
            OWLReasonerFactory rf = (OWLReasonerFactory) Class.forName(spec.substring(8)).getDeclaredConstructor().newInstance();
            // OWL Explanation 5 (OWL API 5) takes a manager supplier, 2.x (OWL API 4) only the factory.
            Object made;
            try {
                Supplier<OWLOntologyManager> supplier = OWLManager::createOWLOntologyManager;
                made = ExplanationManager.class.getMethod("createExplanationGeneratorFactory", OWLReasonerFactory.class, Supplier.class)
                    .invoke(null, rf, supplier);
            } catch (NoSuchMethodException legacy) {
                made = ExplanationManager.class.getMethod("createExplanationGeneratorFactory", OWLReasonerFactory.class)
                    .invoke(null, rf);
            }
            factory = (ExplanationGeneratorFactory<OWLAxiom>) made;
        } else if (spec.startsWith("generator:")) {
            factory = (ExplanationGeneratorFactory<OWLAxiom>) Class.forName(spec.substring(10)).getDeclaredConstructor().newInstance();
        } else {
            throw new IllegalArgumentException("unknown generator spec " + spec);
        }
        long t1 = System.nanoTime();
        ExplanationGenerator<OWLAxiom> generator = factory.createExplanationGenerator(ontology);
        Set<Explanation<OWLAxiom>> found = generator.getExplanations(entailment, limit);
        long t2 = System.nanoTime();

        List<TreeSet<String>> rendered = new ArrayList<>();
        List<Set<OWLAxiom>> sets = new ArrayList<>();
        for (Explanation<OWLAxiom> e : found) {
            TreeSet<String> r = new TreeSet<>();
            for (OWLAxiom a : e.getAxioms()) r.add(clean(a.getAxiomWithoutAnnotations().toString()));
            rendered.add(r);
            sets.add(e.getAxioms());
        }
        // deterministic order
        List<Integer> order = new ArrayList<>();
        for (int i = 0; i < rendered.size(); i++) order.add(i);
        order.sort((a, b) -> rendered.get(a).toString().compareTo(rendered.get(b).toString()));
        try (BufferedWriter out = Files.newBufferedWriter(outDir.resolve("result.tsv"), StandardCharsets.UTF_8)) {
            out.write("M\tgenerator\t" + spec + "\n");
            out.write("M\tload_ns\t" + (t1 - t0) + "\n");
            out.write("M\texplain_ns\t" + (t2 - t1) + "\n");
            out.write("M\tlimit\t" + limit + "\n");
            out.write("M\tjustifications\t" + found.size() + "\n");
            out.write("M\tsource_logical_axioms\t" + ontology.getLogicalAxiomCount() + "\n");
            for (int k = 0; k < order.size(); k++) {
                int i = order.get(k);
                out.write("J\t" + k + "\t" + rendered.get(i).size() + "\n");
                for (String a : rendered.get(i)) out.write("A\t" + k + "\t" + a + "\n");
                Set<OWLAxiom> axioms = new HashSet<>(sets.get(i));
                for (OWLAxiom a : sets.get(i))
                    for (OWLEntity en : a.getSignature())
                        if (!en.isBuiltIn()) axioms.add(df.getOWLDeclarationAxiom(en));
                OWLOntologyManager m2 = OWLManager.createOWLOntologyManager();
                OWLOntology j = m2.createOntology(axioms, IRI.create("urn:km:justification:" + k));
                m2.saveOntology(j, new FunctionalSyntaxDocumentFormat(),
                    IRI.create(outDir.resolve(String.format("j-%03d.ofn", k)).toUri()));
            }
            out.write("Z\tcomplete\n");
        }
        System.exit(0); // the KM plugin and some reasoners leave non-daemon threads
    }

    static String clean(String s) {
        return s.replace('\t', ' ').replace('\n', ' ').replace('\r', ' ');
    }
}
