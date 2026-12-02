package org.bioontology.kobayashimarust.protege;

import java.io.File;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.util.Locale;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;

/** SerBench ontology out.ofn reps: time the plugin's initial serialisation, write the text once. */
public final class SerBench {
    public static void main(String[] a) throws Exception {
        OWLOntologyManager m = OWLManager.createOWLOntologyManager();
        OWLOntology o = m.loadOntologyFromOntologyDocument(new File(a[0]));
        int reps = Integer.parseInt(a[2]);
        String last = null;
        for (int i = 0; i < reps; i++) {
            long t = System.nanoTime();
            last = new RetainedFunctionalSyntax().prepare(o).source;
            System.out.printf(Locale.ROOT, "rep %d %.3f s %d chars%n", i, (System.nanoTime() - t) / 1e9, last.length());
        }
        Files.write(new File(a[1]).toPath(), last.getBytes(StandardCharsets.UTF_8));
    }
}
