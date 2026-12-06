import java.io.File;
import java.io.FileOutputStream;
import java.io.OutputStream;
import java.io.PrintWriter;
import java.util.Set;
import java.util.TreeSet;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.formats.FunctionalSyntaxDocumentFormat;
import org.semanticweb.owlapi.formats.OWLXMLDocumentFormat;
import org.semanticweb.owlapi.io.FileDocumentSource;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.model.parameters.Imports;
import org.semanticweb.owlapi.profiles.OWL2DLProfile;
import org.semanticweb.owlapi.profiles.OWL2ELProfile;
import org.semanticweb.owlapi.profiles.OWLProfileReport;

/** Load an ontology with its imports, merge the closure, write functional syntax and OWL/XML, and facts about it. */
public final class Prepare {
    public static void main(String[] a) throws Exception {
        File in = new File(a[0]); File dir = new File(a[1]); dir.mkdirs();
        PrintWriter meta = new PrintWriter(new File(dir, "meta.tsv.part"), "UTF-8");
        OWLOntologyManager m = OWLManager.createOWLOntologyManager();
        OWLOntologyLoaderConfiguration cfg = new OWLOntologyLoaderConfiguration()
                .setMissingImportHandlingStrategy(MissingImportHandlingStrategy.SILENT)
                .setConnectionTimeout(60000);
        final int[] missing = {0};
        m.addMissingImportListener(e -> { missing[0]++; });
        OWLOntology o = m.loadOntologyFromOntologyDocument(new FileDocumentSource(in), cfg);
        Set<OWLAxiom> axioms = new TreeSet<>();
        o.axioms(Imports.INCLUDED).forEach(axioms::add);
        OWLOntologyManager m2 = OWLManager.createOWLOntologyManager();
        OWLOntology merged = m2.createOntology(axioms, IRI.create("http://km-benchmark.example/" + a[2]));
        long logical = merged.getLogicalAxiomCount();
        meta.println("imports\t" + (o.importsClosure().count() - 1));
        meta.println("missing_imports\t" + missing[0]);
        meta.println("axioms\t" + merged.getAxiomCount());
        meta.println("logical_axioms\t" + logical);
        meta.println("classes\t" + merged.classesInSignature().count());
        meta.println("object_properties\t" + merged.objectPropertiesInSignature().count());
        meta.println("data_properties\t" + merged.dataPropertiesInSignature().count());
        meta.println("individuals\t" + merged.individualsInSignature().count());
        try (OutputStream s = new FileOutputStream(new File(dir, "input.ofn"))) {
            m2.saveOntology(merged, new FunctionalSyntaxDocumentFormat(), s);
        }
        try (OutputStream s = new FileOutputStream(new File(dir, "input.owx"))) {
            m2.saveOntology(merged, new OWLXMLDocumentFormat(), s);
        }
        if (logical <= 3000000) {
            OWLProfileReport dl = new OWL2DLProfile().checkOntology(merged);
            meta.println("in_dl\t" + dl.isInProfile());
            meta.println("dl_violations\t" + dl.getViolations().size());
            java.util.Map<String, Integer> kinds = new java.util.TreeMap<>();
            dl.getViolations().forEach(v -> kinds.merge(v.getClass().getSimpleName(), 1, Integer::sum));
            meta.println("dl_violation_kinds\t" + kinds);
            meta.println("in_el\t" + new OWL2ELProfile().checkOntology(merged).isInProfile());
        } else {
            meta.println("in_dl\tnot_checked");
        }
        meta.println("Z\tcomplete");
        meta.close();
        new File(dir, "meta.tsv.part").renameTo(new File(dir, "meta.tsv"));
    }
}
