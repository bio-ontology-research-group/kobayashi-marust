package org.bioontology.kobayashimarust.protege;

import com.google.gson.JsonArray;
import com.google.gson.JsonElement;
import com.google.gson.JsonObject;
import com.google.gson.JsonParser;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.OWLReasoner;
import org.semanticweb.owlapi.reasoner.OWLReasonerFactory;
import org.semanticweb.owlapi.util.SimpleIRIMapper;

import java.io.File;
import java.io.FileWriter;
import java.io.IOException;
import java.io.Reader;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.util.*;
import java.util.concurrent.*;

/**
 * Runs the W3C OWL 2 test cases (conformance/owl2/cases, unpacked from the WG
 * archive by conformance/owl2/extract.py) through the OWL API with a reasoner:
 * consistency and inconsistency tests by {@code isConsistent}, positive and
 * negative entailment tests by {@code isEntailed} on every logical axiom of the
 * conclusion (non-conclusion), asked as one set. Only tests of species DL with the direct
 * semantics. The premise is read in functional syntax where the test gives it,
 * otherwise in RDF/XML; imported ontologies are mapped to their local copies.
 *
 * <p>Outcome per test and kind: {@code pass}, {@code fail} (an answer that
 * contradicts the test), {@code refused} (the reasoner declined: exception),
 * {@code timeout}, or {@code load-error} (the OWL API could not read the test).
 *
 * <p>{@code main(casesDir, out.tsv, km|hermit [timeoutSeconds])}.
 */
public final class Owl2Conformance {

    public static final class Row {
        public final String test, status, kind, syntax, outcome, detail;
        public final double seconds;
        Row(String test, String status, String kind, String syntax, String outcome, double seconds, String detail) {
            this.test = test; this.status = status; this.kind = kind; this.syntax = syntax;
            this.outcome = outcome; this.seconds = seconds; this.detail = detail;
        }
        @Override public String toString() {
            return test + "\t" + status + "\t" + kind + "\t" + syntax + "\t" + outcome + "\t"
                    + String.format(Locale.ROOT, "%.2f", seconds) + "\t" + detail;
        }
    }

    private Owl2Conformance() { }

    static List<JsonObject> index(File cases) throws IOException {
        List<JsonObject> out = new ArrayList<>();
        try (Reader r = Files.newBufferedReader(new File(cases, "index.json").toPath(), StandardCharsets.UTF_8)) {
            JsonArray all = JsonParser.parseReader(r).getAsJsonArray();
            for (JsonElement e : all) out.add(e.getAsJsonObject());
        }
        return out;
    }

    static boolean has(JsonObject m, String field, String value) {
        for (JsonElement e : m.getAsJsonArray(field)) if (e.getAsString().equals(value)) return true;
        return false;
    }

    /** Kinds of reasoning test {@code m} asks for, in a fixed order. */
    static List<String> kinds(JsonObject m) {
        List<String> k = new ArrayList<>();
        for (String t : new String[]{"ConsistencyTest", "InconsistencyTest", "PositiveEntailmentTest", "NegativeEntailmentTest"}) {
            if (has(m, "types", t)) k.add(t);
        }
        return k;
    }

    static boolean inScope(JsonObject m) {
        return has(m, "species", "DL") && has(m, "semantics", "DIRECT") && !kinds(m).isEmpty();
    }

    private static String syntaxFor(JsonObject m, String role) {
        JsonObject files = m.getAsJsonObject("files");
        if (!files.has(role)) return null;
        List<String> syn = new ArrayList<>();
        for (JsonElement e : files.getAsJsonArray(role)) syn.add(e.getAsString());
        return syn.contains("ofn") ? "ofn" : syn.contains("rdf") ? "rdf" : null;
    }

    private static OWLOntology load(OWLOntologyManager manager, File dir, JsonObject m, String role, String syn)
            throws OWLOntologyCreationException {
        for (JsonElement e : m.getAsJsonArray("imports")) {
            JsonObject imp = e.getAsJsonObject();
            if (!imp.has("iri")) continue;
            File f = new File(dir, imp.get("file").getAsString() + "." + syn);
            if (!f.isFile()) f = new File(dir, imp.get("file").getAsString() + "." + (syn.equals("ofn") ? "rdf" : "ofn"));
            manager.getIRIMappers().add(new SimpleIRIMapper(IRI.create(imp.get("iri").getAsString()), IRI.create(f)));
        }
        return manager.loadOntologyFromOntologyDocument(new File(dir, role + "." + syn));
    }

    /** Runs every in-scope test with {@code factory}; each reasoner call gets {@code timeoutSeconds}. */
    public static List<Row> run(File cases, OWLReasonerFactory factory, double timeoutSeconds) throws IOException {
        return run(cases, factory, timeoutSeconds, status -> true);
    }

    /** As {@link #run(File, OWLReasonerFactory, double)}, only tests whose status passes {@code statusFilter}. */
    public static List<Row> run(File cases, OWLReasonerFactory factory, double timeoutSeconds,
                                java.util.function.Predicate<String> statusFilter) throws IOException {
        List<Row> rows = new ArrayList<>();
        ExecutorService pool = Executors.newSingleThreadExecutor(r -> {
            Thread t = new Thread(r, "owl2-conformance");
            t.setDaemon(true);
            return t;
        });
        try {
            for (JsonObject m : index(cases)) {
                if (!inScope(m)) continue;
                String test = m.get("dir").getAsString();
                String status = m.get("status").isJsonNull() ? "none" : m.get("status").getAsString();
                if (!statusFilter.test(status)) continue;
                File dir = new File(cases, test);
                for (String kind : kinds(m)) {
                    String premiseSyn = syntaxFor(m, "premise");
                    String role = kind.equals("PositiveEntailmentTest") ? "conclusion"
                            : kind.equals("NegativeEntailmentTest") ? "nonconclusion" : null;
                    if (premiseSyn == null || (role != null && syntaxFor(m, role) == null)) {
                        rows.add(new Row(test, status, kind, "-", "load-error", 0, "no premise/conclusion in a readable syntax"));
                        continue;
                    }
                    rows.add(one(pool, factory, timeoutSeconds, dir, m, test, status, kind, premiseSyn, role));
                    // A timed-out reasoner thread may still run: replace the executor.
                    if (rows.get(rows.size() - 1).outcome.equals("timeout")) {
                        pool.shutdownNow();
                        pool = Executors.newSingleThreadExecutor(r -> {
                            Thread t = new Thread(r, "owl2-conformance");
                            t.setDaemon(true);
                            return t;
                        });
                    }
                }
            }
        } finally {
            pool.shutdownNow();
        }
        return rows;
    }

    private static Row one(ExecutorService pool, OWLReasonerFactory factory, double timeoutSeconds, File dir,
                           JsonObject m, String test, String status, String kind, String premiseSyn, String role) {
        OWLOntologyManager manager = OWLManager.createOWLOntologyManager();
        OWLOntology premise;
        Set<OWLAxiom> goals = new LinkedHashSet<>();
        try {
            premise = load(manager, dir, m, "premise", premiseSyn);
            if (role != null) {
                OWLOntologyManager other = OWLManager.createOWLOntologyManager();
                OWLOntology c = load(other, dir, m, role, syntaxFor(m, role));
                goals.addAll(c.getLogicalAxioms());
            }
        } catch (Exception | Error e) {
            return new Row(test, status, kind, premiseSyn, "load-error", 0, oneLine(e));
        }
        long t0 = System.nanoTime();
        OWLReasoner[] holder = new OWLReasoner[1];
        Future<String> f = pool.submit(() -> {
            OWLReasoner r = factory.createReasoner(premise);
            holder[0] = r;
            boolean consistent = r.isConsistent();
            switch (kind) {
                case "ConsistencyTest": return consistent ? "pass" : "fail:inconsistent";
                case "InconsistencyTest": return consistent ? "fail:consistent" : "pass";
                case "PositiveEntailmentTest": {
                    if (!consistent) return "pass";   // an inconsistent premise entails everything
                    return r.isEntailed(goals) ? "pass" : "fail:not-entailed";
                }
                default: {   // NegativeEntailmentTest
                    if (!consistent) return "fail:inconsistent";
                    return r.isEntailed(goals) ? "fail:entailed" : "pass";
                }
            }
        });
        String outcome, detail = "";
        try {
            String res = f.get((long) (timeoutSeconds * 1000), TimeUnit.MILLISECONDS);
            if (res.startsWith("fail:")) { outcome = "fail"; detail = res.substring(5); }
            else outcome = res;
        } catch (TimeoutException e) {
            f.cancel(true);
            outcome = "timeout";
        } catch (ExecutionException e) {
            outcome = "refused";
            detail = oneLine(e.getCause());
        } catch (InterruptedException e) {
            Thread.currentThread().interrupt();
            outcome = "timeout";
        }
        double secs = (System.nanoTime() - t0) / 1e9;
        try { if (holder[0] != null) holder[0].dispose(); } catch (RuntimeException ignored) { }
        return new Row(test, status, kind, premiseSyn, outcome, secs, detail);
    }

    static String oneLine(Throwable e) {
        String s = e.getClass().getSimpleName() + ": " + String.valueOf(e.getMessage());
        s = s.replace('\t', ' ').replace('\n', ' ').replace('\r', ' ');
        return s.length() > 300 ? s.substring(0, 300) : s;
    }

    public static void main(String[] args) throws Exception {
        File cases = new File(args[0]);
        File out = new File(args[1]);
        String which = args.length > 2 ? args[2] : "km";
        double timeout = args.length > 3 ? Double.parseDouble(args[3]) : 60;
        OWLReasonerFactory factory;
        if (which.equals("hermit")) {
            factory = new org.semanticweb.HermiT.ReasonerFactory();
        } else {
            HermitDifferentialTest.locateKm();
            factory = new KMReasonerFactory();
        }
        List<Row> rows = run(cases, factory, timeout);
        try (FileWriter w = new FileWriter(out)) {
            w.write("test\tstatus\tkind\tsyntax\toutcome\tseconds\tdetail\n");
            for (Row r : rows) w.write(r + "\n");
        }
        Map<String, Integer> count = new TreeMap<>();
        for (Row r : rows) count.merge(r.status + " " + r.outcome, 1, Integer::sum);
        System.out.println(count);
        System.exit(0);
    }
}
