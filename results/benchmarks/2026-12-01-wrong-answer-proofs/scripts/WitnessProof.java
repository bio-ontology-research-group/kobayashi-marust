package org.kmbenchmark;

import java.io.File;
import java.io.PrintStream;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.*;
import java.util.concurrent.*;

import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.formats.FunctionalSyntaxDocumentFormat;
import org.semanticweb.owlapi.formats.OWLXMLDocumentFormat;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.profiles.OWL2ELProfile;
import org.semanticweb.owlapi.profiles.OWLProfileReport;
import org.semanticweb.owlapi.profiles.OWLProfileViolation;
import org.semanticweb.owlapi.reasoner.OWLReasoner;
import org.semanticweb.owlapi.reasoner.OWLReasonerFactory;
import uk.ac.manchester.cs.owlapi.modularity.ModuleType;
import uk.ac.manchester.cs.owlapi.modularity.SyntacticLocalityModuleExtractor;

/**
 * Untimed proofs of disputed answers. Every question is reduced to the consistency of
 * a set of axioms plus the witness assertions Q (fresh individual x):
 *   sub A B      Q = {A(x), not B(x)}   entailed iff O+Q inconsistent
 *   unsat A      Q = {A(x)}
 *   inconsistent Q = {}
 * and the countermodel questions nonsub A B / sat A / consistent use the same Q
 * (the claim is false iff O+Q is consistent).
 *
 * Usage:
 *   justify FACTORY ONT QUERY A B OUTDIR
 *       STAR module of {A,B} (whole ontology for "inconsistent"), then QuickXplain over
 *       the module's logical axioms with FACTORY: J minimal with J+Q inconsistent.
 *       Writes OUTDIR/{module.ofn, J.ofn, J.tsv, query.ofn, stats.tsv, variants/}.
 *   reduce FACTORY ONT QUERY A B OUTDIR
 *       Countermodel side: smallest failing module S for the ERRING reasoner FACTORY,
 *       i.e. S minimal (QuickXplain) such that FACTORY claims S+Q inconsistent (or, with
 *       classification oracle, claims A <= B / A unsat / S inconsistent). Writes
 *       OUTDIR/{module.ofn, S.ofn, S.tsv, query.ofn, ext.ofn (S+Q), stats.tsv}.
 *   extend ONT QUERY A B OUT.ofn OUT.owx     writes O+Q (both syntaxes)
 *   variants J.ofn QUERY A B DIR               writes DIR/v0 = J+Q and DIR/v<i> = (J - a_i)+Q, .ofn and .owx
 *   check FACTORY FILE...                      prints FILE<TAB>consistent|inconsistent|error:..
 *   elprofile J.ofn                            prints the axioms of J outside OWL 2 EL
 */
public final class WitnessProof {
    static final String X = "urn:km:witness#x";
    static long timeoutMs = Long.parseLong(System.getProperty("wp.timeout", "600000"));
    static int checks = 0;

    public static void main(String[] a) throws Exception {
        switch (a[0]) {
            case "justify": justify(a[1], a[2], a[3], a[4], a[5], a[6], false); break;
            case "reduce": justify(a[1], a[2], a[3], a[4], a[5], a[6], true); break;
            case "reducecli": cliCmd = a[1]; cliFormat = a[2]; cliPattern = java.util.regex.Pattern.compile(a[3]);
                cliA = a[6]; cliB = a[7];
                justify("cli", a[4], a[5], a[6], a[7], a[8], true); break;
            case "extend": extend(a[1], a[2], a[3], a[4], a[5], a[6]); break;
            case "variants": variants(a[1], a[2], a[3], a[4], a[5]); break;
            case "check": {
                OWLReasonerFactory f = factory(a[1]);
                for (int i = 2; i < a.length; i++) {
                    String r;
                    try {
                        OWLOntologyManager m = OWLManager.createOWLOntologyManager();
                        OWLOntology o = m.loadOntologyFromOntologyDocument(new File(a[i]));
                        Boolean c = consistent(f, o.getAxioms());
                        r = c == null ? "error:timeout" : (c ? "consistent" : "inconsistent");
                    } catch (Throwable t) { r = "error:" + oneLine(t); }
                    System.out.println(a[i] + "\t" + r);
                }
                break;
            }
            case "elprofile": {
                OWLOntologyManager m = OWLManager.createOWLOntologyManager();
                OWLOntology o = m.loadOntologyFromOntologyDocument(new File(a[1]));
                OWLProfileReport rep = new OWL2ELProfile().checkOntology(o);
                Set<String> seen = new TreeSet<>();
                for (OWLProfileViolation v : rep.getViolations()) {
                    OWLAxiom ax = v.getAxiom();
                    if (ax != null && ax.isLogicalAxiom()) seen.add(oneLine(ax) + "\t" + v.getClass().getSimpleName());
                }
                for (String s : seen) System.out.println(s);
                break;
            }
            default: throw new IllegalArgumentException(a[0]);
        }
        System.exit(0);
    }

    /** Axioms with a meaning: the logical axioms of m plus every DatatypeDefinition of the source
     *  (OWL API does not count those as logical, and locality modules leave them out). */
    static List<OWLAxiom> semantic(OWLOntology m, OWLOntology source) {
        Set<OWLAxiom> s = new LinkedHashSet<>(m.getLogicalAxioms());
        s.addAll(source.getAxioms(AxiomType.DATATYPE_DEFINITION));
        List<OWLAxiom> l = new ArrayList<>(s);
        l.sort(Comparator.comparing(Object::toString));
        return l;
    }

    /** owl:, rdf:, rdfs:, xsd: names (e.g. owl:differentFrom inside a rule atom) must not be declared. */
    static boolean reserved(OWLEntity e) {
        String i = e.getIRI().toString();
        return i.startsWith("http://www.w3.org/2002/07/owl#") || i.startsWith("http://www.w3.org/1999/02/22-rdf-syntax-ns#")
            || i.startsWith("http://www.w3.org/2000/01/rdf-schema#") || i.startsWith("http://www.w3.org/2001/XMLSchema#");
    }

    /** OWL API adds declarations for every entity in a signature, including owl:differentFrom of a
     *  DifferentIndividualsAtom; strict parsers (KM) reject those, so drop them from the file. */
    static void cleanDecls(File f) throws Exception {
        List<String> out = new ArrayList<>();
        for (String l : Files.readAllLines(f.toPath(), java.nio.charset.StandardCharsets.UTF_8)) {
            String t = l.trim();
            if (t.startsWith("Declaration(") && t.matches("Declaration\\(\\w+\\((owl|rdf|rdfs|xsd):\\w+\\)\\)")) continue;
            out.add(l);
        }
        Files.write(f.toPath(), out, java.nio.charset.StandardCharsets.UTF_8);
    }

    static String oneLine(Object o) { return String.valueOf(o).replace('\t', ' ').replace('\n', ' ').replace('\r', ' '); }

    static OWLReasonerFactory factory(String n) throws Exception {
        return (OWLReasonerFactory) Class.forName(n).getDeclaredConstructor().newInstance();
    }

    static Set<OWLAxiom> query(OWLDataFactory df, String q, String A, String B) {
        Set<OWLAxiom> s = new LinkedHashSet<>();
        OWLNamedIndividual x = df.getOWLNamedIndividual(IRI.create(X));
        switch (q) {
            case "sub": case "nonsub":
                s.add(df.getOWLClassAssertionAxiom(df.getOWLClass(IRI.create(A)), x));
                s.add(df.getOWLClassAssertionAxiom(df.getOWLObjectComplementOf(df.getOWLClass(IRI.create(B))), x));
                break;
            case "unsat": case "sat":
                s.add(df.getOWLClassAssertionAxiom(df.getOWLClass(IRI.create(A)), x));
                break;
            case "inconsistent": case "consistent": break;
            default: throw new IllegalArgumentException(q);
        }
        return s;
    }

    /** The entailment as one OWL axiom (for the KM general-query checker). */
    static OWLAxiom queryAxiom(OWLDataFactory df, String q, String A, String B) {
        switch (q) {
            case "sub": case "nonsub": return df.getOWLSubClassOfAxiom(df.getOWLClass(IRI.create(A)), df.getOWLClass(IRI.create(B)));
            case "unsat": case "sat": return df.getOWLSubClassOfAxiom(df.getOWLClass(IRI.create(A)), df.getOWLNothing());
            default: return null;
        }
    }

    static final ExecutorService EX = Executors.newCachedThreadPool(r -> { Thread t = new Thread(r); t.setDaemon(true); return t; });

    /** consistency of the axiom set; null on timeout. */
    static Boolean consistent(OWLReasonerFactory f, Collection<OWLAxiom> axioms) throws Exception {
        checks++;
        OWLOntologyManager m = OWLManager.createOWLOntologyManager();
        OWLOntology o = m.createOntology(new HashSet<>(axioms));
        Future<Boolean> fut = EX.submit(() -> {
            OWLReasoner r = f.createReasoner(o);
            try { return r.isConsistent(); } finally { r.dispose(); }
        });
        try { return fut.get(timeoutMs, TimeUnit.MILLISECONDS); }
        catch (TimeoutException e) { fut.cancel(true); return null; }
        catch (ExecutionException e) { throw new RuntimeException(e.getCause()); }
    }

    /** Claim of the (possibly erring) reasoner through its classification interface. */
    static Boolean claims(OWLReasonerFactory f, Collection<OWLAxiom> axioms, String q, OWLDataFactory df, String A, String B) throws Exception {
        checks++;
        OWLOntologyManager m = OWLManager.createOWLOntologyManager();
        OWLOntology o = m.createOntology(new HashSet<>(axioms));
        Future<Boolean> fut = EX.submit(() -> {
            OWLReasoner r = f.createReasoner(o);
            try {
                if (!r.isConsistent()) return true;   // every claim holds in an inconsistent ontology
                if (q.equals("consistent")) return false;
                r.precomputeInferences(org.semanticweb.owlapi.reasoner.InferenceType.CLASS_HIERARCHY);
                OWLClass a = df.getOWLClass(IRI.create(A));
                if (r.getUnsatisfiableClasses().contains(a)) return true;
                if (q.equals("sat")) return false;
                OWLClass b = df.getOWLClass(IRI.create(B));
                return r.getSuperClasses(a, false).containsEntity(b) || r.getEquivalentClasses(a).contains(b);
            } finally { r.dispose(); }
        });
        try { return fut.get(timeoutMs, TimeUnit.MILLISECONDS); }
        catch (TimeoutException e) { fut.cancel(true); return null; }
        catch (ExecutionException e) { throw new RuntimeException(e.getCause()); }
    }

    static String cliCmd, cliFormat; static java.util.regex.Pattern cliPattern;
    static Path cliTmp; static String cliA, cliB;

    /** External reasoner's consistency verdict on (axioms); null on timeout or no verdict. */
    static Boolean cliConsistent(Collection<OWLAxiom> axioms) throws Exception {
        checks++;
        if (cliTmp == null) cliTmp = Files.createTempDirectory(new File(System.getProperty("wp.tmp", ".")).toPath(), "cli");
        Set<OWLAxiom> s = new LinkedHashSet<>(axioms);
        OWLDataFactory df = OWLManager.getOWLDataFactory();
        for (OWLAxiom ax : axioms) for (OWLEntity e : ax.getSignature()) if (!e.isBuiltIn()) s.add(df.getOWLDeclarationAxiom(e));
        File f = cliTmp.resolve("in." + cliFormat).toFile();
        OWLOntologyManager m = OWLManager.createOWLOntologyManager();
        OWLOntology o = m.createOntology(s, IRI.create("urn:km:cli-probe"));
        m.saveOntology(o, cliFormat.equals("owx") ? new OWLXMLDocumentFormat() : new FunctionalSyntaxDocumentFormat(), IRI.create(f.toURI()));
        List<String> cmd = new ArrayList<>();
        File outf = cliTmp.resolve("out.json").toFile(); outf.delete();
        for (String w : cliCmd.split(" ")) cmd.add(w.replace("{in}", f.getAbsolutePath()).replace("{out}", outf.getAbsolutePath()));
        Process pr = new ProcessBuilder(cmd).redirectErrorStream(true).start();
        StringBuilder sb = new StringBuilder();
        Thread rd = new Thread(() -> { try { sb.append(new String(pr.getInputStream().readAllBytes())); } catch (Exception e) {} });
        rd.start();
        if (!pr.waitFor(timeoutMs, TimeUnit.MILLISECONDS)) { pr.destroyForcibly(); rd.join(1000); return null; }
        rd.join();
        if (cliCmd.contains("{out}")) {
            // classification oracle (OxidOWL JSON: class -> superclasses): "consistent" = claim absent
            if (!outf.exists()) { System.err.println("no output: " + sb.substring(0, Math.min(300, sb.length()))); return true; }
            com.fasterxml.jackson.databind.JsonNode n = new com.fasterxml.jackson.databind.ObjectMapper().readTree(outf);
            Map<String, Set<String>> sup = new HashMap<>();
            n.fields().forEachRemaining(e -> { Set<String> t = new HashSet<>(); e.getValue().forEach(v -> t.add(v.asText())); sup.put(e.getKey(), t); });
            Set<String> seen = new HashSet<>(); Deque<String> st = new ArrayDeque<>(); st.push(cliA);
            while (!st.isEmpty()) { String x = st.pop(); for (String y : sup.getOrDefault(x, Collections.emptySet())) if (seen.add(y)) st.push(y); }
            boolean claim = seen.contains(cliB) || seen.contains("http://www.w3.org/2002/07/owl#Nothing");
            return !claim;
        }
        java.util.regex.Matcher mt = cliPattern.matcher(sb);
        if (!mt.find()) { System.err.println("no verdict: " + sb.substring(0, Math.min(400, sb.length()))); return null; }
        String v = mt.group(1).toLowerCase();
        return v.equals("true") || v.equals("consistent") || v.equals("yes") || v.equals("1");
    }

    interface Oracle { boolean bad(List<OWLAxiom> s) throws Exception; }

    // QuickXplain (Junker 2004): minimal subset of c that is "bad" (inconsistent / claimed) together with b
    static List<OWLAxiom> qx(Oracle o, List<OWLAxiom> b, List<OWLAxiom> d, List<OWLAxiom> c) throws Exception {
        if (!d.isEmpty() && o.bad(b)) return new ArrayList<>();
        if (c.size() == 1) return new ArrayList<>(c);
        List<OWLAxiom> c1 = new ArrayList<>(c.subList(0, c.size() / 2)), c2 = new ArrayList<>(c.subList(c.size() / 2, c.size()));
        List<OWLAxiom> b1 = new ArrayList<>(b); b1.addAll(c1);
        List<OWLAxiom> d2 = qx(o, b1, c1, c2);
        List<OWLAxiom> b2 = new ArrayList<>(b); b2.addAll(d2);
        List<OWLAxiom> d1 = qx(o, b2, d2, c1);
        d1.addAll(d2);
        return d1;
    }

    static class Timeout extends RuntimeException { Timeout() { super("check timeout"); } }

    static void justify(String fac, String ont, String q, String A, String B, String outdir, boolean reduce) throws Exception {
        long t0 = System.nanoTime();
        Path out = new File(outdir).toPath(); Files.createDirectories(out);
        OWLOntologyManager m = OWLManager.createOWLOntologyManager();
        OWLOntology o = m.loadOntologyFromOntologyDocument(new File(ont));
        OWLDataFactory df = m.getOWLDataFactory();
        Set<OWLAxiom> Q = query(df, q, A, B);
        OWLOntology module;
        if (q.equals("inconsistent") || q.equals("consistent")) {
            module = o;
        } else {
            Set<OWLEntity> sig = new HashSet<>();
            sig.add(df.getOWLClass(IRI.create(A)));
            if (q.equals("sub") || q.equals("nonsub")) sig.add(df.getOWLClass(IRI.create(B)));
            sig.removeIf(e -> e.isTopEntity() || e.isBottomEntity());
            SyntacticLocalityModuleExtractor ex = new SyntacticLocalityModuleExtractor(m, o, ModuleType.STAR);
            module = ex.extractAsOntology(sig, IRI.create("urn:km:witness-module"));
        }
        if (module != o) m.saveOntology(module, new FunctionalSyntaxDocumentFormat(), IRI.create(out.resolve("module.ofn").toUri()));
        OWLReasonerFactory f = fac.equals("cli") ? null : factory(fac);
        List<OWLAxiom> cand = semantic(module, o);
        cand.sort(Comparator.comparing(Object::toString));
        List<OWLAxiom> base = new ArrayList<>(Q);
        Oracle oracle;
        if (reduce && fac.equals("cli") && cliCmd.contains("{out}")) base = new ArrayList<>();
        if (reduce && fac.equals("cli")) {
            // external reasoner: its consistency verdict on S+Q stands for its claim
            oracle = s -> {
                Boolean r = cliConsistent(s);
                if (r == null) throw new Timeout();
                return !r;
            };
        } else if (reduce) {
            oracle = s -> {
                Boolean r = claims(f, s, q, df, A, B);
                if (r == null) throw new Timeout();
                return r;
            };
            base = new ArrayList<>();   // the claim is about the ontology itself
        } else {
            oracle = s -> {
                Boolean r = consistent(f, s);
                if (r == null) throw new Timeout();
                return !r;
            };
        }
        List<OWLAxiom> full = new ArrayList<>(base); full.addAll(cand);
        String status;
        List<OWLAxiom> just = Collections.emptyList();
        long t1 = System.nanoTime();
        try {
            if (!oracle.bad(full)) {
                status = reduce ? "not-claimed-on-module" : "not-entailed-by-module";
                if (reduce && module != o) {
                    // the erring claim may need axioms outside the module: try the whole ontology
                    List<OWLAxiom> all = semantic(o, o);
                    all.sort(Comparator.comparing(Object::toString));
                    List<OWLAxiom> allb = new ArrayList<>(base); allb.addAll(all);
                    if (oracle.bad(allb)) { cand = all; status = "claimed-on-whole"; }
                }
            } else status = "ok";
            if (status.equals("ok") || status.equals("claimed-on-whole")) {
                just = qx(oracle, base, new ArrayList<>(), cand);
                // final deletion pass: QuickXplain is minimal only for a deterministic oracle
                for (OWLAxiom ax : new ArrayList<>(just)) {
                    List<OWLAxiom> t = new ArrayList<>(base); t.addAll(just); t.remove(ax);
                    if (oracle.bad(t)) just.remove(ax);
                }
                List<OWLAxiom> jb = new ArrayList<>(base); jb.addAll(just);
                status = oracle.bad(jb) ? "ok" : "result-not-reproduced";
            }
        } catch (Timeout e) { status = "timeout"; }
        catch (Throwable e) { status = "error:" + oneLine(e); }
        long t2 = System.nanoTime();
        String jname = reduce ? "S" : "J";
        Set<OWLAxiom> pub = new LinkedHashSet<>(just);
        for (OWLAxiom ax : just) for (OWLEntity e : ax.getSignature())
            if (!e.isBuiltIn() && !reserved(e)) pub.add(df.getOWLDeclarationAxiom(e));
        for (OWLAxiom ax : Q) for (OWLEntity e : ax.getSignature())
            if (!e.isBuiltIn() && !e.getIRI().toString().equals(X)) pub.add(df.getOWLDeclarationAxiom(e));
        OWLOntologyManager m2 = OWLManager.createOWLOntologyManager();
        OWLOntology jo = m2.createOntology(pub, IRI.create("urn:km:witness-" + jname));
        m2.saveOntology(jo, new FunctionalSyntaxDocumentFormat(), IRI.create(out.resolve(jname + ".ofn").toUri()));
        cleanDecls(out.resolve(jname + ".ofn").toFile());
        OWLAxiom qa = queryAxiom(df, q, A, B);
        if (qa != null) {
            Set<OWLAxiom> qs = new LinkedHashSet<>();
            qs.add(qa);
            for (OWLEntity e : qa.getSignature()) if (!e.isBuiltIn()) qs.add(df.getOWLDeclarationAxiom(e));
            OWLOntology qo = m2.createOntology(qs, IRI.create("urn:km:witness-query"));
            m2.saveOntology(qo, new FunctionalSyntaxDocumentFormat(), IRI.create(out.resolve("query.ofn").toUri()));
        }
        try (PrintStream p = new PrintStream(out.resolve(jname + ".tsv").toFile(), "UTF-8")) {
            TreeSet<String> r = new TreeSet<>(); for (OWLAxiom ax : just) r.add(oneLine(ax));
            for (String s : r) p.println(s);
        }
        try (PrintStream p = new PrintStream(out.resolve("stats-" + (reduce ? "reduce" : "justify") + ".tsv").toFile(), "UTF-8")) {
            p.println("status\t" + status);
            p.println("factory\t" + fac);
            p.println("oracle\t" + (reduce ? "classification-claim" : "consistency-of-J+Q"));
            p.println("ontology_logical_axioms\t" + o.getLogicalAxiomCount());
            p.println("module_logical_axioms\t" + module.getLogicalAxiomCount());
            p.println("result_axioms\t" + just.size());
            p.println("checks\t" + checks);
            p.println("module_s\t" + (t1 - t0) / 1e9);
            p.println("search_s\t" + (t2 - t1) / 1e9);
        }
        System.out.println(status + "\t" + just.size());
    }

    static void extend(String ont, String q, String A, String B, String ofn, String owx) throws Exception {
        OWLOntologyManager m = OWLManager.createOWLOntologyManager();
        OWLOntology o = m.loadOntologyFromOntologyDocument(new File(ont));
        OWLDataFactory df = m.getOWLDataFactory();
        Set<OWLAxiom> ax = new LinkedHashSet<>(o.getAxioms());
        ax.addAll(query(df, q, A, B));
        ax.add(df.getOWLDeclarationAxiom(df.getOWLNamedIndividual(IRI.create(X))));
        save(ax, "urn:km:witness-extension", ofn, owx);
    }

    static void save(Set<OWLAxiom> ax, String iri, String ofn, String owx) throws Exception {
        OWLOntologyManager m = OWLManager.createOWLOntologyManager();
        OWLOntology o = m.createOntology(ax, IRI.create(iri));
        m.saveOntology(o, new FunctionalSyntaxDocumentFormat(), IRI.create(new File(ofn).toURI()));
        cleanDecls(new File(ofn));
        if (owx != null) m.saveOntology(o, new OWLXMLDocumentFormat(), IRI.create(new File(owx).toURI()));
    }

    static void variants(String j, String q, String A, String B, String dir) throws Exception {
        Files.createDirectories(new File(dir).toPath());
        OWLOntologyManager m = OWLManager.createOWLOntologyManager();
        OWLOntology o = m.loadOntologyFromOntologyDocument(new File(j));
        OWLDataFactory df = m.getOWLDataFactory();
        List<OWLAxiom> logical = semantic(o, o);
        logical.sort(Comparator.comparing(Object::toString));
        Set<OWLAxiom> decl = new LinkedHashSet<>();
        for (OWLAxiom a : o.getAxioms()) if (!a.isLogicalAxiom() && !(a instanceof OWLDatatypeDefinitionAxiom)
                && !(a instanceof OWLDeclarationAxiom && reserved(((OWLDeclarationAxiom) a).getEntity()))) decl.add(a);
        Set<OWLAxiom> Q = query(df, q, A, B);
        decl.add(df.getOWLDeclarationAxiom(df.getOWLNamedIndividual(IRI.create(X))));
        try (PrintStream p = new PrintStream(new File(dir, "index.tsv"), "UTF-8")) {
            for (int i = 0; i <= logical.size(); i++) {
                Set<OWLAxiom> s = new LinkedHashSet<>(decl); s.addAll(Q);
                for (int k = 0; k < logical.size(); k++) if (k + 1 != i) s.add(logical.get(k));
                save(s, "urn:km:witness-variant-" + i, dir + "/v" + i + ".ofn", dir + "/v" + i + ".owx");
                p.println("v" + i + "\t" + (i == 0 ? "J+Q" : "drop\t" + oneLine(logical.get(i - 1))));
            }
        }
    }
}
