package org.bioontology.kobayashimarust.protege;

import com.google.gson.Gson;
import com.google.gson.stream.JsonReader;
import com.google.gson.stream.JsonToken;
import org.semanticweb.owlapi.model.OWLOntology;

import java.io.BufferedReader;
import java.io.BufferedWriter;
import java.io.InputStreamReader;
import java.io.OutputStreamWriter;
import java.io.StringReader;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.concurrent.TimeUnit;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;
import java.util.concurrent.Future;

/**
 * Bridge to the Kobayashi-MaRust engine: serialise the ontology to OWL
 * functional syntax, maintain a native incremental session, and parse results.
 *
 * <p>The persistent path invokes {@code km incremental-source}; the static
 * one-shot compatibility method invokes {@code km classify --lines}.
 *
 * <p>Configuration (system property, else environment variable, else default):
 * <ul>
 *   <li>{@code km.bin} / {@code KM_BIN}: path to the {@code km} binary.
 *       Otherwise the plugin uses its bundled executable for this platform,
 *       then {@code km} on {@code PATH} (see {@link KMExecutable}).</li>
 *   <li>{@code km.timeout.seconds} / {@code KM_TIMEOUT_SECONDS} — maximum
 *       classification time. Default: 600 seconds.</li>
 * </ul>
 */
public final class Classifier {

    static void requireSupportedMode() {
        if ("1".equals(System.getenv("KM_FINITE_COVER_CHECK"))) {
            throw new UnsupportedOperationException("Java does not yet certify finite-cover publication; "
                    + "use the general original-source checking mode instead");
        }
    }

    static boolean strictMode() {
        requireSupportedMode();
        return "1".equals(System.getenv("KM_CLASSIFICATION_CHECK"));
    }

    static void requireUncheckedSurface(String surface) {
        if (strictMode()) throw new UnsupportedOperationException(
                "Strict original-source checking does not yet certify " + surface);
    }

    private static void strictEnvironment(ProcessBuilder builder) {
        builder.environment().remove("KM_LENIENT");
        builder.environment().remove("KM_UNKNOWN_DATATYPES");
    }

    /** Parsed classification result, in terms of complete class IRIs. */
    public static final class Result {
        public boolean consistent = true;
        public int dropped = 0;
        public final List<String[]> subsumptions = new ArrayList<>(); // {sub, super}
        public final List<String> unsatisfiable = new ArrayList<>();
        public final List<String> lenient = new ArrayList<>();
    }

    private static final org.slf4j.Logger LOG =
            org.slf4j.LoggerFactory.getLogger(Classifier.class);
    private static final java.util.concurrent.atomic.AtomicBoolean LENIENT_MODE_LOGGED =
            new java.util.concurrent.atomic.AtomicBoolean(false);
    private static volatile String lastLoggedModeNote;

    static void logLenientModeOnFirstUse() {
        if (strictMode()) return;
        if (LENIENT_MODE_LOGGED.compareAndSet(false, true)) {
            String note = "Kobayashi-MaRust Protege plugin: using lenient input mode "
                    + "(--lenient --unknown-datatypes=free) for OWL API / HermiT compatibility";
            lastLoggedModeNote = note;
            LOG.info(note);
            System.err.println(note);
        }
    }

    static String lastLoggedModeNote() {
        return lastLoggedModeNote;
    }

    /** Receipt for the last native source-level transaction. */
    public static final class IncrementalReceipt {
        public long revision;
        public String route_before;
        public String route_after;
        public boolean route_migrated;
        public String strategy;
        public boolean reused_fixpoint;
        public int reused_subsumptions;
        public int reused_edges;
        public int retained_states;
        public int invalidated_states;
        public int added_normalized_clauses;
        public int removed_normalized_clauses;
        public int added_rules;
        public int removed_rules;
        public boolean meaningful_incremental_update;
        // The default source session retains exact answers and locality rows;
        // these counters distinguish that work from resumed worker fixpoints.
        public long base_revision_statements;
        public long removed_statements;
        public long removed_axioms;
        public long added_statements;
        public long added_axioms;
        public long reused_index_axioms;
        public long rebuilt_index_axioms;
        // Null means an older native receipt did not report this work.
        public Long index_build_calls;
        public Long index_build_failures;
        public Long cross_revision_compiled_axioms;
        public Long same_update_compiled_axioms;
        public Long compiled_locality_axioms;
        public Long csr_axiom_records;
        public Long csr_conjunctions;
        public Long csr_literal_records;
        public long resumed_backend_states;
        public boolean reused_complete_answer;
        public boolean statement_delta_verified;
        public long affected_subjects;
        public long reclassified_subjects;
        public long module_axioms;
        public long index_axioms;
        public long reused_subjects;
        public long told_subjects;
        public long published_pairs;
        public double seconds;
        public String fallback_reason;
    }

    /**
     * Persistent native source session used by an OWLReasoner instance.
     * Commands are serialized because OWLAPI reasoner lifecycle methods may be
     * called from different UI threads while KM owns one transactional state.
     */
    public static final class Session implements AutoCloseable {
        private final String kmBin;
        private final long timeoutSeconds;
        private final Path log;
        private final Process process;
        private final BufferedWriter input;
        private final BufferedReader output;
        private final ExecutorService reads;
        private final Gson gson = new Gson();
        /** The retained committed answer: subject IRI to its superclass IRIs (non-empty rows only). */
        private final Map<String, String[]> rows = new HashMap<>();
        /** Subjects whose row changed in the most recent delta transaction; null if complete rebuild. */
        private Set<String> lastDeltaSubjects;
        private boolean lastUnsatOrConsistentChanged = true;
        /** One String instance per distinct IRI: the retained rows must not hold 2 copies per pair. */
        private Map<String, String> pool = new HashMap<>();
        private List<String> unsat = new ArrayList<>();
        private List<String> lenient = new ArrayList<>();
        private boolean consistent = true;
        private int dropped;
        /** Revision of the committed answer; -1 until the first one. */
        private long committedRevision = -1;
        private Result result;
        private IncrementalReceipt receipt;
        private volatile boolean closed;
        private final boolean strict = strictMode();

        public Session(OWLOntology ontology) throws Exception {
            this(FlattenedOntology.functionalSyntax(ontology));
        }

        public Session(String functionalSyntax) throws Exception {
            this(functionalSyntax, null);
        }

        /**
         * Start a session. {@code started} receives the session as soon as its
         * native process runs, before the first (long) transaction, so a caller
         * can interrupt that transaction.
         */
        public Session(String functionalSyntax, java.util.function.Consumer<Session> started)
                throws Exception {
            logLenientModeOnFirstUse();
            this.kmBin = KMExecutable.resolve();
            this.timeoutSeconds = parseTimeout();
            this.log = TempFiles.create("incremental", ".log");
            ProcessBuilder builder = strict
                    ? new ProcessBuilder(kmBin, "incremental-source", "--lenient=false", "--unknown-datatypes=strict")
                    : new ProcessBuilder(kmBin, "incremental-source", "--lenient", "--unknown-datatypes=free");
            if (strict) strictEnvironment(builder);
            // Complete answers as an IRI list and numeric rows (an older km
            // ignores this and sends pairs, which the reader also takes).
            builder.environment().put("KM_SESSION_RESULT", "indexed");
            // No inconsistency-witness search before the first answer: on an
            // inconsistent ontology it can take 10x the classification plus
            // 15 s, to save at most one quick reclassification on a later edit.
            builder.environment().put("KM_INCR_WITNESS", "off");
            builder.redirectError(log.toFile());
            this.process = NativeProcessTree.start(builder);
            this.input = new BufferedWriter(new OutputStreamWriter(
                    process.getOutputStream(), StandardCharsets.UTF_8));
            this.output = new BufferedReader(new InputStreamReader(
                    process.getInputStream(), StandardCharsets.UTF_8));
            this.reads = Executors.newSingleThreadExecutor(runnable -> {
                Thread thread = new Thread(runnable, "km-incremental-response");
                thread.setDaemon(true);
                return thread;
            });
            try {
                if (started != null) started.accept(this);
                transact("init", functionalSyntax);
            } catch (Exception error) {
                close();
                throw error;
            }
        }

        public synchronized Result replace(OWLOntology ontology) throws Exception {
            return replace(FlattenedOntology.functionalSyntax(ontology));
        }

        public synchronized Result replace(String functionalSyntax) throws Exception {
            replaceRows(functionalSyntax);
            return result();
        }

        /**
         * Replace the source and patch the retained rows. Returns whether the
         * answer (rows, unsatisfiable classes, consistency) differs from the
         * committed one. A refused or failed update leaves the committed answer
         * untouched.
         */
        public synchronized boolean replaceRows(String functionalSyntax) throws Exception {
            return transact("replace", functionalSyntax);
        }

        public synchronized Result result() {
            if (result == null && committedRevision >= 0) {
                Result r = new Result();
                r.consistent = consistent;
                r.dropped = dropped;
                for (Map.Entry<String, String[]> e : rows.entrySet()) {
                    for (String o : e.getValue()) r.subsumptions.add(new String[]{e.getKey(), o});
                }
                r.unsatisfiable.addAll(unsat);
                r.lenient.addAll(lenient);
                result = r;
            }
            return result;
        }

        public synchronized List<String> lenient() { return Collections.unmodifiableList(lenient); }

        /** Retained subject rows; the map is the live committed state, read it under no concurrent update. */
        public synchronized Map<String, String[]> rows() { return Collections.unmodifiableMap(rows); }

        synchronized Set<String> lastDeltaSubjects() { return lastDeltaSubjects; }

        synchronized boolean lastUnsatOrConsistentChanged() { return lastUnsatOrConsistentChanged; }

        public synchronized List<String> unsatisfiable() { return Collections.unmodifiableList(unsat); }

        public synchronized boolean consistent() { return consistent; }

        public synchronized int dropped() { return dropped; }

        public synchronized IncrementalReceipt receipt() {
            return receipt;
        }

        /**
         * One transaction. The native answer is a row delta against the committed
         * revision when it can be, else the complete taxonomy. A delta that does
         * not apply to the committed revision is replaced by a complete answer
         * for the same native revision (`classify`). Nothing is committed until
         * the whole answer has been validated.
         */
        private boolean transact(String op, String source) throws Exception {
            WireResponse wire = exchange(op, source,
                    "replace".equals(op) && committedRevision >= 0 ? committedRevision : null);
            if (wire.revision != null && wire.receipt != null) wire.receipt.revision = wire.revision;
            boolean isDelta = wire.result.delta != null && wire.result.delta;
            if (isDelta && (wire.result.base_revision == null || wire.revision == null
                    || committedRevision < 0 || wire.result.base_revision != committedRevision
                    || wire.revision != committedRevision + 1)) {
                WireResponse full = exchange("classify", null, null);
                if (full.result.delta != null && full.result.delta) {
                    throw failure("KM answered a complete-answer request with a delta");
                }
                if (full.revision == null || !full.revision.equals(wire.revision)) {
                    throw failure("KM complete answer is for revision " + full.revision
                            + ", not " + wire.revision);
                }
                wire = new WireResponse(wire, full.result);
                isDelta = false;
            }
            WireResult r = wire.result;
            if (r.dropped != 0) {
                throw new RuntimeException("Kobayashi-MaRust declined a complete classification: "
                        + r.dropped + " clause(s) were dropped");
            }
            List<String> newUnsat = r.unsatisfiable == null ? new ArrayList<>() : r.unsatisfiable;
            boolean changed;
            if (isDelta) {
                // Validate every row before the first mutation.
                if (r.rows != null) for (WireRow row : r.rows) {
                    if (row == null || row.s == null) throw failure("KM returned a malformed delta row");
                }
                changed = r.rows != null && !r.rows.isEmpty();
                Set<String> deltaSubjects = new java.util.HashSet<>();
                if (r.rows != null) for (WireRow row : r.rows) {
                    String s = intern(row.s);
                    deltaSubjects.add(s);
                    if (row.o == null || row.o.length == 0) {
                        rows.remove(s);
                    } else {
                        String[] o = new String[row.o.length];
                        for (int i = 0; i < o.length; i++) o[i] = intern(row.o[i]);
                        rows.put(s, o);
                    }
                }
                boolean unsatOrConsistentChanged = !newUnsat.equals(unsat) || r.consistent != consistent;
                changed |= unsatOrConsistentChanged;
                lastDeltaSubjects = deltaSubjects;
                lastUnsatOrConsistentChanged = unsatOrConsistentChanged;
            } else {
                lastDeltaSubjects = null;
                lastUnsatOrConsistentChanged = true;
                rows.clear();
                if (r.builtRows != null) {
                    pool = r.builtPool != null ? r.builtPool : new HashMap<>();
                    rows.putAll(r.builtRows);
                } else if (r.subsumptions != null) {
                    pool = new HashMap<>();
                    Map<String, ArrayList<String>> grouped = new HashMap<>();
                    for (String[] p : r.subsumptions) {
                        grouped.computeIfAbsent(p[0], k -> new ArrayList<>()).add(p[1]);
                    }
                    for (Map.Entry<String, ArrayList<String>> e : grouped.entrySet()) {
                        String[] o = new String[e.getValue().size()];
                        for (int i = 0; i < o.length; i++) o[i] = intern(e.getValue().get(i));
                        rows.put(intern(e.getKey()), o);
                    }
                } else {
                    pool = new HashMap<>();
                }
                changed = true;
            }
            unsat = newUnsat;
            lenient = r.lenient == null ? new ArrayList<>() : r.lenient;
            consistent = r.consistent;
            dropped = r.dropped;
            committedRevision = wire.revision == null ? committedRevision + 1 : wire.revision;
            receipt = wire.receipt;
            if (changed) result = null;
            return changed;
        }

        private String intern(String iri) {
            String known = pool.putIfAbsent(iri, iri);
            return known == null ? iri : known;
        }

        private WireResponse exchange(String op, String source, Long baseRevision) throws Exception {
            if (closed || !process.isAlive()) {
                throw failure("KM incremental process is not running");
            }
            // The request object, written by hand: gson escapes every '<', '>'
            // and '=' of the source as a six-byte escape sequence (HTML-safe
            // output), which makes the request larger than the source (7 % on
            // ore_ont_1886) and is slow to write on a cold JVM. KM decodes the same
            // string from this plain escaping.
            input.write("{\"op\":");
            writeJsonString(input, op);
            if (source != null) {
                input.write(",\"functional_syntax\":");
                writeJsonString(input, source);
            }
            if (baseRevision != null) input.write(",\"base_revision\":" + baseRevision);
            if ("init".equals(op) || "replace".equals(op)) {
                input.write(",\"lenient\":" + !strict + ",\"unknown_datatypes\":");
                writeJsonString(input, strict ? "strict" : "free");
            }
            input.write('}');
            input.newLine();
            input.flush();

            Future<WireResponse> pending = reads.submit(() -> {
                String line = output.readLine();
                if (line == null) return null;
                return parseWireResponse(line);
            });
            final WireResponse wire;
            try {
                wire = pending.get(timeoutSeconds, TimeUnit.SECONDS);
            } catch (InterruptedException error) {
                pending.cancel(true);
                NativeProcessTree.terminateAndWait(process);
                Thread.currentThread().interrupt();
                throw failure("KM incremental request was interrupted", error);
            } catch (java.util.concurrent.ExecutionException error) {
                Throwable cause = error.getCause() != null ? error.getCause() : error;
                if (cause instanceof InvalidWireJsonException) {
                    throw failure("KM returned invalid incremental JSON: "
                            + ((InvalidWireJsonException) cause).snippet, cause.getCause());
                }
                throw failure("KM incremental " + op + " failed", cause);
            } catch (Exception error) {
                pending.cancel(true);
                NativeProcessTree.terminateAndWait(process);
                throw failure("KM incremental request timed out after "
                        + timeoutSeconds + " seconds", error);
            }
            if (wire == null) {
                throw failure("KM incremental process closed its output");
            }
            if (!"ok".equals(wire.status) || wire.result == null) {
                throw failure("KM incremental " + op + " failed: "
                        + (wire.error != null ? wire.error : wire.snippet));
            }
            return wire;
        }

        /** A JSON string literal: quote, backslash and control characters escaped, the rest as is. */
        static void writeJsonString(java.io.Writer out, String value) throws java.io.IOException {
            out.write('"');
            int n = value.length();
            int run = 0;
            for (int i = 0; i < n; i++) {
                char c = value.charAt(i);
                if (c >= 0x20 && c != '"' && c != '\\') continue;
                out.write(value, run, i - run);
                switch (c) {
                    case '"': out.write("\\\""); break;
                    case '\\': out.write("\\\\"); break;
                    case '\n': out.write("\\n"); break;
                    case '\r': out.write("\\r"); break;
                    case '\t': out.write("\\t"); break;
                    default: out.write(String.format("\\u%04x", (int) c)); break;
                }
                run = i + 1;
            }
            out.write(value, run, n - run);
            out.write('"');
        }

        private WireResponse parseWireResponse(String line) throws Exception {
            String snippet = line.length() > 4096 ? line.substring(0, 4096) + "..." : line;
            try (JsonReader reader = new JsonReader(new StringReader(line))) {
                WireResponse wire = new WireResponse();
                wire.snippet = snippet;
                reader.beginObject();
                while (reader.hasNext()) {
                    String name = reader.nextName();
                    if (reader.peek() == JsonToken.NULL) {
                        reader.nextNull();
                        continue;
                    }
                    switch (name) {
                        case "status":
                            wire.status = reader.nextString();
                            break;
                        case "error":
                            wire.error = reader.nextString();
                            break;
                        case "revision":
                            wire.revision = reader.nextLong();
                            break;
                        case "receipt":
                            wire.receipt = gson.fromJson(reader, IncrementalReceipt.class);
                            break;
                        case "result":
                            wire.result = parseWireResult(reader);
                            break;
                        default:
                            reader.skipValue();
                            break;
                    }
                }
                reader.endObject();
                return wire;
            } catch (Exception error) {
                throw new InvalidWireJsonException(snippet, error);
            }
        }

        private WireResult parseWireResult(JsonReader reader) throws Exception {
            WireResult r = new WireResult();
            reader.beginObject();
            while (reader.hasNext()) {
                String name = reader.nextName();
                if (reader.peek() == JsonToken.NULL) {
                    reader.nextNull();
                    continue;
                }
                switch (name) {
                    case "consistent":
                        r.consistent = reader.nextBoolean();
                        break;
                    case "dropped":
                        r.dropped = reader.nextInt();
                        break;
                    case "delta":
                        r.delta = reader.nextBoolean();
                        break;
                    case "base_revision":
                        r.base_revision = reader.nextLong();
                        break;
                    case "unsatisfiable": {
                        List<String> list = new ArrayList<>();
                        reader.beginArray();
                        while (reader.hasNext()) list.add(reader.nextString());
                        reader.endArray();
                        r.unsatisfiable = list;
                        break;
                    }
                    case "lenient": {
                        List<String> list = new ArrayList<>();
                        reader.beginArray();
                        while (reader.hasNext()) list.add(reader.nextString());
                        reader.endArray();
                        r.lenient = list;
                        break;
                    }
                    case "rows": {
                        List<WireRow> rowsList = new ArrayList<>();
                        reader.beginArray();
                        while (reader.hasNext()) {
                            rowsList.add(gson.fromJson(reader, WireRow.class));
                        }
                        reader.endArray();
                        r.rows = rowsList;
                        break;
                    }
                    case "iris": {
                        // Indexed answer (KM_SESSION_RESULT=indexed): every IRI once,
                        // then "supers" as positions into this list.
                        Map<String, String> localPool = new HashMap<>();
                        List<String> list = new ArrayList<>();
                        reader.beginArray();
                        while (reader.hasNext()) {
                            String iri = reader.nextString();
                            String known = localPool.putIfAbsent(iri, iri);
                            list.add(known == null ? iri : known);
                        }
                        reader.endArray();
                        r.iris = list.toArray(new String[0]);
                        r.builtPool = localPool;
                        break;
                    }
                    case "supers": {
                        if (r.iris == null) throw new IllegalStateException("supers before iris");
                        String[] iris = r.iris;
                        Map<String, String[]> builtRows = new HashMap<>();
                        int[] buf = new int[16];
                        reader.beginArray();
                        while (reader.hasNext()) {
                            reader.beginArray();
                            String sub = iris[reader.nextInt()];
                            int count = 0;
                            while (reader.hasNext()) {
                                if (count == buf.length) buf = Arrays.copyOf(buf, 2 * count);
                                buf[count++] = reader.nextInt();
                            }
                            reader.endArray();
                            String[] sups = new String[count];
                            for (int i = 0; i < count; i++) sups[i] = iris[buf[i]];
                            if (builtRows.put(sub, sups) != null)
                                throw new IllegalStateException("subject listed twice: " + sub);
                        }
                        reader.endArray();
                        r.builtRows = builtRows;
                        break;
                    }
                    case "subsumptions": {
                        Map<String, String[]> builtRows = new HashMap<>();
                        Map<String, String> localPool = new HashMap<>();
                        String curSub = null;
                        ArrayList<String> curList = new ArrayList<>();
                        reader.beginArray();
                        while (reader.hasNext()) {
                            reader.beginArray();
                            String sub = reader.nextString();
                            String sup = reader.nextString();
                            while (reader.hasNext()) reader.skipValue();
                            reader.endArray();
                            String isup = localPool.putIfAbsent(sup, sup);
                            if (isup == null) isup = sup;
                            if (curSub != null && curSub.equals(sub)) {
                                curList.add(isup);
                            } else {
                                if (curSub != null) {
                                    String[] existing = builtRows.get(curSub);
                                    if (existing == null) {
                                        builtRows.put(curSub, curList.toArray(new String[0]));
                                    } else {
                                        String[] merged = new String[existing.length + curList.size()];
                                        System.arraycopy(existing, 0, merged, 0, existing.length);
                                        for (int i = 0; i < curList.size(); i++) merged[existing.length + i] = curList.get(i);
                                        builtRows.put(curSub, merged);
                                    }
                                    curList.clear();
                                }
                                String isub = localPool.putIfAbsent(sub, sub);
                                if (isub == null) isub = sub;
                                curSub = isub;
                                curList.add(isup);
                            }
                        }
                        if (curSub != null) {
                            String[] existing = builtRows.get(curSub);
                            if (existing == null) {
                                builtRows.put(curSub, curList.toArray(new String[0]));
                            } else {
                                String[] merged = new String[existing.length + curList.size()];
                                System.arraycopy(existing, 0, merged, 0, existing.length);
                                for (int i = 0; i < curList.size(); i++) merged[existing.length + i] = curList.get(i);
                                builtRows.put(curSub, merged);
                            }
                        }
                        reader.endArray();
                        r.builtRows = builtRows;
                        r.builtPool = localPool;
                        break;
                    }
                    default:
                        reader.skipValue();
                        break;
                }
            }
            reader.endObject();
            return r;
        }

        private RuntimeException failure(String message) {
            return failure(message, null);
        }

        private RuntimeException failure(String message, Throwable cause) {
            String diagnostics = "";
            try {
                diagnostics = new String(Files.readAllBytes(log), StandardCharsets.UTF_8);
            } catch (Exception ignored) {
                // The primary protocol error remains authoritative.
            }
            String complete = diagnostics.isEmpty() ? message : message + "\n" + diagnostics;
            return cause == null ? new RuntimeException(complete)
                    : new RuntimeException(complete, cause);
        }

        /** Cancel an active native request without waiting for the session lock. */
        public void interrupt() {
            closed = true;
            NativeProcessTree.terminateAndWait(process);
            reads.shutdownNow();
            try { input.close(); } catch (Exception ignored) { }
            try { output.close(); } catch (Exception ignored) { }
            TempFiles.delete(log);
        }

        @Override
        public synchronized void close() {
            if (closed) return;
            closed = true;
            try { input.close(); } catch (Exception ignored) { }
            NativeProcessTree.terminateAndWait(process);
            reads.shutdownNow();
            TempFiles.delete(log);
        }
    }

    private static final class InvalidWireJsonException extends RuntimeException {
        final String snippet;
        InvalidWireJsonException(String snippet, Throwable cause) {
            super(cause);
            this.snippet = snippet;
        }
    }

    private static final class WireResponse {
        String status;
        String error;
        String snippet;
        Long revision;
        WireResult result;
        IncrementalReceipt receipt;

        WireResponse() {}

        /** The replace response's receipt and revision with the complete answer of that revision. */
        WireResponse(WireResponse base, WireResult result) {
            this.status = base.status;
            this.snippet = base.snippet;
            this.revision = base.revision;
            this.receipt = base.receipt;
            this.result = result;
        }
    }

    private static final class WireRow {
        String s;
        String[] o;
    }

    private static final class WireResult {
        boolean consistent;
        int dropped;
        List<String[]> subsumptions;
        Map<String, String[]> builtRows;
        Map<String, String> builtPool;
        /** IRIs of an indexed answer, by position. */
        String[] iris;
        List<String> unsatisfiable;
        List<String> lenient;
        // Row-delta answers: only subjects whose superclass set changed.
        Boolean delta;
        Long base_revision;
        List<WireRow> rows;
    }

    private Classifier() {}

    private static String cfg(String prop, String env, String def) {
        String v = System.getProperty(prop);
        if (v == null || v.isEmpty()) v = System.getenv(env);
        return (v == null || v.isEmpty()) ? def : v;
    }

    private static long parseTimeout() {
        final long timeout;
        try {
            timeout = Long.parseLong(cfg(
                    "km.timeout.seconds", "KM_TIMEOUT_SECONDS", "600"));
        } catch (NumberFormatException error) {
            throw new IllegalArgumentException(
                    "km.timeout.seconds must be an integer number of seconds", error);
        }
        if (timeout <= 0) {
            throw new IllegalArgumentException(
                    "km.timeout.seconds must be greater than zero");
        }
        return timeout;
    }

    /**
     * Entailed types and equalities of the named individuals, as reported by
     * {@code km classify --lines --realize}. Individuals and classes are full
     * IRIs. {@code owl:Thing} is never listed; individuals with no entry have
     * only {@code owl:Thing} as a type.
     */
    public static final class Realization {
        public boolean consistent = true;
        public int dropped = 0;
        /** Individual IRI to the IRIs of all its entailed named classes. */
        public final Map<String, List<String>> types = new HashMap<>();
        /** Pairs {a, b} with a &lt; b. */
        public final List<String[]> same = new ArrayList<>();
    }

    /**
     * Run {@code km classify --lines <flags>} once on the given functional
     * syntax and return the output lines. The incremental session cannot
     * realize or report properties, so these are separate one-shot native
     * runs. {@code onStart} receives the process so the caller can cancel it.
     * Fails on a non-zero exit, on a time out, and when the output has no
     * {@code CONSISTENT} row.
     */
    static List<String> oneShot(String functionalSyntax, String[] flags, String label,
                                        java.util.function.Consumer<Process> onStart) throws Exception {
        boolean strict = strictMode();
        if (strict && flags.length != 0) {
            throw new UnsupportedOperationException("Strict classification does not certify extended row families");
        }
        logLenientModeOnFirstUse();
        String kmBin = KMExecutable.resolve();
        long timeout = parseTimeout();
        Path tmp = TempFiles.create(label.replace(' ', '-'), ".ofn");
        Path log = null;
        try {
            log = TempFiles.create(label.replace(' ', '-'), ".log");
            Files.write(tmp, functionalSyntax.getBytes(StandardCharsets.UTF_8));
            List<String> command = new ArrayList<>();
            command.add(kmBin);
            command.add("classify");
            command.add("--lines");
            if (strict) {
                command.add("--lenient=false");
                command.add("--unknown-datatypes=strict");
            } else {
                command.add("--lenient");
                command.add("--unknown-datatypes=free");
            }
            for (String flag : flags) {
                if (!"--lenient".equals(flag) && !"--unknown-datatypes=free".equals(flag)) {
                    command.add(flag);
                }
            }
            command.add("--format");
            command.add("functional");
            command.add(tmp.toString());
            ProcessBuilder pb = new ProcessBuilder(command);
            if (strict) strictEnvironment(pb);
            pb.redirectErrorStream(true);
            pb.redirectOutput(log.toFile());
            Process proc = NativeProcessTree.start(pb);
            try {
                if (onStart != null) onStart.accept(proc);
                if (!proc.waitFor(timeout, TimeUnit.SECONDS)) {
                    throw new RuntimeException(
                            "Kobayashi-MaRust " + label + " timed out after " + timeout + " seconds");
                }
            } catch (InterruptedException interrupted) {
                Thread.currentThread().interrupt();
                throw interrupted;
            } finally {
                // Own the process even when the start hook or waiting thread
                // fails; unregister only after termination and reaping.
                NativeProcessTree.terminateAndWait(proc);
                if (onStart != null) onStart.accept(null);
            }
            int rc = proc.exitValue();
            List<String> lines = Files.readAllLines(log, StandardCharsets.UTF_8);
            if (rc != 0) {
                String joined = String.join("\n", lines);
                if (rc == 3 && joined.contains("unsupported:")) {
                    throw new UnsupportedOperationException("Kobayashi-MaRust " + label + " failed (exit "
                            + rc + "):\n" + joined);
                }
                throw new RuntimeException("Kobayashi-MaRust " + label + " failed (exit "
                        + rc + "):\n" + joined);
            }
            boolean protocolSeen = false;
            for (String line : lines) {
                if (line.startsWith("CONSISTENT ")) protocolSeen = true;
            }
            if (!protocolSeen) {
                throw new RuntimeException("Kobayashi-MaRust returned no " + label + " result:\n"
                        + String.join("\n", lines));
            }
            return lines;
        } finally {
            TempFiles.delete(tmp);
            TempFiles.delete(log);
        }
    }

    /** The one value of an {@code APPROXIMATE} row, or null. */
    static String approximate(List<String> lines) {
        for (String line : lines) {
            String[] f = line.split("\t");
            if (f.length == 2 && f[0].equals("APPROXIMATE")) return f[1];
        }
        return null;
    }

    static boolean consistentRow(List<String> lines) {
        boolean consistent = true;
        for (String line : lines) {
            if (line.startsWith("CONSISTENT ")) consistent = line.trim().endsWith("1");
        }
        return consistent;
    }

    static int droppedRow(List<String> lines) {
        int dropped = 0;
        for (String line : lines) {
            if (line.startsWith("DROPPED ")) {
                try { dropped = Integer.parseInt(line.trim().substring(8)); }
                catch (NumberFormatException ignore) { }
            }
        }
        return dropped;
    }

    /**
     * Run {@code km classify --lines --realize} once on the given functional
     * syntax. {@code onStart} receives the process so the caller can cancel it.
     */
    public static Realization realize(String functionalSyntax,
                                      java.util.function.Consumer<Process> onStart) throws Exception {
        List<String> lines = oneShot(functionalSyntax, new String[]{"--realize"}, "realization", onStart);
        Realization r = new Realization();
        r.consistent = consistentRow(lines);
        r.dropped = droppedRow(lines);
        for (String line : lines) {
            String[] f = line.split("\t");
            if (f.length == 3 && f[0].equals("TYPE")) {
                r.types.computeIfAbsent(f[1], k -> new ArrayList<>()).add(f[2]);
            } else if (f.length == 3 && f[0].equals("SAME")) {
                r.same.add(new String[]{f[1], f[2]});
            }
        }
        String approximate = approximate(lines);
        if (approximate != null) {
            throw new RuntimeException("Kobayashi-MaRust declined a complete realization: "
                    + "the answer is approximate (" + approximate + ")");
        }
        if (r.dropped != 0) {
            throw new RuntimeException("Kobayashi-MaRust declined a complete realization: "
                    + r.dropped + " clause(s) were dropped");
        }
        return r;
    }

    /**
     * The object property rows of {@code km classify --lines --properties}
     * (see {@code docs/PROPERTIES.md}). Names are full IRIs; an inverse
     * expression keeps its {@code ObjectInverseOf(...)} spelling.
     */
    public static final class Properties {
        public boolean consistent = true;
        public int dropped = 0;
        /** Pairs {r, f}: {@code r} named, {@code f} a property expression. */
        public final List<String[]> subproperties = new ArrayList<>();
        /** Properties equivalent to the universal property. */
        public final List<String> top = new ArrayList<>();
        /** Empty properties. */
        public final List<String> bottom = new ArrayList<>();
        /** Pairs {r, C}. */
        public final List<String[]> domains = new ArrayList<>();
        public final List<String[]> ranges = new ArrayList<>();
    }

    /**
     * Run {@code km classify --lines --properties} once on the given
     * functional syntax. {@code onStart} receives the process so the caller
     * can cancel it. An approximate answer or a dropped clause is refused.
     */
    public static Properties properties(String functionalSyntax,
                                        java.util.function.Consumer<Process> onStart) throws Exception {
        List<String> lines = oneShot(functionalSyntax, new String[]{"--properties"},
                "property classification", onStart);
        Properties p = new Properties();
        p.consistent = consistentRow(lines);
        p.dropped = droppedRow(lines);
        for (String line : lines) {
            String[] f = line.split("\t");
            if (f.length == 3 && f[0].equals("SUBPROP")) p.subproperties.add(new String[]{f[1], f[2]});
            else if (f.length == 2 && f[0].equals("TOPPROP")) p.top.add(f[1]);
            else if (f.length == 2 && f[0].equals("BOTPROP")) p.bottom.add(f[1]);
            else if (f.length == 3 && f[0].equals("DOMAIN")) p.domains.add(new String[]{f[1], f[2]});
            else if (f.length == 3 && f[0].equals("RANGE")) p.ranges.add(new String[]{f[1], f[2]});
        }
        String approximate = approximate(lines);
        if (approximate != null) {
            throw new RuntimeException("Kobayashi-MaRust declined a complete property classification: "
                    + "the answer is approximate (" + approximate + ")");
        }
        if (p.dropped != 0) {
            throw new RuntimeException("Kobayashi-MaRust declined a complete property classification: "
                    + p.dropped + " clause(s) were dropped");
        }
        return p;
    }

    /**
     * The data property rows of {@code km classify --lines --data-properties}.
     * Names are full IRIs.
     */
    public static final class DataProperties {
        public boolean consistent = true;
        public int dropped = 0;
        public boolean disjointComputed = true;
        public final List<String[]> subproperties = new ArrayList<>();
        public final List<String> top = new ArrayList<>();
        public final List<String> bottom = new ArrayList<>();
        public final List<String[]> domains = new ArrayList<>();
        public final List<String[]> disjoint = new ArrayList<>();
    }

    /**
     * Run {@code km classify --lines --data-properties} once on the given
     * functional syntax. An approximate answer or a dropped clause is refused.
     */
    public static DataProperties dataProperties(String functionalSyntax,
                                                java.util.function.Consumer<Process> onStart) throws Exception {
        List<String> lines = oneShot(functionalSyntax, new String[]{"--data-properties"},
                "data property classification", onStart);
        DataProperties d = new DataProperties();
        d.consistent = consistentRow(lines);
        d.dropped = droppedRow(lines);
        for (String line : lines) {
            String[] f = line.split("\t");
            if (f.length == 3 && f[0].equals("SUBDATAPROP")) d.subproperties.add(new String[]{f[1], f[2]});
            else if (f.length == 2 && f[0].equals("TOPDATAPROP")) d.top.add(f[1]);
            else if (f.length == 2 && f[0].equals("BOTDATAPROP")) d.bottom.add(f[1]);
            else if (f.length == 3 && f[0].equals("DATADOMAIN")) d.domains.add(new String[]{f[1], f[2]});
            else if (f.length == 3 && f[0].equals("DISJOINTDATAPROP")) d.disjoint.add(new String[]{f[1], f[2]});
            else if (f.length == 1 && f[0].equals("NODATADISJOINT")) d.disjointComputed = false;
        }
        String approximate = approximate(lines);
        if (approximate != null) {
            throw new RuntimeException("Kobayashi-MaRust declined a complete data property classification: "
                    + "the answer is approximate (" + approximate + ")");
        }
        if (d.dropped != 0) {
            throw new RuntimeException("Kobayashi-MaRust declined a complete data property classification: "
                    + d.dropped + " clause(s) were dropped");
        }
        return d;
    }

    /**
     * The object property value rows of {@code km classify --lines --values}.
     * Triples {@code {r, a, b}} are full IRIs.
     */
    public static final class Values {
        public boolean consistent = true;
        public int dropped = 0;
        public final List<String[]> values = new ArrayList<>();
    }

    /**
     * Run {@code km classify --lines --values} once on the given functional
     * syntax. An approximate answer or a dropped clause is refused.
     */
    public static Values values(String functionalSyntax,
                                java.util.function.Consumer<Process> onStart) throws Exception {
        List<String> lines = oneShot(functionalSyntax, new String[]{"--values"},
                "object property values", onStart);
        Values v = new Values();
        v.consistent = consistentRow(lines);
        v.dropped = droppedRow(lines);
        for (String line : lines) {
            String[] f = line.split("\t");
            if (f.length == 4 && f[0].equals("VALUE")) v.values.add(new String[]{f[1], f[2], f[3]});
        }
        String approximate = approximate(lines);
        if (approximate != null) {
            throw new RuntimeException("Kobayashi-MaRust declined a complete object property values run: "
                    + "the answer is approximate (" + approximate + ")");
        }
        if (v.dropped != 0) {
            throw new RuntimeException("Kobayashi-MaRust declined a complete object property values run: "
                    + v.dropped + " clause(s) were dropped");
        }
        return v;
    }

    /**
     * Run {@code km classify --lines --top} once on the given functional
     * syntax and return the IRIs of named classes entailed equivalent to
     * {@code owl:Thing}. An approximate answer or a dropped clause is refused.
     */
    public static List<String> topClasses(String functionalSyntax,
                                          java.util.function.Consumer<Process> onStart) throws Exception {
        List<String> lines = oneShot(functionalSyntax, new String[]{"--top"},
                "top class check", onStart);
        String approximate = approximate(lines);
        if (approximate != null) {
            throw new RuntimeException("Kobayashi-MaRust declined a complete top class check: "
                    + "the answer is approximate (" + approximate + ")");
        }
        int dropped = droppedRow(lines);
        if (dropped != 0) {
            throw new RuntimeException("Kobayashi-MaRust declined a complete top class check: "
                    + dropped + " clause(s) were dropped");
        }
        List<String> top = new ArrayList<>();
        for (String line : lines) {
            String[] f = line.split("\t");
            if (f.length == 2 && f[0].equals("TOP")) top.add(f[1]);
        }
        return top;
    }

    /** Decide every top bit against the unchanged original source, before revision commit. */
    static Set<String> checkedTopClasses(String original, Map<String, String> queries,
            java.util.function.Consumer<Process> onStart) throws Exception {
        requireSupportedMode();
        Set<String> checked = new java.util.HashSet<>();
        for (Map.Entry<String, String> query : queries.entrySet()) {
            if (CheckedQuery.decide(original, query.getValue(), onStart)) checked.add(query.getKey());
        }
        return checked;
    }

    public static Result classify(OWLOntology ontology) throws Exception {
        logLenientModeOnFirstUse();
        String kmBin = KMExecutable.resolve();
        long timeout = parseTimeout();

        // Flatten the complete imports closure. KM intentionally rejects
        // unresolved owl:imports declarations rather than classifying a
        // partial ontology.
        Path tmp = TempFiles.create("classify", ".ofn");
        Path log = null;
        try {
            log = TempFiles.create("classify", ".log");
            FlattenedOntology.save(ontology, tmp);

            boolean strict = strictMode();
            ProcessBuilder pb = new ProcessBuilder(
                    kmBin, "classify", "--lines", strict ? "--lenient=false" : "--lenient",
                    strict ? "--unknown-datatypes=strict" : "--unknown-datatypes=free",
                    "--format", "functional", tmp.toString());
            if (strict) strictEnvironment(pb);
            pb.redirectErrorStream(true);
            pb.redirectOutput(log.toFile());
            Process proc = NativeProcessTree.start(pb);

            if (!proc.waitFor(timeout, TimeUnit.SECONDS)) {
                NativeProcessTree.terminateAndWait(proc);
                throw new RuntimeException(
                        "Kobayashi-MaRust classification timed out after "
                        + timeout + " seconds");
            }
            int rc = proc.exitValue();
            List<String> lines = Files.readAllLines(log, StandardCharsets.UTF_8);
            if (rc != 0) {
                throw new RuntimeException(
                        "Kobayashi-MaRust classification failed (exit "
                        + rc + "):\n" + String.join("\n", lines));
            }
            Result r = new Result();
            boolean protocolSeen = false;
            String approximate = null;
            for (String line : lines) {
                String[] f = line.split("\t");
                if (line.startsWith("CONSISTENT ")) {
                    protocolSeen = true;
                    r.consistent = line.trim().endsWith("1");
                } else if (line.startsWith("DROPPED ")) {
                    try { r.dropped = Integer.parseInt(line.trim().substring(8)); }
                    catch (NumberFormatException ignore) {}
                } else if (f.length == 2 && f[0].equals("APPROXIMATE")) {
                    approximate = f[1];
                } else if (f.length == 2 && f[0].equals("LENIENT")) {
                    r.lenient.add(f[1]);
                } else if (f.length == 3 && f[0].equals("SUB")) {
                    r.subsumptions.add(new String[]{f[1], f[2]});
                } else if (f.length == 2 && f[0].equals("UNSAT")) {
                    r.unsatisfiable.add(f[1]);
                }
            }
            if (!protocolSeen) {
                throw new RuntimeException(
                        "Kobayashi-MaRust returned no classification result:\n"
                        + String.join("\n", lines));
            }
            // A forced route (ambient KM_ROUTE) publishes an approximate
            // answer only under KM_ALLOW_APPROXIMATE=1, marked by this line.
            if (approximate != null) {
                throw new RuntimeException(
                        "Kobayashi-MaRust declined a complete classification: "
                        + "the answer is approximate (" + approximate + ")");
            }
            if (r.dropped != 0) {
                throw new RuntimeException(
                        "Kobayashi-MaRust declined a complete classification: "
                        + r.dropped + " clause(s) were dropped");
            }
            return r;
        } finally {
            TempFiles.delete(tmp);
            TempFiles.delete(log);
        }
    }
}
