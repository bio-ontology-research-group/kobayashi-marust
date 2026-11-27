package org.bioontology.kobayashimarust.protege;

import com.google.gson.stream.JsonReader;
import com.google.gson.stream.JsonToken;
import java.io.IOException;
import java.io.StringReader;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.HashSet;
import java.util.Objects;
import java.util.Set;
import java.util.concurrent.TimeUnit;

/** Final original-source check of one candidate Boolean entailment answer.
 * Both inputs are complete Functional Syntax documents, not rewritten ontology
 * fragments. This primitive does not certify the wider OWLReasoner interface.
 */
public final class CheckedQuery {
    private CheckedQuery() { }

    /** Returns the supplied answer only after exact native acceptance.
     * A refusal, malformed response, timeout or interruption throws; none is a
     * negative entailment answer. The original strings are never reserialized.
     */
    public static boolean verify(String source, String query, boolean answer) throws Exception {
        return verify(source, query, answer, null);
    }

    /** The hook registers the final checker with its owning reasoner's cancel
     * and timeout controls. Its end callback runs before any answer can return.
     */
    public static boolean verify(String source, String query, boolean answer,
            java.util.function.Consumer<Process> onStart) throws Exception {
        Objects.requireNonNull(source, "source");
        Objects.requireNonNull(query, "query");
        String configured = System.getProperty("km.query.timeout.seconds");
        if (configured == null || configured.isEmpty()) configured = System.getenv("KM_QUERY_CHECK_BUDGET_S");
        // The property overrides the shared native environment budget. Both
        // accept finite positive fractional seconds, matching the Rust CLI.
        double seconds = configured == null || configured.isEmpty() ? 300 : Double.parseDouble(configured);
        if (!Double.isFinite(seconds) || seconds <= 0) {
            throw new IllegalArgumentException("Query check timeout must be finite and positive");
        }
        long waitNanos = Math.max(1L, (long) Math.min((double) Long.MAX_VALUE, seconds * 1_000_000_000d));
        Path original = null, request = null, output = null, errors = null;
        Process process = null;
        try {
            original = TempFiles.create("checked-query-source", ".ofn");
            request = TempFiles.create("checked-query-request", ".ofn");
            output = TempFiles.create("checked-query-answer", ".json");
            errors = TempFiles.create("checked-query-errors", ".log");
            Files.write(original, source.getBytes(StandardCharsets.UTF_8));
            Files.write(request, query.getBytes(StandardCharsets.UTF_8));
            ProcessBuilder builder = new ProcessBuilder(KMExecutable.resolve(), "check-query",
                    original.toString(), request.toString(), "--answer", Boolean.toString(answer));
            builder.environment().put("KM_QUERY_CHECK_BUDGET_S", Double.toString(seconds));
            builder.redirectOutput(output.toFile());
            builder.redirectError(errors.toFile());
            process = NativeProcessTree.start(builder);
            if (onStart != null) onStart.accept(process);
            if (!process.waitFor(waitNanos, TimeUnit.NANOSECONDS)) {
                throw new IOException("Original-source query check timed out");
            }
            if (process.exitValue() != 0) {
                throw new IOException("Original-source query check refused (exit " + process.exitValue() + ")");
            }
            validate(Files.readString(output, StandardCharsets.UTF_8), source, query, answer);
            return answer;
        } catch (InterruptedException interrupted) {
            Thread.currentThread().interrupt();
            throw interrupted;
        } finally {
            if (process != null) NativeProcessTree.terminateAndWait(process);
            TempFiles.delete(original);
            TempFiles.delete(request);
            TempFiles.delete(output);
            TempFiles.delete(errors);
            if (process != null && onStart != null) onStart.accept(null);
        }
    }

    static void validate(String response, String source, String query, boolean answer) throws IOException {
        Set<String> seen = new HashSet<>();
        try (JsonReader reader = new JsonReader(new StringReader(response))) {
            reader.setLenient(false);
            reader.beginObject();
            while (reader.hasNext()) {
                String key = reader.nextName();
                if (!seen.add(key)) throw new IOException("Duplicate query acceptance field");
                switch (key) {
                    case "format": string(reader, "owl-typed-query-publication-v1"); break;
                    case "source": string(reader, source); break;
                    case "query": string(reader, query); break;
                    case "accepted": bool(reader, true); break;
                    case "answer": bool(reader, answer); break;
                    default: throw new IOException("Unknown query acceptance field");
                }
            }
            reader.endObject();
            if (seen.size() != 5 || reader.peek() != JsonToken.END_DOCUMENT) {
                throw new IOException("Incomplete or trailing query acceptance");
            }
        } catch (IllegalStateException error) {
            throw new IOException("Malformed query acceptance", error);
        }
    }

    private static void string(JsonReader reader, String expected) throws IOException {
        if (reader.peek() != JsonToken.STRING || !expected.equals(reader.nextString())) {
            throw new IOException("Query acceptance string does not match the request");
        }
    }

    private static void bool(JsonReader reader, boolean expected) throws IOException {
        if (reader.peek() != JsonToken.BOOLEAN || reader.nextBoolean() != expected) {
            throw new IOException("Query acceptance Boolean does not match the request");
        }
    }
}
