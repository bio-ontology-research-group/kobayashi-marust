package org.bioontology.kobayashimarust.protege;

import java.io.IOException;
import java.io.UncheckedIOException;
import java.io.Writer;
import java.util.*;
import org.semanticweb.owlapi.formats.FunctionalSyntaxDocumentFormat;
import org.semanticweb.owlapi.functional.renderer.FunctionalSyntaxObjectRenderer;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.model.parameters.Imports;
import org.semanticweb.owlapi.util.DefaultPrefixManager;

/**
 * The text KM reads, written in one pass over the axioms.
 *
 * <p>The OWL API renderer groups its output by entity: it sorts the signature,
 * looks up and sorts the axioms of every entity, finds each entity's label for
 * a comment line and keeps a set of the axioms already written. On large
 * ontologies that grouping, not the text, is most of its time (5.8 of 6 s on
 * ore_ont_1886, 27 s on ore_ont_8486). KM reads neither comments nor axiom
 * order, so this renderer keeps the OWL API's text of every axiom, entity and
 * literal (the inherited visit methods write it) and drops only the grouping,
 * the comments and the banners:
 *
 * <ul>
 *   <li>the same header ({@code Ontology(<iri> <version>}, imports and
 *       ontology annotations), with full IRIs and no prefixes;</li>
 *   <li>the declarations the OWL API adds for undeclared entities (same rule:
 *       not built in, not illegally punned, not declared in the imports
 *       closure);</li>
 *   <li>every axiom of the ontology once, one per line.</li>
 * </ul>
 *
 * <p>The body lines (added declarations and axioms) come in a canonical
 * order, by the OWL API's hash code of each axiom and then by its order, so
 * equal axiom sets give equal text whatever the ontology object's iteration
 * order (a copy of an ontology renders as the original does). Sorting the hash
 * codes costs a small part of what sorting the OWL objects costs.
 *
 * <p>So the output has the same axioms, one per line, as the OWL API's
 * functional syntax of the ontology; only their order and the comment lines
 * differ.
 */
class FastFunctionalRenderer extends FunctionalSyntaxObjectRenderer {
    /** Unsynchronised append-only buffer; {@link #length()} gives offsets for axiom spans. */
    static final class Sink extends Writer {
        private final StringBuilder out;
        Sink(int capacity) { out = new StringBuilder(Math.max(16, capacity)); }
        @Override public void write(char[] buf, int off, int len) { out.append(buf, off, len); }
        @Override public void write(String s) { out.append(s); }
        @Override public void write(String s, int off, int len) { out.append(s, off, off + len); }
        @Override public void write(int c) { out.append((char) c); }
        @Override public Writer append(CharSequence s) { out.append(s); return this; }
        @Override public Writer append(char c) { out.append(c); return this; }
        @Override public void flush() {}
        @Override public void close() {}
        int length() { return out.length(); }
        @Override public String toString() { return out.toString(); }
    }

    /** Where the finished text goes when it is not kept in {@link #sink}. */
    private final Writer target;
    private final Sink sink;
    /** The ontology's signature (imports excluded) when the caller already has it. */
    private Set<OWLEntity> knownSignature;
    FastFunctionalRenderer(OWLOntology ontology) {
        this(ontology, new Sink(estimate(ontology)), null);
    }

    /** Render to {@code target}, which receives the whole text at the end of the visit. */
    FastFunctionalRenderer(OWLOntology ontology, Writer target) {
        this(ontology, new Sink(estimate(ontology)), target);
    }

    private FastFunctionalRenderer(OWLOntology ontology, Sink sink, Writer target) {
        super(ontology, new FunctionalSyntaxDocumentFormat(), sink);
        this.sink = sink;
        this.target = target;
        DefaultPrefixManager prefixes = new DefaultPrefixManager();
        prefixes.clear();
        // The native answer preserves source spellings. Full IRIs keep the
        // Java result contract independent of the ontology's namespace.
        setPrefixManager(prefixes);
    }

    /** About 120 characters per axiom, at most 64 Mi characters up front: fewer regrowth copies. */
    private static int estimate(OWLOntology ontology) {
        long guess = 1024L + 120L * ontology.getAxiomCount();
        return (int) Math.min(guess, 64L * 1024 * 1024);
    }

    Sink sink() { return sink; }

    String text() { return sink.toString(); }

    /** Use {@code signature}, which must equal the ontology's own signature, instead of asking for it again. */
    FastFunctionalRenderer withSignature(Set<OWLEntity> signature) {
        this.knownSignature = signature;
        return this;
    }

    /** Render {@code ontology} (no prefixes, full IRIs) and return the text. */
    static String render(OWLOntology ontology) {
        FastFunctionalRenderer renderer = new FastFunctionalRenderer(ontology);
        ontology.accept(renderer);
        return renderer.text();
    }

    // OWL API 5 streams the axioms of an ontology without copying them into a
    // new set (getAxioms does); OWL API 4 has only the copying call.
    private static final java.lang.reflect.Method AXIOMS_STREAM = streamMethod();

    private static java.lang.reflect.Method streamMethod() {
        try {
            return OWLOntology.class.getMethod("axioms", Imports.class);
        } catch (NoSuchMethodException | SecurityException oldApi) {
            return null;
        }
    }

    /** Every axiom of {@code ontology} once, without a copy where the OWL API allows. */
    @SuppressWarnings("unchecked")
    static void forEachAxiom(OWLOntology ontology, Imports imports,
                             java.util.function.Consumer<? super OWLAxiom> action) {
        if (AXIOMS_STREAM != null) {
            try {
                ((java.util.stream.Stream<OWLAxiom>) AXIOMS_STREAM.invoke(ontology, imports)).forEach(action);
                return;
            } catch (IllegalAccessException | java.lang.reflect.InvocationTargetException e) {
                Throwable cause = e.getCause();
                if (cause instanceof RuntimeException) throw (RuntimeException) cause;
                if (cause instanceof Error) throw (Error) cause;
                throw new IllegalStateException(e);
            }
        }
        for (OWLAxiom axiom : ontology.getAxioms(imports)) action.accept(axiom);
    }

    /** A fresh mutable set of the axioms of {@code ontology}, sized up front. */
    static Set<OWLAxiom> axiomSet(OWLOntology ontology, Imports imports) {
        Set<OWLAxiom> axioms = new HashSet<>(Math.max(16, (int) (ontology.getAxiomCount(imports) / 0.75f) + 1));
        forEachAxiom(ontology, imports, axioms::add);
        return axioms;
    }

    @Override
    public void visit(OWLOntology ontology) {
        writePrefixes();
        sink.write("\n\nOntology(");
        OWLOntologyID id = ontology.getOntologyID();
        if (!ontology.isAnonymous()) {
            writeFull(id.getOntologyIRI().get());
            if (id.getVersionIRI().isPresent()) {
                sink.write("\n");
                writeFull(id.getVersionIRI().get());
            }
            sink.write("\n");
        }
        List<OWLImportsDeclaration> imports = new ArrayList<>(ontology.getImportsDeclarations());
        Collections.sort(imports);
        for (OWLImportsDeclaration declaration : imports) {
            sink.write("Import(");
            writeFull(declaration.getIRI());
            sink.write(")\n");
        }
        List<OWLAnnotation> annotations = new ArrayList<>(ontology.getAnnotations());
        Collections.sort(annotations);
        for (OWLAnnotation annotation : annotations) {
            annotation.accept(this);
            writeReturn();
        }
        sink.write("\n");
        List<OWLAxiom> body = new ArrayList<>(ontology.getAxiomCount() + 16);
        addMissingDeclarations(ontology, body);
        forEachAxiom(ontology, Imports.EXCLUDED, body::add);
        for (OWLAxiom axiom : canonicalOrder(body)) bodyLine(axiom);
        sink.write(")");
        if (target != null) {
            try {
                // StringBuilder is a CharSequence: no copy into a String first.
                target.append(sink.out);
                target.flush();
            } catch (IOException e) {
                throw new UncheckedIOException(e);
            }
        }
    }

    private void bodyLine(OWLObject object) {
        object.accept(this);
        writeReturn();
    }

    private void writeFull(IRI iri) {
        sink.write("<");
        sink.write(iri.toString());
        sink.write(">");
    }

    /** The OWL API renderer's added declarations (writeDeclarations with addMissingDeclarations). */
    private void addMissingDeclarations(OWLOntology ontology, List<OWLAxiom> body) {
        Set<OWLEntity> signature = knownSignature != null ? knownSignature : ontology.getSignature();
        Collection<IRI> illegal = illegalPunnings(signature, ontology.getPunnedIRIs(Imports.INCLUDED));
        OWLDataFactory df = ontology.getOWLOntologyManager().getOWLDataFactory();
        for (OWLEntity entity : signature) {
            if (entity.isBuiltIn() || illegal.contains(entity.getIRI())) continue;
            if (!ontology.getDeclarationAxioms(entity).isEmpty()) continue;
            if (ontology.isDeclared(entity, Imports.INCLUDED)) continue;
            body.add(df.getOWLDeclarationAxiom(entity));
        }
    }

    /**
     * The body in canonical order: by hash code (OWL API hash codes are
     * computed from the object's content, so equal axioms in two ontology
     * objects have equal codes), ties by the OWL API's order. Sorting the
     * numbers costs little; only ties, which are rare, compare objects.
     */
    private static List<OWLAxiom> canonicalOrder(List<OWLAxiom> body) {
        int n = body.size();
        long[] keys = new long[n];
        for (int i = 0; i < n; i++) keys[i] = ((long) body.get(i).hashCode() << 32) | i;
        Arrays.sort(keys);
        List<OWLAxiom> ordered = new ArrayList<>(n);
        for (int a = 0; a < n; ) {
            int b = a + 1;
            while (b < n && (keys[b] >> 32) == (keys[a] >> 32)) b++;
            if (b - a == 1) {
                ordered.add(body.get((int) keys[a]));
            } else {
                List<OWLAxiom> run = new ArrayList<>(b - a);
                for (int k = a; k < b; k++) run.add(body.get((int) keys[k]));
                Collections.sort(run);
                ordered.addAll(run);
            }
            a = b;
        }
        return ordered;
    }

    /** OWLDocumentFormat.determineIllegalPunnings, same in OWL API 4 and 5. */
    static Collection<IRI> illegalPunnings(Collection<OWLEntity> signature, Collection<IRI> punned) {
        if (punned.isEmpty()) return Collections.emptySet();
        Map<IRI, Set<EntityType<?>>> puns = new HashMap<>();
        for (OWLEntity e : signature) {
            if (!e.isOWLNamedIndividual() && punned.contains(e.getIRI()))
                puns.computeIfAbsent(e.getIRI(), x -> new HashSet<>()).add(e.getEntityType());
        }
        Set<IRI> illegal = new HashSet<>();
        for (Map.Entry<IRI, Set<EntityType<?>>> entry : puns.entrySet()) {
            Set<EntityType<?>> p = entry.getValue();
            boolean object = p.contains(EntityType.OBJECT_PROPERTY);
            boolean data = p.contains(EntityType.DATA_PROPERTY);
            boolean annotation = p.contains(EntityType.ANNOTATION_PROPERTY);
            if (object && annotation || data && annotation || data && object
                    || p.contains(EntityType.DATATYPE) && p.contains(EntityType.CLASS))
                illegal.add(entry.getKey());
        }
        return illegal;
    }
}
