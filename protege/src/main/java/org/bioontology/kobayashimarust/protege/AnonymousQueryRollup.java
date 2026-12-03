package org.bioontology.kobayashimarust.protege;

import org.semanticweb.owlapi.model.*;

import java.util.*;

/**
 * Rolls the anonymous individuals of an entailment query up into class
 * expressions (the standard reduction of a conjunctive query whose
 * existential variables form a forest). Anonymous individuals in a query are
 * existentially quantified (OWL 2 direct semantics, section 2.1), so
 * {@code { p(a, _:x), C(_:x) }} is entailed exactly when
 * {@code ClassAssertion(p some C, a)} is, and a component without a named
 * individual, {@code { p(_:x, _:y) }}, exactly when
 * {@code SubClassOf(owl:Thing, owl:topObjectProperty some (p some owl:Thing))}
 * is (some element of every model has a p-successor).
 *
 * <p>Named individuals next to anonymous ones become nominal leaves
 * ({@code p some {b}}), which is exact. A component whose anonymous
 * individuals do not form a tree (a cycle, a self loop, two assertions between
 * the same pair) and axioms other than class, object- and data-property
 * assertions on an anonymous individual are not rolled up: {@link #rollUp}
 * returns {@code null} and the caller refuses the query.
 *
 * <p>W3C OWL 2 test cases somevaluesfrom2bnode, WebOnt-someValuesFrom-003,
 * WebOnt-allValuesFrom-002, WebOnt-AnnotationProperty-002.
 */
final class AnonymousQueryRollup {

    private AnonymousQueryRollup() { }

    private static final class Edge {
        final OWLObjectPropertyExpression p;
        final OWLIndividual from, to;
        Edge(OWLObjectPropertyExpression p, OWLIndividual from, OWLIndividual to) {
            this.p = p; this.from = from; this.to = to;
        }
    }

    /**
     * Axioms equivalent (as a conjunction) to {@code axioms}, which must all
     * mention an anonymous individual, without anonymous individuals; or
     * {@code null} where the query is not a forest of assertions.
     */
    static List<OWLAxiom> rollUp(Collection<? extends OWLAxiom> axioms, OWLDataFactory df) {
        Map<OWLAnonymousIndividual, List<OWLClassExpression>> types = new LinkedHashMap<>();
        Map<OWLAnonymousIndividual, List<Edge>> edges = new LinkedHashMap<>();
        List<Edge> all = new ArrayList<>();
        Map<OWLAnonymousIndividual, List<OWLClassExpression>> dataParts = new LinkedHashMap<>();
        for (OWLAxiom ax : axioms) {
            OWLAxiom a = ax.getAxiomWithoutAnnotations();
            if (a instanceof OWLClassAssertionAxiom) {
                OWLClassAssertionAxiom ca = (OWLClassAssertionAxiom) a;
                if (!ca.getIndividual().isAnonymous() || !ca.getClassExpression().getAnonymousIndividuals().isEmpty()) return null;
                types.computeIfAbsent(ca.getIndividual().asOWLAnonymousIndividual(), k -> new ArrayList<>())
                        .add(ca.getClassExpression());
            } else if (a instanceof OWLObjectPropertyAssertionAxiom) {
                OWLObjectPropertyAssertionAxiom pa = (OWLObjectPropertyAssertionAxiom) a;
                Edge e = new Edge(pa.getProperty(), pa.getSubject(), pa.getObject());
                if (e.from.equals(e.to)) return null;   // self loop: not a tree
                all.add(e);
                for (OWLIndividual end : Arrays.asList(e.from, e.to)) {
                    if (end.isAnonymous()) edges.computeIfAbsent(end.asOWLAnonymousIndividual(), k -> new ArrayList<>()).add(e);
                }
            } else if (a instanceof OWLDataPropertyAssertionAxiom) {
                OWLDataPropertyAssertionAxiom da = (OWLDataPropertyAssertionAxiom) a;
                if (!da.getSubject().isAnonymous()) return null;
                dataParts.computeIfAbsent(da.getSubject().asOWLAnonymousIndividual(), k -> new ArrayList<>())
                        .add(df.getOWLDataHasValue(da.getProperty(), da.getObject()));
            } else {
                return null;
            }
        }
        Set<OWLAnonymousIndividual> nodes = new LinkedHashSet<>();
        nodes.addAll(types.keySet());
        nodes.addAll(edges.keySet());
        nodes.addAll(dataParts.keySet());
        // Anonymous-anonymous edges must form a forest: no edge repeated between
        // a pair, no cycle (union-find over the anonymous nodes).
        Map<OWLAnonymousIndividual, OWLAnonymousIndividual> parent = new HashMap<>();
        for (OWLAnonymousIndividual n : nodes) parent.put(n, n);
        for (Edge e : all) {
            if (e.from.isAnonymous() && e.to.isAnonymous()) {
                OWLAnonymousIndividual x = find(parent, e.from.asOWLAnonymousIndividual());
                OWLAnonymousIndividual y = find(parent, e.to.asOWLAnonymousIndividual());
                if (x.equals(y)) return null;
                parent.put(x, y);
            }
        }
        Map<OWLAnonymousIndividual, List<OWLAnonymousIndividual>> components = new LinkedHashMap<>();
        for (OWLAnonymousIndividual n : nodes) components.computeIfAbsent(find(parent, n), k -> new ArrayList<>()).add(n);

        List<OWLAxiom> out = new ArrayList<>();
        for (List<OWLAnonymousIndividual> comp : components.values()) {
            // Anchor: the first edge to a named individual, if any.
            Edge anchor = null;
            for (OWLAnonymousIndividual n : comp) {
                for (Edge e : edges.getOrDefault(n, Collections.emptyList())) {
                    if (!e.from.isAnonymous() || !e.to.isAnonymous()) { anchor = e; break; }
                }
                if (anchor != null) break;
            }
            if (anchor != null) {
                boolean namedIsSubject = !anchor.from.isAnonymous();
                OWLAnonymousIndividual x = (namedIsSubject ? anchor.to : anchor.from).asOWLAnonymousIndividual();
                OWLClassExpression cx = rolled(x, anchor, types, edges, dataParts, df);
                OWLObjectPropertyExpression p = namedIsSubject ? anchor.p : anchor.p.getInverseProperty();
                OWLIndividual named = namedIsSubject ? anchor.from : anchor.to;
                out.add(df.getOWLClassAssertionAxiom(df.getOWLObjectSomeValuesFrom(p, cx), named));
            } else {
                OWLClassExpression c = rolled(comp.get(0), null, types, edges, dataParts, df);
                if (!c.isOWLThing()) {
                    out.add(df.getOWLSubClassOfAxiom(df.getOWLThing(),
                            df.getOWLObjectSomeValuesFrom(df.getOWLTopObjectProperty(), c)));
                }
            }
        }
        return out;
    }

    private static OWLAnonymousIndividual find(Map<OWLAnonymousIndividual, OWLAnonymousIndividual> parent,
                                               OWLAnonymousIndividual n) {
        while (!parent.get(n).equals(n)) n = parent.get(n);
        return n;
    }

    /** The class of {@code x} seen from edge {@code via} (null at the root). */
    private static OWLClassExpression rolled(OWLAnonymousIndividual x, Edge via,
                                             Map<OWLAnonymousIndividual, List<OWLClassExpression>> types,
                                             Map<OWLAnonymousIndividual, List<Edge>> edges,
                                             Map<OWLAnonymousIndividual, List<OWLClassExpression>> dataParts,
                                             OWLDataFactory df) {
        Set<OWLClassExpression> parts = new LinkedHashSet<>();
        parts.addAll(types.getOrDefault(x, Collections.emptyList()));
        parts.addAll(dataParts.getOrDefault(x, Collections.emptyList()));
        for (Edge e : edges.getOrDefault(x, Collections.emptyList())) {
            if (e == via) continue;
            boolean outgoing = e.from.equals(x);
            OWLIndividual other = outgoing ? e.to : e.from;
            OWLObjectPropertyExpression p = outgoing ? e.p : e.p.getInverseProperty();
            OWLClassExpression filler = other.isAnonymous()
                    ? rolled(other.asOWLAnonymousIndividual(), e, types, edges, dataParts, df)
                    : df.getOWLObjectOneOf(Collections.singleton(other));
            parts.add(df.getOWLObjectSomeValuesFrom(p, filler));
        }
        parts.remove(df.getOWLThing());
        if (parts.isEmpty()) return df.getOWLThing();
        if (parts.size() == 1) return parts.iterator().next();
        return df.getOWLObjectIntersectionOf(parts);
    }
}
