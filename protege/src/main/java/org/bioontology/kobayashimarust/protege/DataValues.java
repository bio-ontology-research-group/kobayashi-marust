package org.bioontology.kobayashimarust.protege;

import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.vocab.OWL2Datatype;

import java.util.*;

/**
 * The candidate literals of {@code getDataPropertyValues} and the fragment in
 * which they are complete.
 *
 * <p>The plugin answers {@code getDataPropertyValues(a, p)} with the literals
 * {@code l} occurring in the ontology for which {@code a} is an instance of
 * {@code DataHasValue(p l)}. Infinitely many literals denote each value (for
 * example {@code "1"} and {@code "01"} as integers), so no reasoner lists all
 * entailed literals; the candidates are those of the ontology, and every
 * candidate whose value is entailed is returned, also when the same value is
 * written in another way.
 *
 * <p><b>When no other value can be entailed.</b> The candidates are complete
 * when every data value {@code v} that no literal of the ontology denotes is
 * never entailed as a value. That fails for data ranges with few elements:
 * {@code xsd:nonNegativeInteger} and {@code xsd:nonPositiveInteger} meet in
 * {@code 0}, a facet restriction such as {@code xsd:integer[> 4, < 6]} holds
 * one value, and {@code xsd:boolean} has two. The fragment admits only the
 * datatypes {@code rdfs:Literal}, {@code xsd:string}, {@code rdf:PlainLiteral},
 * {@code rdf:langString}, {@code xsd:integer}, {@code xsd:decimal},
 * {@code xsd:double}, {@code xsd:float}, {@code xsd:anyURI},
 * {@code xsd:dateTime}, the bounded and sign-restricted integer types
 * (as long as the intervals they cut out of the integers are unbounded,
 * covered by literals, or larger than the data restrictions can count) and {@code xsd:boolean} (only with
 * literals for both truth values) (with {@code DataOneOf}, {@code DataIntersectionOf},
 * {@code DataUnionOf} and {@code DataComplementOf} over them), no facet
 * restriction, datatype definition, rule or axiom with
 * {@code owl:topDataProperty}, and data restrictions whose numbers (plus one
 * each) sum to less than 2^30. Argument: call two values equivalent when they belong to the
 * same admitted datatypes and neither is the value of a candidate. Let
 * {@code N} be the number of candidates plus the sum of the restriction
 * numbers. Every class of this equivalence is empty or has more than
 * {@code N} elements: the admitted datatypes cut the value space into the
 * decimals that are not integers, the floats, the doubles (2^32 and 2^64
 * values, against {@code N < 2^30}), the strings, the language-tagged
 * strings, the URIs, the date-times, the rest, and intervals of integers
 * between the bounds of the integer types in use, which are checked one by
 * one ({@code integerCellsSafe}). The two booleans, and the integers of an
 * interval of at most 256 that the literals do not cover, are added to the
 * candidates (as {@code "true"^^xsd:boolean}, {@code "5"^^xsd:integer} and so
 * on), so their classes are empty. Suppose
 * {@code O ⊨ p(a, v)} for a value {@code v} of no candidate, and take a model.
 * Restrict the data values of every element to a finite set {@code K} that
 * keeps the candidates and, for every data restriction of the ontology the
 * element satisfies, as many witnesses as its number asks for: every class
 * membership and axiom is kept (sub-properties, keys, disjointness, maximum
 * cardinalities and universal restrictions only get easier with fewer values,
 * and the witnesses keep the existential and minimum restrictions and the
 * negated universal and maximum ones). For {@code a},
 * {@code K} has at most {@code N} elements, so some {@code w} equivalent to {@code v}
 * is outside {@code K}. Swapping {@code v} and {@code w} in the whole model
 * preserves every admitted datatype and fixes every candidate, so it gives a
 * model of the ontology in which {@code v} is no value of {@code a}: a
 * contradiction. Outside the fragment the query throws.
 *
 * <p>{@code rdf:langString} is not a datatype of the OWL 2 datatype map; the
 * reasoner reads it as a free datatype, an arbitrary set of data values, and
 * reports what holds under every reading. It stays admitted here: one of the
 * readings is the set of language-tagged strings, for which the argument
 * above gives a model without the value {@code v}, so {@code v} is not
 * entailed under every reading.
 */
final class DataValues {

    private DataValues() {}

    private static final Set<IRI> ADMITTED = new HashSet<>(Arrays.asList(
            OWL2Datatype.RDFS_LITERAL.getIRI(),
            OWL2Datatype.XSD_STRING.getIRI(),
            OWL2Datatype.RDF_PLAIN_LITERAL.getIRI(),
            IRI.create("http://www.w3.org/1999/02/22-rdf-syntax-ns#langString"),
            OWL2Datatype.XSD_INTEGER.getIRI(),
            OWL2Datatype.XSD_DECIMAL.getIRI(),
            OWL2Datatype.XSD_DOUBLE.getIRI(),
            OWL2Datatype.XSD_FLOAT.getIRI(),
            OWL2Datatype.XSD_ANY_URI.getIRI(),
            OWL2Datatype.XSD_DATE_TIME.getIRI(),
            OWL2Datatype.RDF_XML_LITERAL.getIRI()));

    /**
     * The integer datatypes as intervals of integers (null: unbounded). Used
     * together they cut the integers into intervals between their bounds; such
     * an interval is a class of the completeness argument, and it must be
     * unbounded, hold no value outside the literals of the ontology, or hold
     * more values outside them than the data restrictions can ask for
     * (checked in {@link #integerCellsSafe}).
     */
    private static final Map<IRI, java.math.BigInteger[]> INTEGER_TYPES = new HashMap<>();
    static {
        java.math.BigInteger two = java.math.BigInteger.valueOf(2);
        java.math.BigInteger one = java.math.BigInteger.ONE;
        interval(OWL2Datatype.XSD_NON_NEGATIVE_INTEGER, java.math.BigInteger.ZERO, null);
        interval(OWL2Datatype.XSD_POSITIVE_INTEGER, one, null);
        interval(OWL2Datatype.XSD_NON_POSITIVE_INTEGER, null, java.math.BigInteger.ZERO);
        interval(OWL2Datatype.XSD_NEGATIVE_INTEGER, null, one.negate());
        for (Object[] t : new Object[][]{{OWL2Datatype.XSD_LONG, 63}, {OWL2Datatype.XSD_INT, 31},
                {OWL2Datatype.XSD_SHORT, 15}, {OWL2Datatype.XSD_BYTE, 7}}) {
            java.math.BigInteger m = two.pow((Integer) t[1]);
            interval((OWL2Datatype) t[0], m.negate(), m.subtract(one));
        }
        for (Object[] t : new Object[][]{{OWL2Datatype.XSD_UNSIGNED_LONG, 64}, {OWL2Datatype.XSD_UNSIGNED_INT, 32},
                {OWL2Datatype.XSD_UNSIGNED_SHORT, 16}, {OWL2Datatype.XSD_UNSIGNED_BYTE, 8}}) {
            interval((OWL2Datatype) t[0], java.math.BigInteger.ZERO, two.pow((Integer) t[1]).subtract(one));
        }
    }

    private static void interval(OWL2Datatype dt, java.math.BigInteger lo, java.math.BigInteger hi) {
        INTEGER_TYPES.put(dt.getIRI(), new java.math.BigInteger[]{lo, hi});
    }

    private static final long CARDINALITY_BOUND = 1L << 30;

    /** The candidate literals and why the ontology is outside the fragment (null when inside). */
    static final class Candidates {
        final Set<OWLLiteral> literals = new LinkedHashSet<>();
        final Map<Object, OWLLiteral> byValue = new LinkedHashMap<>();
        final Map<List<Object>, Map<Object, OWLLiteral>> byIndProp = new HashMap<>();
        final Map<OWLDataProperty, Map<Object, OWLLiteral>> byProp = new HashMap<>();
        String outside;
        long cardinalities;
        final Set<IRI> integerTypes = new HashSet<>();
        boolean booleans;
        boolean hasDataOneOf;
        boolean hasRuleData;
        final Set<OWLDataProperty> hasValueProperties = new HashSet<>();
        final Set<OWLDataProperty> positiveProperties = new HashSet<>();
        final List<Double> floatCuts = new ArrayList<>();
        /** Cuts that facet restrictions on integer datatypes add (the first integer of each new interval). */
        final List<java.math.BigInteger> integerCuts = new ArrayList<>();

        boolean isPurelyAsserted(Set<OWLDataProperty> subPropertiesAndSelf) {
            if (hasRuleData) return false;
            for (OWLDataProperty q : subPropertiesAndSelf) {
                if (positiveProperties.contains(q)) return false;
            }
            return true;
        }

        Set<OWLLiteral> candidatesForProperty(Set<OWLDataProperty> subPropertiesAndSelf,
                                              Collection<OWLDataRange> statedRanges) {
            Set<OWLLiteral> out = new LinkedHashSet<>();
            for (OWLLiteral l : literals) {
                boolean outsideRange = false;
                if (statedRanges != null) {
                    for (OWLDataRange r : statedRanges) {
                        if (definitelyOutside(l, r)) {
                            outsideRange = true;
                            break;
                        }
                    }
                }
                if (outsideRange) continue;
                IRI dt = l.getDatatype().getIRI();
                boolean infiniteUnboundedType = !dt.equals(OWL2Datatype.XSD_BOOLEAN.getIRI())
                        && !integerTypes.contains(dt)
                        && !dt.equals(OWL2Datatype.XSD_INTEGER.getIRI())
                        && floatCuts.isEmpty();
                if (!hasDataOneOf && !hasRuleData
                        && subPropertiesAndSelf != null && !subPropertiesAndSelf.isEmpty()
                        && (isPurelyAsserted(subPropertiesAndSelf) || infiniteUnboundedType)) {
                    Object key = valueKey(l);
                    boolean occursOnProp = false;
                    for (OWLDataProperty q : subPropertiesAndSelf) {
                        Map<Object, OWLLiteral> mp = byProp.get(q);
                        if (mp != null && mp.containsKey(key)) {
                            occursOnProp = true;
                            break;
                        }
                    }
                    if (!occursOnProp) continue;
                }
                out.add(l);
            }
            return out;
        }

        void addLiteral(OWLLiteral l) {
            Object k = valueKey(l);
            if (!byValue.containsKey(k)) {
                byValue.put(k, l);
                literals.add(l);
            }
        }

        OWLLiteral resolve(Collection<OWLNamedIndividual> same, OWLDataProperty p, OWLLiteral canonical) {
            Object key = valueKey(canonical);
            for (OWLNamedIndividual s : same) {
                Map<Object, OWLLiteral> m = byIndProp.get(Arrays.asList(s, p));
                if (m != null && m.containsKey(key)) return m.get(key);
            }
            Map<Object, OWLLiteral> mp = byProp.get(p);
            if (mp != null && mp.containsKey(key)) return mp.get(key);
            return canonical;
        }
    }

    /** Key identifying the mathematical value of a literal in the supported datatypes. */
    static Object valueKey(OWLLiteral l) {
        IRI dt = l.getDatatype().getIRI();
        if (INTEGER_TYPES.containsKey(dt)
                || dt.equals(OWL2Datatype.XSD_INTEGER.getIRI())
                || dt.equals(OWL2Datatype.XSD_DECIMAL.getIRI())) {
            try {
                java.math.BigDecimal bd = new java.math.BigDecimal(l.getLiteral().trim().replaceFirst("^\\+", ""));
                java.math.BigDecimal stripped = bd.signum() == 0 ? java.math.BigDecimal.ZERO : bd.stripTrailingZeros();
                return "num:" + stripped.toPlainString();
            } catch (NumberFormatException ignored) {
                return l;
            }
        }
        if (dt.equals(OWL2Datatype.XSD_BOOLEAN.getIRI())) {
            String t = l.getLiteral().trim();
            if (t.equals("true") || t.equals("1")) return "bool:true";
            if (t.equals("false") || t.equals("0")) return "bool:false";
        }
        if ((dt.equals(OWL2Datatype.XSD_STRING.getIRI()) || dt.equals(OWL2Datatype.RDF_PLAIN_LITERAL.getIRI()))
                && !l.hasLang()) {
            return "str:" + l.getLiteral();
        }
        return l;
    }

    static Candidates collect(OWLOntology snapshot, OWLDataFactory df) {
        Candidates out = new Candidates();
        Map<IRI, OWLDataRange> defs = new HashMap<>();
        for (OWLAxiom axiom : snapshot.getLogicalAxioms()) {
            if (axiom instanceof OWLDatatypeDefinitionAxiom) {
                OWLDatatypeDefinitionAxiom dtd = (OWLDatatypeDefinitionAxiom) axiom;
                IRI dtIri = dtd.getDatatype().getIRI();
                if (OWL2Datatype.isBuiltIn(dtIri) || defs.put(dtIri, dtd.getDataRange()) != null) {
                    out.outside = "a datatype definition";
                }
            }
        }
        for (OWLAxiom axiom : snapshot.getLogicalAxioms()) {
            for (OWLDataProperty p : axiom.getDataPropertiesInSignature()) {
                // The universal data property relates every element to every value,
                // which the restriction to finitely many values below would break.
                if (p.isOWLTopDataProperty()) out.outside = "owl:topDataProperty in an axiom";
            }
            if (axiom instanceof SWRLRule) {
                SWRLRule rule = (SWRLRule) axiom;
                if (ruleTouchesData(rule.getBody()) || ruleTouchesData(rule.getHead())) {
                    out.outside = "a rule";
                    out.hasRuleData = true;
                }
            } else if (axiom instanceof OWLDatatypeDefinitionAxiom) {
                range(((OWLDatatypeDefinitionAxiom) axiom).getDataRange(), out, defs, 0);
            } else if (axiom instanceof OWLDataPropertyAssertionAxiom) {
                OWLDataPropertyAssertionAxiom dpa = (OWLDataPropertyAssertionAxiom) axiom;
                OWLLiteral lit = dpa.getObject();
                out.addLiteral(lit);
                Object key = valueKey(lit);
                OWLDataProperty dp = dpa.getProperty().asOWLDataProperty();
                out.byProp.computeIfAbsent(dp, k -> new LinkedHashMap<>()).putIfAbsent(key, lit);
                if (dpa.getSubject().isNamed()) {
                    out.byIndProp.computeIfAbsent(Arrays.asList(dpa.getSubject().asOWLNamedIndividual(), dp),
                            k -> new LinkedHashMap<>()).putIfAbsent(key, lit);
                }
            } else if (axiom instanceof OWLNegativeDataPropertyAssertionAxiom) {
                out.addLiteral(((OWLNegativeDataPropertyAssertionAxiom) axiom).getObject());
            } else if (axiom instanceof OWLDataPropertyRangeAxiom) {
                range(((OWLDataPropertyRangeAxiom) axiom).getRange(), out, defs, 0);
            } else if (axiom instanceof OWLHasKeyAxiom) {
                for (OWLDataPropertyExpression dpe : ((OWLHasKeyAxiom) axiom).getDataPropertyExpressions()) {
                    if (!dpe.isAnonymous()) {
                        out.hasValueProperties.add(dpe.asOWLDataProperty());
                        out.positiveProperties.add(dpe.asOWLDataProperty());
                    }
                }
            }
            for (OWLClassExpression ce : axiom.getNestedClassExpressions()) {
                if (ce instanceof OWLDataHasValue) {
                    OWLDataHasValue dhv = (OWLDataHasValue) ce;
                    OWLLiteral lit = dhv.getFiller();
                    out.addLiteral(lit);
                    if (!dhv.getProperty().isAnonymous()) {
                        OWLDataProperty dp = dhv.getProperty().asOWLDataProperty();
                        out.hasValueProperties.add(dp);
                        out.positiveProperties.add(dp);
                        out.byProp.computeIfAbsent(dp, k -> new LinkedHashMap<>())
                                .putIfAbsent(valueKey(lit), lit);
                    }
                } else if (ce instanceof OWLDataSomeValuesFrom) {
                    OWLDataSomeValuesFrom dsv = (OWLDataSomeValuesFrom) ce;
                    if (!dsv.getProperty().isAnonymous()) {
                        out.positiveProperties.add(dsv.getProperty().asOWLDataProperty());
                    }
                    range(dsv.getFiller(), out, defs, 0);
                    out.cardinalities += 1;
                } else if (ce instanceof OWLDataAllValuesFrom) {
                    range(((OWLDataAllValuesFrom) ce).getFiller(), out, defs, 0);
                    out.cardinalities += 1; // a witness of the negation
                } else if (ce instanceof OWLDataCardinalityRestriction) {
                    OWLDataCardinalityRestriction r = (OWLDataCardinalityRestriction) ce;
                    if ((ce instanceof OWLDataMinCardinality || ce instanceof OWLDataExactCardinality)
                            && r.getCardinality() > 0 && !r.getProperty().isAnonymous()) {
                        out.positiveProperties.add(r.getProperty().asOWLDataProperty());
                    }
                    range(r.getFiller(), out, defs, 0);
                    out.cardinalities += r.getCardinality() + 1L;
                }
            }
        }
        // xsd:boolean has two values: both become candidates, so no unwritten
        // boolean value is left.
        if (out.booleans) {
            if (!denotesBoolean(out.literals, true)) out.addLiteral(df.getOWLLiteral(true));
            if (!denotesBoolean(out.literals, false)) out.addLiteral(df.getOWLLiteral(false));
        }
        if (out.outside == null && !integerCellsSafe(out, df)) {
            out.outside = "the integer datatypes " + out.integerTypes
                    + " cut out a small set of integers that no literal of the ontology covers";
        }
        if (out.outside == null && !floatCellsSafe(out)) {
            out.outside = "a floating-point facet restriction cuts out a small interval";
        }
        if (out.outside == null && out.cardinalities + out.literals.size() >= CARDINALITY_BOUND) {
            out.outside = "data cardinalities too large for the completeness argument";
        }
        return out;
    }

    private static boolean ruleTouchesData(Collection<SWRLAtom> atoms) {
        for (SWRLAtom atom : atoms) {
            if (atom instanceof SWRLDataPropertyAtom
                    || atom instanceof SWRLDataRangeAtom
                    || atom instanceof SWRLBuiltInAtom) {
                return true;
            }
            for (SWRLArgument arg : atom.getAllArguments()) {
                if (arg instanceof SWRLLiteralArgument) return true;
            }
        }
        return false;
    }

    private static boolean denotesBoolean(Set<OWLLiteral> literals, boolean value) {
        for (OWLLiteral l : literals) {
            if (!l.getDatatype().getIRI().equals(OWL2Datatype.XSD_BOOLEAN.getIRI())) continue;
            String t = l.getLiteral().trim();
            if (value ? (t.equals("true") || t.equals("1")) : (t.equals("false") || t.equals("0"))) return true;
        }
        return false;
    }

    /** The integer values of the candidate literals (integer types and integral decimals). */
    private static Set<java.math.BigInteger> integerValues(Set<OWLLiteral> literals) {
        Set<java.math.BigInteger> out = new HashSet<>();
        for (OWLLiteral l : literals) {
            String dt = l.getDatatype().getIRI().toString();
            boolean numeric = INTEGER_TYPES.containsKey(l.getDatatype().getIRI())
                    || dt.equals(OWL2Datatype.XSD_INTEGER.getIRI().toString())
                    || dt.equals(OWL2Datatype.XSD_DECIMAL.getIRI().toString());
            if (!numeric) continue;
            try {
                java.math.BigDecimal v = new java.math.BigDecimal(l.getLiteral().trim().replaceFirst("^\\+", ""));
                if (v.signum() == 0 || v.stripTrailingZeros().scale() <= 0) out.add(v.toBigIntegerExact());
            } catch (NumberFormatException | ArithmeticException ignored) {
                // not an integral numeral
            }
        }
        return out;
    }

    /**
     * Every interval between consecutive bounds of the integer types in use is
     * unbounded, or all its values are candidate values, or it keeps more than
     * the bound of the completeness argument outside the candidates.
     */
    /** Intervals of at most this many integers are covered by adding their values as candidates. */
    private static final int ENUMERATED_CELL = 256;

    private static boolean integerCellsSafe(Candidates out, OWLDataFactory df) {
        if (out.integerTypes.isEmpty() && out.integerCuts.isEmpty()) return true;
        TreeSet<java.math.BigInteger> cuts = new TreeSet<>(out.integerCuts);
        for (IRI t : out.integerTypes) {
            java.math.BigInteger[] b = INTEGER_TYPES.get(t);
            if (b[0] != null) cuts.add(b[0]);
            if (b[1] != null) cuts.add(b[1].add(java.math.BigInteger.ONE));
        }
        Set<java.math.BigInteger> values = integerValues(out.literals);
        // Enumerated cells add at most ENUMERATED_CELL candidates per interval.
        java.math.BigInteger need = java.math.BigInteger.valueOf(out.cardinalities + out.literals.size()
                + (long) ENUMERATED_CELL * (cuts.size() + 1) + 1);
        java.math.BigInteger previous = null;
        for (java.math.BigInteger cut : cuts) {
            if (previous != null) {
                // the interval [previous, cut - 1]
                java.math.BigInteger size = cut.subtract(previous);
                java.math.BigInteger covered = java.math.BigInteger.ZERO;
                for (java.math.BigInteger v : values) {
                    if (v.compareTo(previous) >= 0 && v.compareTo(cut) < 0) covered = covered.add(java.math.BigInteger.ONE);
                }
                java.math.BigInteger left = size.subtract(covered);
                if (left.signum() > 0 && left.compareTo(need) <= 0) {
                    if (size.compareTo(java.math.BigInteger.valueOf(ENUMERATED_CELL)) > 0) return false;
                    // A small interval: every value in it becomes a candidate.
                    for (java.math.BigInteger v = previous; v.compareTo(cut) < 0; v = v.add(java.math.BigInteger.ONE)) {
                        if (!values.contains(v)) {
                            out.addLiteral(df.getOWLLiteral(v.toString(), OWL2Datatype.XSD_INTEGER));
                        }
                    }
                }
            }
            previous = cut;
        }
        return true;
    }

    /**
     * The first integer of the interval that an integer bound opens or the
     * first integer after the interval it closes: {@code >= v} and {@code < v}
     * cut at {@code v}, {@code > v} and {@code <= v} at {@code v + 1}. Null
     * for another facet or a bound that is not an integral numeral.
     */
    private static java.math.BigInteger integerCut(OWLFacetRestriction f) {
        org.semanticweb.owlapi.vocab.OWLFacet facet = f.getFacet();
        java.math.BigInteger v;
        try {
            java.math.BigDecimal d = new java.math.BigDecimal(f.getFacetValue().getLiteral().trim().replaceFirst("^\\+", ""));
            v = d.signum() == 0 ? java.math.BigInteger.ZERO : d.toBigIntegerExact();
        } catch (NumberFormatException | ArithmeticException e) {
            return null;
        }
        if (facet == org.semanticweb.owlapi.vocab.OWLFacet.MIN_INCLUSIVE
                || facet == org.semanticweb.owlapi.vocab.OWLFacet.MAX_EXCLUSIVE) {
            return v;
        }
        if (facet == org.semanticweb.owlapi.vocab.OWLFacet.MIN_EXCLUSIVE
                || facet == org.semanticweb.owlapi.vocab.OWLFacet.MAX_INCLUSIVE) {
            return v.add(java.math.BigInteger.ONE);
        }
        return null;
    }

    private static boolean floatCellsSafe(Candidates out) {
        if (out.floatCuts.isEmpty()) return true;
        TreeSet<Double> sorted = new TreeSet<>(out.floatCuts);
        Double prev = null;
        for (Double d : sorted) {
            if (prev != null && (d - prev) < 1e-3) {
                return false;
            }
            prev = d;
        }
        return true;
    }

    private static void range(OWLDataRange range, Candidates out, Map<IRI, OWLDataRange> defs, int depth) {
        if (depth > 32) {
            out.outside = "a cyclic datatype definition";
            return;
        }
        if (range instanceof OWLDatatype) {
            OWLDatatype dt = (OWLDatatype) range;
            if (defs.containsKey(dt.getIRI())) {
                range(defs.get(dt.getIRI()), out, defs, depth + 1);
            } else if (INTEGER_TYPES.containsKey(dt.getIRI())) {
                out.integerTypes.add(dt.getIRI());
            } else if (dt.getIRI().equals(OWL2Datatype.XSD_BOOLEAN.getIRI())) {
                out.booleans = true;
            } else if (!ADMITTED.contains(dt.getIRI())) {
                out.outside = "the datatype " + dt.getIRI();
            }
        } else if (range instanceof OWLDataOneOf) {
            out.hasDataOneOf = true;
            for (OWLLiteral l : ((OWLDataOneOf) range).getValues()) out.addLiteral(l);
        } else if (range instanceof OWLDataIntersectionOf) {
            for (OWLDataRange r : ((OWLDataIntersectionOf) range).getOperands()) range(r, out, defs, depth + 1);
        } else if (range instanceof OWLDataUnionOf) {
            for (OWLDataRange r : ((OWLDataUnionOf) range).getOperands()) range(r, out, defs, depth + 1);
        } else if (range instanceof OWLDataComplementOf) {
            range(((OWLDataComplementOf) range).getDataRange(), out, defs, depth + 1);
        } else if (range instanceof OWLDatatypeRestriction) {
            OWLDatatypeRestriction r = (OWLDatatypeRestriction) range;
            IRI base = r.getDatatype().getIRI();
            boolean denseFloat = base.equals(OWL2Datatype.XSD_DOUBLE.getIRI())
                    || base.equals(OWL2Datatype.XSD_FLOAT.getIRI())
                    || base.equals(OWL2Datatype.XSD_DECIMAL.getIRI());
            boolean integral = INTEGER_TYPES.containsKey(base) || base.equals(OWL2Datatype.XSD_INTEGER.getIRI());
            if (integral) {
                // Bounds on an integer datatype cut the integers into intervals,
                // as the bounds of the integer types themselves do: the
                // interval checks of integerCellsSafe then decide whether the
                // candidates cover every value an entailment could force
                // (PARITY4: xsd:int ranges on ore_ont_2548, 13700, 9662).
                if (INTEGER_TYPES.containsKey(base)) out.integerTypes.add(base);
                boolean intOk = true;
                for (OWLFacetRestriction f : r.getFacetRestrictions()) {
                    out.addLiteral(f.getFacetValue());
                    java.math.BigInteger cut = integerCut(f);
                    if (cut == null) intOk = false;
                    else out.integerCuts.add(cut);
                }
                if (!intOk) out.outside = "the data range " + range;
                return;
            }
            boolean ok = denseFloat;
            for (OWLFacetRestriction f : r.getFacetRestrictions()) {
                out.addLiteral(f.getFacetValue());
                org.semanticweb.owlapi.vocab.OWLFacet facet = f.getFacet();
                if (facet != org.semanticweb.owlapi.vocab.OWLFacet.MIN_INCLUSIVE
                        && facet != org.semanticweb.owlapi.vocab.OWLFacet.MAX_INCLUSIVE
                        && facet != org.semanticweb.owlapi.vocab.OWLFacet.MIN_EXCLUSIVE
                        && facet != org.semanticweb.owlapi.vocab.OWLFacet.MAX_EXCLUSIVE) {
                    ok = false;
                } else if (denseFloat) {
                    try {
                        double val = Double.parseDouble(f.getFacetValue().getLiteral().trim());
                        if (Double.isFinite(val)) out.floatCuts.add(val);
                        else ok = false;
                    } catch (NumberFormatException e) {
                        ok = false;
                    }
                }
            }
            if (!ok) {
                out.outside = "the data range " + range;
            }
        } else {
            out.outside = "the data range " + range;
        }
    }

    // rdf:langString is not here: it is not a datatype of the OWL 2 datatype
    // map, so the reasoner reads it as a free datatype (any set of data
    // values) or rejects it. No value is known to lie outside it (issue #15).
    private static final Set<IRI> STRING_DATATYPES = new HashSet<>(Arrays.asList(
            OWL2Datatype.XSD_STRING.getIRI(),
            OWL2Datatype.RDF_PLAIN_LITERAL.getIRI(),
            OWL2Datatype.XSD_NORMALIZED_STRING.getIRI(),
            OWL2Datatype.XSD_TOKEN.getIRI(),
            OWL2Datatype.XSD_LANGUAGE.getIRI(),
            OWL2Datatype.XSD_NAME.getIRI(),
            OWL2Datatype.XSD_NCNAME.getIRI(),
            OWL2Datatype.XSD_NMTOKEN.getIRI()));

    private static final Set<IRI> NON_STRING_BUILTINS = new HashSet<>(Arrays.asList(
            OWL2Datatype.OWL_REAL.getIRI(),
            OWL2Datatype.OWL_RATIONAL.getIRI(),
            OWL2Datatype.XSD_DECIMAL.getIRI(),
            OWL2Datatype.XSD_INTEGER.getIRI(),
            OWL2Datatype.XSD_DOUBLE.getIRI(),
            OWL2Datatype.XSD_FLOAT.getIRI(),
            OWL2Datatype.XSD_BOOLEAN.getIRI(),
            OWL2Datatype.XSD_ANY_URI.getIRI(),
            OWL2Datatype.XSD_DATE_TIME.getIRI(),
            OWL2Datatype.XSD_DATE_TIME_STAMP.getIRI(),
            OWL2Datatype.XSD_HEX_BINARY.getIRI(),
            OWL2Datatype.XSD_BASE_64_BINARY.getIRI(),
            OWL2Datatype.RDF_XML_LITERAL.getIRI()));

    /**
     * A literal whose value is disjoint from the value space of {@code range},
     * or null when {@code range} is not a built-in datatype with a known disjoint witness.
     */
    static OWLLiteral witnessOutside(OWLDataRange range, OWLDataFactory df) {
        if (!(range instanceof OWLDatatype)) return null;
        IRI iri = ((OWLDatatype) range).getIRI();
        if (STRING_DATATYPES.contains(iri)) {
            return df.getOWLLiteral("1", OWL2Datatype.XSD_POSITIVE_INTEGER);
        }
        if (NON_STRING_BUILTINS.contains(iri) || INTEGER_TYPES.containsKey(iri)) {
            return df.getOWLLiteral("a", OWL2Datatype.XSD_STRING);
        }
        return null;
    }

    /** Whether {@code lit} is a well-typed literal whose value is guaranteed outside {@code range}. */
    static boolean definitelyOutside(OWLLiteral lit, OWLDataRange range) {
        if (!(range instanceof OWLDatatype)) return false;
        IRI rIri = ((OWLDatatype) range).getIRI();
        IRI lIri = lit.getDatatype().getIRI();
        boolean litString = lIri.equals(OWL2Datatype.XSD_STRING.getIRI())
                || lIri.equals(OWL2Datatype.RDF_PLAIN_LITERAL.getIRI());
        boolean litInt = INTEGER_TYPES.containsKey(lIri) || lIri.equals(OWL2Datatype.XSD_INTEGER.getIRI());
        if (STRING_DATATYPES.contains(rIri) && litInt) {
            try {
                new java.math.BigInteger(lit.getLiteral().trim().replaceFirst("^\\+", ""));
                return true;
            } catch (NumberFormatException ignored) {
                return false;
            }
        }
        if ((NON_STRING_BUILTINS.contains(rIri) || INTEGER_TYPES.containsKey(rIri)) && litString) {
            return true;
        }
        // OWL 2 keeps the value spaces of owl:real (with xsd:decimal and the
        // integer types), xsd:double and xsd:float pairwise disjoint.
        int litSpace = numericSpace(lIri);
        int rangeSpace = numericSpace(rIri);
        return litSpace != 0 && rangeSpace != 0 && litSpace != rangeSpace;
    }

    /** 1 for owl:real and its subtypes, 2 for xsd:double, 3 for xsd:float, 0 otherwise. */
    private static int numericSpace(IRI dt) {
        if (INTEGER_TYPES.containsKey(dt)
                || dt.equals(OWL2Datatype.XSD_INTEGER.getIRI())
                || dt.equals(OWL2Datatype.XSD_DECIMAL.getIRI())
                || dt.equals(OWL2Datatype.OWL_REAL.getIRI())
                || dt.equals(OWL2Datatype.OWL_RATIONAL.getIRI())) {
            return 1;
        }
        if (dt.equals(OWL2Datatype.XSD_DOUBLE.getIRI())) return 2;
        if (dt.equals(OWL2Datatype.XSD_FLOAT.getIRI())) return 3;
        return 0;
    }
}
