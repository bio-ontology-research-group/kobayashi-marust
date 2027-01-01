//! Exact source rewrite of datatypes outside the OWL 2 datatype map, for the
//! reading `--unknown-datatypes=free` gives them (`conformance`): such a
//! datatype denotes an arbitrary set of data values, and a literal of it one
//! fixed data value about which nothing else is known.
//!
//! Ranges. Let `D` be such a datatype. Where every occurrence of `D` as a data
//! range is in a position in which a larger `D` makes the ontology weaker (a
//! property range, the filler of a data restriction on the superclass side,
//! ...), the ontology with `D` read as all data values is the weakest of the
//! ontologies over all readings of `D`, and it is one of them. Its
//! consequences are therefore exactly the consequences that hold under every
//! reading, and `D` is replaced by `rdfs:Literal`. A `D` with any other
//! occurrence is left alone.
//!
//! Values. Under `--unknown-datatypes=free`, a literal `L = "l"^^D` of an
//! unknown datatype `D` (or `rdfs:Literal`, which has no lexical-to-value
//! mapping and carries the same W7 opaque-value semantics; matched by
//! prefix-resolved datatype IRI) denotes one fixed data value in `Delta_D`
//! (not required to lie in `D`, and allowed to equal any other value).
//! Replacing `DataPropertyAssertion(p a L)` with
//! `ClassAssertion(DataSomeValuesFrom(p rdfs:Literal) a)` and removing
//! `NegativeDataPropertyAssertion(p a L)` (preserving `Declaration(NamedIndividual(a))`
//! if `a` is an undeclared named individual) is gated to cases where it is
//! provably model-conservative (never losing clashes or entailments):
//!   (0) No `HasKey`, no `DLSafeRule` reading/writing data values, no
//!       occurrence of `L` outside top-level assertions, and no negative
//!       assertion of `L` on `owl:topDataProperty` or a super-property of it.
//!   (A) Single-occurrence `L`: a model of the rewritten ontology already has a
//!       `p`-value `v` for `a` (positive) or a non-value `v` outside the finite
//!       set `p^I(a)` (negative); setting `L^J = v` satisfies `O` without
//!       changing any property or class extension.
//!   (B) Pure-negative `L`: setting `L^J` outside the finite union of `p^I(a)`
//!       over its assertions satisfies all of them with no extension changes.
//!   (C) Shared-positive non-functional `L`: let `S(L)` be the upward closure of
//!       `L`'s positive properties under `SubDataPropertyOf` and
//!       `EquivalentDataProperties`. When no `q in S(L)` occurs in a negative
//!       assertion of `L`, `owl:topDataProperty`/`owl:bottomDataProperty`, a
//!       non-vacuous `DisjointDataProperties`, `FunctionalDataProperty`,
//!       `DataHasValue`, or an n-ary restriction, and there is a common
//!       infinite OWL 2 datatype `T` such that on every `q in S(L)`:
//!       (i) `T` lies inside every `DataPropertyRange` / weakening
//!           `DataAllValuesFrom` on `q`,
//!       (ii) `T` is provably disjoint from the filler of every counting
//!            restriction (`DataMaxCardinality`, `DataExactCardinality`,
//!            `DataMinCardinality(>=2)`) and every non-weakening
//!            `DataSomeValuesFrom` / `DataMinCardinality(1)` on `q` (excluding
//!            unqualified or `rdfs:Literal`-qualified counting), and
//!       (iii) for every weakening `DataSomeValuesFrom` / `DataMinCardinality(1)`
//!             on `q`, `T` either lies inside its usable core or is provably
//!             disjoint from its filler,
//!       then picking one fresh `v* in T` (distinct from all finitely many
//!       literals and negative-assertion sets) and adding `(a_i, v*)` to every
//!       `q in S(L)` satisfies `O` without altering any class extension or count.
//!   (D) Pure-free functional collapse: when the bipartite RBox+literal
//!       component `B` of `L` contains no `other_uses`, no negative assertions,
//!       no `owl:topDataProperty`/`owl:bottomDataProperty`, no non-vacuous
//!       disjointness, no non-functional counting, no fixed OWL 2 values or
//!       `DataHasValue`/n-ary restrictions, and all range uses on `B` are
//!       weakening with a common datatype `T`, collapsing `q^J(x) = {v*}` for
//!       every `x` with `q^I(x) != empty` and setting `L'^J = v*` satisfies `O`.
//! Any assertion of an unknown literal failing this gate stays untouched in the
//! source (and its property is marked fixed so range relaxation leaves its
//! ranges intact), so downstream exact reasoning proves clashes or refuses
//! honestly with exit code 3. Literals inside class expressions, keys and rules
//! are left alone, and so is every assertion of a source with a key or with a
//! rule that reads data values.
//!
//! Ranges that cannot matter. A data range of any datatype restricts the
//! values of its property. Take a set of data properties closed under the
//! sub-property, equivalence and disjointness axioms, such that (a) no axiom
//! names a value of one of them (assertion, `DataHasValue`), (b) every data
//! range on one of them is in a weakening position, built from datatypes,
//! `DataOneOf` and `DataUnionOf` only, (c) one datatype with more values than
//! any individual can be required to have lies in all those ranges, and (d)
//! no key or rule reads data values. Then every model of the ontology with
//! these ranges read as `rdfs:Literal` becomes a model of the ontology itself
//! by giving each individual, for its values of these properties, different
//! values of that common datatype: cardinalities, functionality,
//! disjointness and the property hierarchy only compare the values of one
//! individual, and all ranges hold. The class extensions do not change, so
//! the ranges are replaced by `rdfs:Literal` without changing any answer.
//!
//! Where no axiom counts the values of these properties (no functional data
//! property and no data cardinality other than "at least one"), only the
//! existence of a value can be observed, and (c) is needed only for each
//! property together with its super-properties.
//!
//! Unions. A `DataUnionOf` member that another member contains is removed.
//!
//! The result has no symbol that the routes treat as an uninterpreted
//! datatype, so the tableau takes ontologies it declined before.
//! `KM_NO_FREE_DATATYPE_REWRITE` disables the rewrite.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use super::parse::{glue_literal, strip_annotations};
use super::sexpr::{tokens, Node, Parser};

const TOP_DATA_PROPERTY: &str = "http://www.w3.org/2002/07/owl#topDataProperty";
const BOTTOM_DATA_PROPERTY: &str = "http://www.w3.org/2002/07/owl#bottomDataProperty";
const RDFS_LITERAL: &str = "http://www.w3.org/2000/01/rdf-schema#Literal";

/// The datatypes of the OWL 2 datatype map (OWL 2 Structural Specification,
/// section 4), as listed by `conformance::datatypes::builtin`. Every other
/// datatype IRI is unknown: rejected without a flag, free under
/// `--unknown-datatypes=free`. That includes the RDF 1.1 and XSD 1.1 names
/// the OWL 2 map does not have (`rdf:langString`, `rdf:HTML`, `rdf:JSON`,
/// `xsd:date`, `xsd:duration`, ...). `rdf:langString` was listed here until
/// 2.1.5 while the validator and the clause compiler treated it as unknown, so
/// no rewrite touched it and no engine could read it (issue #15).
pub(crate) fn owl2_datatype(iri: &str) -> bool {
    // One list for the validator and the rewrites: a name the validator
    // reports as unknown must be unknown here too.
    super::conformance::datatypes::builtin(iri)
}

pub(super) struct Names {
    pub(super) prefixes: BTreeMap<String, String>,
}

impl Names {
    pub(super) fn parse(parser: &mut Parser<'_>) -> Option<Self> {
        let prefixes = super::iri::parse_prefixes_from_parser(parser).ok()?;
        Some(Names { prefixes })
    }

    pub(super) fn full(&self, token: &str) -> Option<String> {
        super::iri::resolve_token(token, &self.prefixes).map(|iri| iri.into_owned())
    }
}

/// One occurrence of a datatype as (part of) a data range: its IRI, the byte
/// range to replace, whether a larger datatype weakens the axiom there, and
/// optional provenance for exact filler simplification:
/// * `range_implied_prop`: full IRI of `p` when this occurrence is the atomic
///   filler of a unary data restriction on `p`, so an asserted
///   `DataPropertyRange(q D)` on `p` or a super-property `q` proves
///   `p(x) ∩ D = p(x)` in every model.
struct Occurrence {
    iri: String,
    start: usize,
    end: usize,
    weakening: bool,
    range_implied_prop: Option<String>,
}

/// Kind of range constraint recorded for Rule C on a data property.
#[derive(Clone, Copy, PartialEq, Eq)]
enum RangeUseKind {
    /// `DataPropertyRange(p R)` or `DataAllValuesFrom(p R)`: requires `v* in R`.
    RangeOrAll,
    /// `DataSomeValuesFrom(p R)` or `DataMinCardinality(1 p R)`: positive polarity
    /// allows `v* in R` or `v* not in R`; non-positive polarity requires `v* not in R`.
    SomeOrMin1,
    /// `DataMinCardinality(0 p R)`: vacuous (`owl:Thing`).
    MinZero,
    /// `DataMinCardinality(>=2 p R)`, `DataMaxCardinality(k p R)`, or
    /// `DataExactCardinality(k p R)`: requires `v* not in R`.
    Counting,
}

/// One data range on a data property.
struct RangeUse {
    property: String,
    start: usize,
    end: usize,
    weakening: bool,
    kind: RangeUseKind,
    /// Datatypes contained in the range; `None` for a shape outside (b).
    core: Option<BTreeSet<&'static str>>,
    /// Infinite OWL 2 datatypes from `CONTAINS` provably disjoint from the range.
    disjoint_infinite: BTreeSet<&'static str>,
    /// Unknown datatypes the range names.
    unknown: Vec<String>,
}

struct Walk<'t> {
    text: &'t str,
    names: Names,
    defined: BTreeSet<String>,
    occurrences: Vec<Occurrence>,
    uses: Vec<RangeUse>,
    /// Top-level atomic `DataPropertyRange(q D)` assertions for unknown
    /// (non-OWL-2, non-defined) datatypes `D`, keyed by `q`'s full IRI.
    direct_ranges: BTreeMap<String, BTreeSet<String>>,
    /// Data properties with a named value, and those in n-ary restrictions.
    fixed: BTreeSet<String>,
    /// Data properties occurring in `DataHasValue` or n-ary data restrictions.
    has_value_or_nary: BTreeSet<String>,
    /// Sum of the data cardinalities: no individual needs more values.
    demand: u64,
    /// Data properties whose values some axiom counts.
    counted: BTreeSet<String>,
    /// Data properties declared in `FunctionalDataProperty`.
    functional: BTreeSet<String>,
    /// Data properties in `DataMaxCardinality`, `DataExactCardinality`, or
    /// `DataMinCardinality(>=2)` (any polarity).
    non_func_counted: BTreeSet<String>,
    /// Per-property intersection of infinite OWL 2 datatypes provably disjoint
    /// from every counting restriction on the property (empty when unqualified
    /// or `rdfs:Literal`-qualified counting occurs).
    rule_c_counting_disjoint: BTreeMap<String, BTreeSet<&'static str>>,
    /// Unions with a member that another member contains: span and new text.
    unions: Vec<(usize, usize, String)>,
    /// Set when the walk encounters an unrecognized or unanalyzed construct
    /// (e.g., `Import` or an unknown axiom/class/range/rule-atom kind), forcing
    /// `encode` to fail closed and leave the source untouched.
    bail: bool,
}

/// The datatypes with many values, each with the listed ones it contains.
const CONTAINS: &[(&str, &[&str])] = &[
    ("http://www.w3.org/2001/XMLSchema#positiveInteger", &[]),
    ("http://www.w3.org/2001/XMLSchema#negativeInteger", &[]),
    ("http://www.w3.org/2001/XMLSchema#unsignedShort", &[]),
    ("http://www.w3.org/2001/XMLSchema#unsignedInt", &["unsignedShort"]),
    ("http://www.w3.org/2001/XMLSchema#unsignedLong", &["unsignedInt", "unsignedShort"]),
    ("http://www.w3.org/2001/XMLSchema#short", &[]),
    ("http://www.w3.org/2001/XMLSchema#int", &["short", "unsignedShort"]),
    ("http://www.w3.org/2001/XMLSchema#long", &["int", "short", "unsignedInt", "unsignedShort"]),
    ("http://www.w3.org/2001/XMLSchema#nonNegativeInteger", &["positiveInteger", "unsignedLong", "unsignedInt", "unsignedShort"]),
    ("http://www.w3.org/2001/XMLSchema#nonPositiveInteger", &["negativeInteger"]),
    ("http://www.w3.org/2001/XMLSchema#integer", &["nonNegativeInteger", "nonPositiveInteger", "positiveInteger",
        "negativeInteger", "long", "int", "short", "unsignedLong", "unsignedInt", "unsignedShort"]),
    ("http://www.w3.org/2001/XMLSchema#decimal", &["integer", "nonNegativeInteger", "nonPositiveInteger",
        "positiveInteger", "negativeInteger", "long", "int", "short", "unsignedLong", "unsignedInt", "unsignedShort"]),
    ("http://www.w3.org/2002/07/owl#rational", &["decimal", "integer", "nonNegativeInteger", "nonPositiveInteger",
        "positiveInteger", "negativeInteger", "long", "int", "short", "unsignedLong", "unsignedInt", "unsignedShort"]),
    ("http://www.w3.org/2002/07/owl#real", &["rational", "decimal", "integer", "nonNegativeInteger",
        "nonPositiveInteger", "positiveInteger", "negativeInteger", "long", "int", "short", "unsignedLong",
        "unsignedInt", "unsignedShort"]),
    ("http://www.w3.org/2001/XMLSchema#double", &[]),
    ("http://www.w3.org/2001/XMLSchema#float", &[]),
    ("http://www.w3.org/2001/XMLSchema#NCName", &[]),
    ("http://www.w3.org/2001/XMLSchema#Name", &["NCName"]),
    ("http://www.w3.org/2001/XMLSchema#NMTOKEN", &["Name", "NCName"]),
    ("http://www.w3.org/2001/XMLSchema#language", &[]),
    ("http://www.w3.org/2001/XMLSchema#token", &["language", "NMTOKEN", "Name", "NCName"]),
    ("http://www.w3.org/2001/XMLSchema#normalizedString", &["token", "language", "NMTOKEN", "Name", "NCName"]),
    ("http://www.w3.org/2001/XMLSchema#string", &["normalizedString", "token", "language", "NMTOKEN", "Name", "NCName"]),
    ("http://www.w3.org/1999/02/22-rdf-syntax-ns#PlainLiteral", &["string", "normalizedString", "token", "language",
        "NMTOKEN", "Name", "NCName"]),
    ("http://www.w3.org/2001/XMLSchema#dateTimeStamp", &[]),
    ("http://www.w3.org/2001/XMLSchema#dateTime", &["dateTimeStamp"]),
    ("http://www.w3.org/2001/XMLSchema#anyURI", &[]),
    ("http://www.w3.org/2001/XMLSchema#hexBinary", &[]),
    ("http://www.w3.org/2001/XMLSchema#base64Binary", &[]),
    ("http://www.w3.org/1999/02/22-rdf-syntax-ns#XMLLiteral", &[]),
];

fn local(iri: &'static str) -> &'static str {
    iri.rsplit('#').next().unwrap_or(iri)
}

/// Every listed datatype: the content of `rdfs:Literal`.
fn everything() -> BTreeSet<&'static str> {
    CONTAINS.iter().map(|(iri, _)| local(iri)).collect()
}

/// Whether a local datatype name from `CONTAINS` has an infinite OWL 2 value
/// space (excluding bounded integer subtypes and IEEE floating-point types).
fn is_infinite_local(name: &str) -> bool {
    !matches!(
        name,
        "unsignedShort"
            | "unsignedInt"
            | "unsignedLong"
            | "short"
            | "int"
            | "long"
            | "float"
            | "double"
    )
}

/// Every infinite datatype listed in `CONTAINS`.
fn everything_infinite() -> BTreeSet<&'static str> {
    CONTAINS
        .iter()
        .map(|(iri, _)| local(iri))
        .filter(|name| is_infinite_local(name))
        .collect()
}

/// Pairwise-disjoint OWL 2 built-in datatype value-space partitions (OWL 2 §4).
#[derive(Clone, Copy, PartialEq, Eq)]
enum ValuePartition {
    Numeric,
    Float,
    Double,
    String,
    Boolean,
    HexBinary,
    Base64Binary,
    AnyURI,
    DateTime,
    XmlLiteral,
}

fn owl2_partition(iri: &str) -> Option<ValuePartition> {
    if let Some(local) = iri.strip_prefix("http://www.w3.org/2001/XMLSchema#") {
        return match local {
            "decimal" | "integer" | "nonNegativeInteger" | "nonPositiveInteger"
            | "positiveInteger" | "negativeInteger" | "long" | "int" | "short" | "byte"
            | "unsignedLong" | "unsignedInt" | "unsignedShort" | "unsignedByte" => {
                Some(ValuePartition::Numeric)
            }
            "float" => Some(ValuePartition::Float),
            "double" => Some(ValuePartition::Double),
            "string" | "normalizedString" | "token" | "language" | "Name" | "NCName"
            | "NMTOKEN" => Some(ValuePartition::String),
            "boolean" => Some(ValuePartition::Boolean),
            "hexBinary" => Some(ValuePartition::HexBinary),
            "base64Binary" => Some(ValuePartition::Base64Binary),
            "anyURI" => Some(ValuePartition::AnyURI),
            "dateTime" | "dateTimeStamp" => Some(ValuePartition::DateTime),
            _ => None,
        };
    }
    match iri {
        "http://www.w3.org/2002/07/owl#real" | "http://www.w3.org/2002/07/owl#rational" => {
            Some(ValuePartition::Numeric)
        }
        "http://www.w3.org/1999/02/22-rdf-syntax-ns#PlainLiteral" => Some(ValuePartition::String),
        "http://www.w3.org/1999/02/22-rdf-syntax-ns#XMLLiteral" => {
            Some(ValuePartition::XmlLiteral)
        }
        _ => None,
    }
}

fn infinite_outside_partition(part: ValuePartition) -> BTreeSet<&'static str> {
    CONTAINS
        .iter()
        .filter(|(iri, _)| is_infinite_local(local(iri)) && owl2_partition(iri) != Some(part))
        .map(|(iri, _)| local(iri))
        .collect()
}

impl<'t> Walk<'t> {
    fn offset(&self, token: &str) -> usize {
        token.as_ptr() as usize - self.text.as_ptr() as usize
    }

    /// End (exclusive) of the list whose head token starts at `start`.
    fn list_end(&self, start: usize, head: &str) -> Option<usize> {
        let mut depth = 0usize;
        for token in tokens(&self.text[start + head.len()..]) {
            match token {
                "(" => depth += 1,
                ")" => {
                    depth = depth.checked_sub(1)?;
                    if depth == 0 { return Some(self.offset(token) + 1); }
                }
                _ => {}
            }
        }
        None
    }

    /// A data range. `sign`: `Some(true)` when a larger range weakens the
    /// axiom, `Some(false)` when it strengthens it, `None` when both.
    fn range(&mut self, node: &Node<'t>, sign: Option<bool>) {
        match node {
            Node::Atom(token) => {
                if token.starts_with('"') || token.starts_with("^^") || token.starts_with('@') { return; }
                let Some(iri) = self.names.full(token) else { self.bail = true; return; };
                if owl2_datatype(&iri) || self.defined.contains(&iri) { return; }
                let start = self.offset(token);
                self.occurrences.push(Occurrence {
                    iri,
                    start,
                    end: start + token.len(),
                    weakening: sign == Some(true),
                    range_implied_prop: None,
                });
            }
            Node::List(kind, args) => match *kind {
                "DataIntersectionOf" => for arg in args { self.range(arg, sign); },
                "DataUnionOf" => {
                    for arg in args { self.range(arg, sign); }
                    // Members that are listed datatypes, by local name.
                    let listed: Vec<Option<&'static str>> = args.iter().map(|arg| {
                        let iri = arg.as_atom().and_then(|t| self.names.full(t))?;
                        CONTAINS.iter().find(|(name, _)| *name == iri).map(|(name, _)| local(name))
                    }).collect();
                    let contained = |i: usize| listed[i].is_some_and(|me| (0..args.len()).any(|j| j != i
                        && listed[j].is_some_and(|other| (other == me && j < i)
                            || CONTAINS.iter().any(|(name, below)| local(name) == other && below.contains(&me)))));
                    let keep: Vec<usize> = (0..args.len()).filter(|&i| !contained(i)).collect();
                    if keep.len() < args.len() && !keep.is_empty() {
                        let start = self.offset(kind);
                        if let Some(end) = self.list_end(start, kind) {
                            let member = |i: usize| -> Option<&str> {
                                match &args[i] {
                                    Node::Atom(token) => Some(token),
                                    Node::List(head, _) => {
                                        let from = self.offset(head);
                                        Some(&self.text[from..self.list_end(from, head)?])
                                    }
                                }
                            };
                            let members: Option<Vec<&str>> = keep.iter().map(|&i| member(i)).collect();
                            if let Some(members) = members {
                                let replacement = if members.len() == 1 { members[0].to_string() }
                                    else { format!("DataUnionOf({})", members.join(" ")) };
                                self.unions.push((start, end, replacement));
                            }
                        }
                    }
                }
                "DataComplementOf" => for arg in args { self.range(arg, sign.map(|s| !s)); },
                "DatatypeRestriction" => {
                    // A facet restriction of an unknown datatype is an unknown
                    // subset of it: one occurrence, replaced as a whole.
                    let Some(token) = args.first().and_then(|n| n.as_atom()) else {
                        self.bail = true;
                        return;
                    };
                    let Some(iri) = self.names.full(token) else {
                        self.bail = true;
                        return;
                    };
                    if owl2_datatype(&iri) || self.defined.contains(&iri) { return; }
                    let start = self.offset(kind);
                    let Some(end) = self.list_end(start, kind) else {
                        self.bail = true;
                        return;
                    };
                    self.occurrences.push(Occurrence {
                        iri,
                        start,
                        end,
                        weakening: sign == Some(true),
                        range_implied_prop: None,
                    });
                }
                "DataOneOf" => {}
                _ => {
                    self.bail = true;
                }
            },
        }
    }

    /// The listed datatypes contained in a range, and its unknown datatypes.
    fn core(&self, node: &Node<'t>, unknown: &mut Vec<String>) -> Option<BTreeSet<&'static str>> {
        match node {
            Node::Atom(token) => {
                let iri = self.names.full(token)?;
                if iri == "http://www.w3.org/2000/01/rdf-schema#Literal" { return Some(everything()); }
                if let Some((name, below)) = CONTAINS.iter().find(|(name, _)| *name == iri) {
                    let mut out: BTreeSet<&'static str> = below.iter().copied().collect();
                    out.insert(local(name));
                    return Some(out);
                }
                if owl2_datatype(&iri) || self.defined.contains(&iri) {
                    // A datatype with few values (boolean, byte) or a defined one.
                    return None;
                }
                unknown.push(iri);
                Some(everything())
            }
            Node::List("DataUnionOf", args) => {
                let mut out = BTreeSet::new();
                for arg in args { out.extend(self.core(arg, unknown)?); }
                Some(out)
            }
            Node::List("DataOneOf", _) => Some(BTreeSet::new()),
            _ => None,
        }
    }

    /// Infinite OWL 2 datatypes from `CONTAINS` whose value space is provably
    /// disjoint from `node` in every OWL 2 model. Conservative: returns empty
    /// for `rdfs:Literal`, unknown datatypes, defined datatypes, `DataOneOf`,
    /// `DataComplementOf`, and malformed expressions.
    fn disjoint_infinite(&self, node: &Node<'t>) -> BTreeSet<&'static str> {
        match node {
            Node::Atom(token) => {
                let Some(iri) = self.names.full(token) else { return BTreeSet::new() };
                if self.defined.contains(&iri) {
                    return BTreeSet::new();
                }
                owl2_partition(&iri).map(infinite_outside_partition).unwrap_or_default()
            }
            Node::List("DatatypeRestriction", args) => {
                args.first().map(|base| self.disjoint_infinite(base)).unwrap_or_default()
            }
            Node::List("DataIntersectionOf", args) => {
                let mut out = BTreeSet::new();
                for arg in args {
                    out.extend(self.disjoint_infinite(arg));
                }
                out
            }
            Node::List("DataUnionOf", args) => {
                let mut iter = args.iter();
                let Some(first) = iter.next() else { return BTreeSet::new() };
                let mut out = self.disjoint_infinite(first);
                for arg in iter {
                    let next = self.disjoint_infinite(arg);
                    out = out.intersection(&next).copied().collect();
                    if out.is_empty() {
                        break;
                    }
                }
                out
            }
            _ => BTreeSet::new(),
        }
    }

    fn record_counting_disjoint(&mut self, property: &str, filler: Option<&Node<'t>>) {
        let allowed = filler.map(|node| self.disjoint_infinite(node)).unwrap_or_default();
        self.rule_c_counting_disjoint
            .entry(property.to_string())
            .and_modify(|cur| *cur = cur.intersection(&allowed).copied().collect())
            .or_insert(allowed);
    }

    /// A data range on the data property `property`.
    fn range_on(
        &mut self,
        property: Option<&Node<'t>>,
        node: &Node<'t>,
        sign: Option<bool>,
        kind: RangeUseKind,
        from_restriction: bool,
    ) {
        let before = self.occurrences.len();
        self.range(node, sign);
        let Some(property) = property.and_then(|n| n.as_atom()).and_then(|t| self.names.full(t)) else {
            self.bail = true;
            return;
        };
        if from_restriction
            && matches!(node, Node::Atom(_))
            && self.occurrences.len() == before + 1
        {
            self.occurrences[before].range_implied_prop = Some(property.clone());
        }
        // `rdfs:Literal` restricts nothing.
        if node.as_atom().and_then(|t| self.names.full(t)).as_deref() == Some(RDFS_LITERAL) {
            return;
        }
        let (start, end) = match node {
            Node::Atom(token) => { let start = self.offset(token); (start, start + token.len()) }
            Node::List(kind, _) => {
                let start = self.offset(kind);
                match self.list_end(start, kind) {
                    Some(end) => (start, end),
                    None => {
                        self.bail = true;
                        return;
                    }
                }
            }
        };
        let mut unknown = Vec::new();
        let core = self.core(node, &mut unknown);
        let disjoint_infinite = self.disjoint_infinite(node);
        self.uses.push(RangeUse {
            property,
            start,
            end,
            weakening: sign == Some(true),
            kind,
            core,
            disjoint_infinite,
            unknown,
        });
    }

    fn fix(&mut self, property: Option<&&Node<'t>>) {
        if let Some(iri) = property.and_then(|n| n.as_atom()).and_then(|t| self.names.full(t)) {
            self.fixed.insert(iri);
        } else {
            self.bail = true;
        }
    }

    fn fix_value_or_nary(&mut self, property: Option<&&Node<'t>>) {
        if let Some(iri) = property.and_then(|n| n.as_atom()).and_then(|t| self.names.full(t)) {
            self.fixed.insert(iri.clone());
            self.has_value_or_nary.insert(iri);
        } else {
            self.bail = true;
        }
    }

    /// A class expression; `sign` as for `range`, for the class extension.
    fn class(&mut self, node: &Node<'t>, sign: Option<bool>) {
        let Node::List(kind, raw) = node else { return };
        let args = strip_annotations(raw);
        match *kind {
            "ObjectIntersectionOf" | "ObjectUnionOf" => for arg in args { self.class(arg, sign); },
            "ObjectComplementOf" => for arg in args { self.class(arg, sign.map(|s| !s)); },
            "ObjectSomeValuesFrom" | "ObjectAllValuesFrom" => if let Some(arg) = args.get(1) { self.class(arg, sign); },
            "ObjectMinCardinality" => if let Some(arg) = args.get(2) { self.class(arg, sign); },
            "ObjectMaxCardinality" => if let Some(arg) = args.get(2) { self.class(arg, sign.map(|s| !s)); },
            "ObjectExactCardinality" => if let Some(arg) = args.get(2) { self.class(arg, None); },
            "DataSomeValuesFrom" | "DataAllValuesFrom" => {
                self.demand += 1;
                if args.len() == 2 {
                    let use_kind = if *kind == "DataSomeValuesFrom" {
                        RangeUseKind::SomeOrMin1
                    } else {
                        RangeUseKind::RangeOrAll
                    };
                    self.range_on(Some(args[0]), args[1], sign, use_kind, true);
                } else if args.len() > 2 {
                    if let Some(arg) = args.last() {
                        // An n-ary restriction: its properties keep their ranges.
                        for property in &args[..args.len() - 1] {
                            self.fix_value_or_nary(Some(property));
                        }
                        self.range(arg, sign);
                    }
                } else {
                    self.bail = true;
                }
            }
            "DataHasValue" => self.fix_value_or_nary(args.first()),
            "DataMinCardinality" | "DataMaxCardinality" | "DataExactCardinality" => {
                if args.len() < 2 || args.len() > 3 {
                    self.bail = true;
                    return;
                }
                let bound: u64 = args.first().and_then(|n| n.as_atom()).and_then(|t| t.parse().ok()).unwrap_or(u64::MAX / 4);
                self.demand = self.demand.saturating_add(bound);
                let Some(prop_iri) = args.get(1).and_then(|n| n.as_atom()).and_then(|t| self.names.full(t)) else {
                    self.bail = true;
                    return;
                };
                let use_kind = if *kind == "DataMinCardinality" && bound == 0 {
                    RangeUseKind::MinZero
                } else if *kind == "DataMinCardinality" && bound == 1 {
                    RangeUseKind::SomeOrMin1
                } else {
                    self.counted.insert(prop_iri.clone());
                    self.non_func_counted.insert(prop_iri.clone());
                    self.record_counting_disjoint(&prop_iri, args.get(2).copied());
                    RangeUseKind::Counting
                };
                let sign = match *kind { "DataMinCardinality" => sign, "DataMaxCardinality" => sign.map(|s| !s), _ => None };
                if let Some(arg) = args.get(2) {
                    self.range_on(args.get(1).copied(), arg, sign, use_kind, true);
                }
            }
            "ObjectOneOf" | "ObjectHasValue" | "ObjectHasSelf" => {}
            _ => {
                self.bail = true;
            }
        }
    }

    fn axiom(&mut self, node: &Node<'t>) {
        let Node::List(kind, raw) = node else { return };
        let args = strip_annotations(raw);
        match *kind {
            "SubClassOf" => {
                if let Some(sub) = args.first() { self.class(sub, Some(false)); }
                if let Some(sup) = args.get(1) { self.class(sup, Some(true)); }
            }
            "EquivalentClasses" | "DisjointUnion" => for arg in args { self.class(arg, None); },
            "DisjointClasses" => for arg in args { self.class(arg, Some(false)); },
            "ClassAssertion" => if let Some(arg) = args.first() { self.class(arg, Some(true)); },
            "ObjectPropertyDomain" | "ObjectPropertyRange" | "DataPropertyDomain" =>
                if let Some(arg) = args.get(1) { self.class(arg, Some(true)); },
            "DataPropertyRange" => {
                if args.len() == 2 {
                    if let (Some(prop), Some(dt_tok)) = (
                        args[0].as_atom().and_then(|t| self.names.full(t)),
                        args[1].as_atom(),
                    ) {
                        if !dt_tok.starts_with('"')
                            && !dt_tok.starts_with("^^")
                            && !dt_tok.starts_with('@')
                        {
                            if let Some(dt_iri) = self.names.full(dt_tok) {
                                if !owl2_datatype(&dt_iri) && !self.defined.contains(&dt_iri) {
                                    self.direct_ranges.entry(prop).or_default().insert(dt_iri);
                                }
                            }
                        }
                    }
                    self.range_on(
                        args.first().copied(),
                        args[1],
                        Some(true),
                        RangeUseKind::RangeOrAll,
                        false,
                    );
                } else {
                    self.bail = true;
                }
            }
            "HasKey" => if let Some(arg) = args.first() { self.class(arg, Some(false)); },
            "DatatypeDefinition" => if let Some(arg) = args.get(1) { self.range(arg, None); },
            "FunctionalDataProperty" => if let Some(iri) = args.first().and_then(|n| n.as_atom()).and_then(|t| self.names.full(t)) {
                self.counted.insert(iri.clone());
                self.functional.insert(iri);
            } else {
                self.bail = true;
            },
            "DLSafeRule" => for part in args {
                let Node::List(side, atoms) = part else {
                    self.bail = true;
                    continue;
                };
                let sign = match *side {
                    "Body" => Some(false),
                    "Head" => Some(true),
                    _ => {
                        self.bail = true;
                        continue;
                    }
                };
                for atom in atoms {
                    match atom {
                        Node::List("ClassAtom", raw_a) => {
                            let a = strip_annotations(raw_a);
                            if let Some(arg) = a.first() {
                                self.class(arg, sign);
                            } else {
                                self.bail = true;
                            }
                        }
                        Node::List("DataRangeAtom", raw_a) => {
                            let a = strip_annotations(raw_a);
                            if let Some(arg) = a.first() {
                                self.range(arg, None);
                            } else {
                                self.bail = true;
                            }
                        }
                        Node::List("DataPropertyAtom", raw_a) => {
                            let a = strip_annotations(raw_a);
                            self.fix(a.first());
                        }
                        Node::List(
                            "ObjectPropertyAtom"
                                | "SameIndividualAtom"
                                | "DifferentIndividualsAtom"
                                | "BuiltInAtom",
                            _,
                        ) => {}
                        _ => {
                            self.bail = true;
                        }
                    }
                }
            },
            "Annotation"
            | "Declaration"
            | "AnnotationAssertion"
            | "SubAnnotationPropertyOf"
            | "AnnotationPropertyDomain"
            | "AnnotationPropertyRange"
            | "SubObjectPropertyOf"
            | "EquivalentObjectProperties"
            | "DisjointObjectProperties"
            | "InverseObjectProperties"
            | "FunctionalObjectProperty"
            | "InverseFunctionalObjectProperty"
            | "ReflexiveObjectProperty"
            | "IrreflexiveObjectProperty"
            | "SymmetricObjectProperty"
            | "AsymmetricObjectProperty"
            | "TransitiveObjectProperty"
            | "SubDataPropertyOf"
            | "EquivalentDataProperties"
            | "DisjointDataProperties"
            | "SameIndividual"
            | "DifferentIndividuals"
            | "ObjectPropertyAssertion"
            | "NegativeObjectPropertyAssertion"
            | "DataPropertyAssertion"
            | "NegativeDataPropertyAssertion" => {}
            _ => {
                self.bail = true;
            }
        }
    }
}

/// The rewritten source, or `None` when nothing changes. Notes are added for
/// the changes that a user should know of.
pub fn encode(text: &str, notes: &mut Vec<String>) -> Option<String> {
    encode_scope(text, notes, false)
}

/// Only the first rewrite of the module ("Ranges"): a datatype outside the
/// OWL 2 datatype map whose every occurrence as a data range is in a
/// weakening position becomes `rdfs:Literal`. No assertion is touched, no
/// range of an OWL 2 datatype is relaxed and no union is reduced.
///
/// The argument at "Ranges" is about the models of the ontology: the
/// ontology with `D` read as all data values is the weakest over all
/// readings of `D` and is one of them, so a statement that does not name `D`
/// follows from it exactly when it follows under every reading. That holds
/// for every such statement, not only for subsumptions between classes: the
/// types of an individual, its data values, equal and different
/// individuals, the property hierarchies. The modes of `classify` that
/// print those (`--realize`, `--values`, `--different`,
/// `--data-properties`, `--properties`) and the sessions therefore use this
/// rewrite; the other rewrites of the module keep the class taxonomy only
/// and stay with the plain classification.
pub fn encode_ranges(text: &str, notes: &mut Vec<String>) -> Option<String> {
    encode_scope(text, notes, true)
}

fn encode_scope(text: &str, notes: &mut Vec<String>, ranges_only: bool) -> Option<String> {
    if std::env::var_os("KM_NO_FREE_DATATYPE_REWRITE").is_some() || text.len() > 1024 * 1024 * 1024 {
        return None;
    }
    let mut parser = Parser::new(text);
    let names = Names::parse(&mut parser)?;
    if parser.next_tok() != Some("Ontology") || parser.next_tok() != Some("(") {
        return None;
    }
    let mut axioms: Vec<Node<'_>> = Vec::new();
    loop {
        match parser.peek() {
            None => return None,
            Some(")") => break,
            Some(_) => axioms.push(parser.parse().ok()?),
        }
    }
    let mut walk = Walk {
        text,
        names,
        defined: BTreeSet::new(),
        occurrences: Vec::new(),
        uses: Vec::new(),
        direct_ranges: BTreeMap::new(),
        fixed: BTreeSet::new(),
        has_value_or_nary: BTreeSet::new(),
        demand: 0,
        counted: BTreeSet::new(),
        functional: BTreeSet::new(),
        non_func_counted: BTreeSet::new(),
        rule_c_counting_disjoint: BTreeMap::new(),
        unions: Vec::new(),
        bail: false,
    };
    let mut declared_individuals: BTreeSet<String> = BTreeSet::new();
    for axiom in &axioms {
        match axiom {
            Node::List("DatatypeDefinition", raw) => {
                if let Some(iri) = strip_annotations(raw)
                    .first()
                    .and_then(|n| n.as_atom())
                    .and_then(|t| walk.names.full(t))
                {
                    walk.defined.insert(iri);
                }
            }
            Node::List("Declaration", raw) => {
                if let Some(Node::List("NamedIndividual", inner)) = strip_annotations(raw).first() {
                    if let Some(iri) = inner
                        .first()
                        .and_then(|n| n.as_atom())
                        .and_then(|t| walk.names.full(t))
                    {
                        declared_individuals.insert(iri);
                    }
                }
            }
            _ => {}
        }
    }
    // A key joins on values. A rule reads or asserts values whenever it contains
    // a DataPropertyAtom (even with a ground OWL 2 literal, since rules can assert
    // or match values on a data property whose range or DataAllValuesFrom must
    // stay intact), a DataRangeAtom, or a BuiltInAtom.
    fn reads(node: &Node<'_>) -> bool {
        match node {
            Node::Atom(_) => false,
            Node::List("BuiltInAtom" | "DataRangeAtom" | "DataPropertyAtom", _) => true,
            Node::List(_, args) => args.iter().any(reads),
        }
    }
    let reads_values = axioms.iter().any(|axiom| match axiom {
        Node::List("HasKey", _) => true,
        Node::List("DLSafeRule", _) => reads(axiom),
        _ => false,
    });
    // Prefix-resolved opaque literal counts outside annotations:
    // literals of datatypes outside OWL 2 (and `rdfs:Literal`, which has no
    // lexical-to-value mapping and carries the same W7 opaque-value semantics
    // under `--unknown-datatypes=free`).
    // `total_uses` counts all logical occurrences; `other_uses` counts occurrences
    // outside top-level `DataPropertyAssertion` / `NegativeDataPropertyAssertion`.
    fn unknown_literal_key(
        raw_lit: &str,
        names: &Names,
        defined: &BTreeSet<String>,
        bail: &mut bool,
    ) -> Option<(String, String)> {
        let close = raw_lit.rfind('"')?;
        let datatype = raw_lit[close + 1..].strip_prefix("^^")?;
        let Some(iri) = names.full(datatype) else {
            *bail = true;
            return None;
        };
        if (owl2_datatype(&iri) && iri != RDFS_LITERAL) || defined.contains(&iri) {
            return None;
        }
        Some((format!("{}^^<{iri}>", &raw_lit[..=close]), datatype.to_string()))
    }
    fn count_other<'a>(
        node: &Node<'a>,
        names: &Names,
        defined: &BTreeSet<String>,
        total_uses: &mut HashMap<String, usize>,
        other_uses: &mut HashMap<String, usize>,
        bail: &mut bool,
    ) {
        let Node::List(kind, raw) = node else { return };
        if matches!(*kind, "Annotation" | "AnnotationAssertion") {
            return;
        }
        let args = strip_annotations(raw);
        let mut i = 0;
        while i < args.len() {
            if let Some((raw_lit, used)) = glue_literal(&args, i) {
                if let Some((key, _)) = unknown_literal_key(&raw_lit, names, defined, bail) {
                    *total_uses.entry(key.clone()).or_default() += 1;
                    *other_uses.entry(key).or_default() += 1;
                }
                i += used;
            } else {
                count_other(args[i], names, defined, total_uses, other_uses, bail);
                i += 1;
            }
        }
    }
    let mut total_uses: HashMap<String, usize> = HashMap::new();
    let mut other_uses: HashMap<String, usize> = HashMap::new();
    for axiom in &axioms {
        match axiom {
            Node::List("Annotation" | "AnnotationAssertion", _) => {}
            Node::List("DataPropertyAssertion" | "NegativeDataPropertyAssertion", raw) => {
                let args = strip_annotations(raw);
                if let Some((raw_lit, used)) = glue_literal(&args, 2) {
                    if args.len() == 2 + used {
                        if let Some((key, _)) =
                            unknown_literal_key(&raw_lit, &walk.names, &walk.defined, &mut walk.bail)
                        {
                            *total_uses.entry(key).or_default() += 1;
                        }
                    } else {
                        walk.bail = true;
                    }
                } else {
                    walk.bail = true;
                }
            }
            _ => count_other(
                axiom,
                &walk.names,
                &walk.defined,
                &mut total_uses,
                &mut other_uses,
                &mut walk.bail,
            ),
        }
    }
    struct UnknownAssertion<'t> {
        is_pos: bool,
        start: usize,
        end: usize,
        property: &'t str,
        prop_iri: String,
        individual: &'t str,
        resolved_lit: String,
        raw_datatype: String,
    }
    let mut edits: Vec<(usize, usize, String)> = Vec::new();
    let mut linked: Vec<(String, String)> = Vec::new();
    let mut above: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut rbox_undirected: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut disjoint_props: BTreeSet<String> = BTreeSet::new();
    let mut neg_any_props: BTreeSet<String> = BTreeSet::new();
    let mut candidates: Vec<UnknownAssertion<'_>> = Vec::new();
    let mut values = 0usize;
    let mut value_types: BTreeSet<String> = BTreeSet::new();
    let mut shared = 0usize;
    for axiom in &axioms {
        walk.axiom(axiom);
        if let Node::List(
            kind @ ("SubDataPropertyOf" | "EquivalentDataProperties" | "DisjointDataProperties"),
            raw,
        ) = axiom
        {
            let raw_args = strip_annotations(raw);
            let valid_arity = if *kind == "SubDataPropertyOf" {
                raw_args.len() == 2
            } else {
                raw_args.len() >= 2
            };
            if !valid_arity {
                walk.bail = true;
                continue;
            }
            let mut members = Vec::with_capacity(raw_args.len());
            for a in raw_args {
                let Some(iri) = a.as_atom().and_then(|t| walk.names.full(t)) else {
                    walk.bail = true;
                    break;
                };
                members.push(iri);
            }
            if walk.bail {
                continue;
            }
            match *kind {
                "SubDataPropertyOf" => {
                    // Every data property is below the top data property.
                    if members[1] != TOP_DATA_PROPERTY {
                        linked.push((members[0].clone(), members[1].clone()));
                        above.entry(members[0].clone()).or_default().push(members[1].clone());
                        rbox_undirected
                            .entry(members[0].clone())
                            .or_default()
                            .push(members[1].clone());
                        rbox_undirected
                            .entry(members[1].clone())
                            .or_default()
                            .push(members[0].clone());
                    }
                }
                "EquivalentDataProperties" => {
                    for pair in members.windows(2) {
                        linked.push((pair[0].clone(), pair[1].clone()));
                        above.entry(pair[0].clone()).or_default().push(pair[1].clone());
                        above.entry(pair[1].clone()).or_default().push(pair[0].clone());
                        rbox_undirected.entry(pair[0].clone()).or_default().push(pair[1].clone());
                        rbox_undirected.entry(pair[1].clone()).or_default().push(pair[0].clone());
                    }
                }
                "DisjointDataProperties" => {
                    // OWL 2 §9.3.3 set semantics: duplicate operands collapse.
                    let unique: BTreeSet<String> = members.into_iter().collect();
                    if unique.len() >= 2 {
                        disjoint_props.extend(unique.iter().cloned());
                        let uniq_vec: Vec<String> = unique.into_iter().collect();
                        for pair in uniq_vec.windows(2) {
                            linked.push((pair[0].clone(), pair[1].clone()));
                        }
                    }
                }
                _ => {}
            }
        }
        let Node::List(kind @ ("DataPropertyAssertion" | "NegativeDataPropertyAssertion"), raw) = axiom else { continue };
        let args = strip_annotations(raw);
        if let Some(prop_iri) = args.first().and_then(|n| n.as_atom()).and_then(|t| walk.names.full(t)) {
            if *kind == "NegativeDataPropertyAssertion" {
                neg_any_props.insert(prop_iri);
            }
        } else {
            walk.bail = true;
        }
        if reads_values { walk.fix(args.first()); continue; }
        let (Some(property), Some(individual)) = (args.first().and_then(|n| n.as_atom()), args.get(1).and_then(|n| n.as_atom()))
            else { walk.fix(args.first()); continue };
        let Some(prop_iri) = walk.names.full(property) else { walk.bail = true; continue };
        let Some((raw_lit, used)) = glue_literal(&args, 2) else { walk.fix(args.first()); continue };
        if args.len() != 2 + used { walk.fix(args.first()); continue; }
        let Some((resolved_lit, raw_datatype)) =
            unknown_literal_key(&raw_lit, &walk.names, &walk.defined, &mut walk.bail)
        else {
            walk.fix(args.first());
            continue;
        };
        let start = walk.offset(kind);
        let Some(end) = walk.list_end(start, kind) else { walk.bail = true; continue };
        candidates.push(UnknownAssertion {
            is_pos: *kind == "DataPropertyAssertion",
            start,
            end,
            property,
            prop_iri,
            individual,
            resolved_lit,
            raw_datatype,
        });
    }
    if walk.bail {
        return None;
    }
    // `rdfs:` must map to its standard meaning and must not collide with a
    // logical IRI resolving to verbatim `rdfs:Literal` (e.g. `<rdfs:Literal>`).
    fn token_resolves_to_verbatim_rdfs_literal(
        token: &str,
        prefixes: &BTreeMap<String, String>,
    ) -> bool {
        let body = token.strip_prefix("^^").unwrap_or(token);
        if let Some(iri) = body.strip_prefix('<').and_then(|s| s.strip_suffix('>')) {
            return iri == "rdfs:Literal";
        }
        if body.is_empty() || body.starts_with(['"', '@']) || body.starts_with("_:") {
            return false;
        }
        if let Some((prefix, local)) = body.split_once(':') {
            if !local.starts_with('=') && !local.starts_with("//") {
                if let Some(base) = prefixes.get(prefix) {
                    return "rdfs:Literal".strip_prefix(base.as_str()) == Some(local);
                }
            }
        }
        false
    }
    fn has_verbatim_rdfs_literal(node: &Node<'_>, prefixes: &BTreeMap<String, String>) -> bool {
        match node {
            Node::Atom(token) => token_resolves_to_verbatim_rdfs_literal(token, prefixes),
            Node::List("Declaration", raw) => {
                let args = strip_annotations(raw);
                if matches!(args.first(), Some(Node::List("AnnotationProperty", _))) {
                    return false;
                }
                args.into_iter()
                    .any(|arg| has_verbatim_rdfs_literal(arg, prefixes))
            }
            Node::List(kind, raw) => {
                if matches!(
                    *kind,
                    "Annotation"
                        | "AnnotationAssertion"
                        | "SubAnnotationPropertyOf"
                        | "AnnotationPropertyDomain"
                        | "AnnotationPropertyRange"
                        | "Import"
                ) {
                    return false;
                }
                strip_annotations(raw)
                    .into_iter()
                    .any(|arg| has_verbatim_rdfs_literal(arg, prefixes))
            }
        }
    }
    let mut rdfs_cache: Option<&'static str> = None;
    let resolve_rdfs = |cache: &mut Option<&'static str>,
                        axioms: &[Node<'_>],
                        prefixes: &BTreeMap<String, String>|
     -> &'static str {
        *cache.get_or_insert_with(|| match prefixes.get("rdfs").map(String::as_str) {
            Some("http://www.w3.org/2000/01/rdf-schema#")
                if !axioms
                    .iter()
                    .any(|ax| has_verbatim_rdfs_literal(ax, prefixes)) =>
            {
                "rdfs:Literal"
            }
            _ => "<http://www.w3.org/2000/01/rdf-schema#Literal>",
        })
    };
    // If `O` asserts `DataPropertyRange(q D)` for `p ⊑* q` (including `q = p`
    // and `q = owl:topDataProperty`), then `p^I(x) ⊆ D^I` holds in every model
    // of `O`, so replacing atomic filler `D` with `rdfs:Literal` inside any
    // unary data restriction on `p` preserves `Mod(O)` identically. When every
    // remaining occurrence of unknown datatype `D` weakens, setting `D^I = Δ_D`
    // (replacing `D` with `rdfs:Literal` everywhere) is exact.
    let prop_has_range = |prop: &str, dt_iri: &str| -> bool {
        if walk
            .direct_ranges
            .get(TOP_DATA_PROPERTY)
            .is_some_and(|dts| dts.contains(dt_iri))
        {
            return true;
        }
        let mut seen: BTreeSet<&str> = BTreeSet::from([prop]);
        let mut stack: Vec<&str> = vec![prop];
        while let Some(cur) = stack.pop() {
            if walk
                .direct_ranges
                .get(cur)
                .is_some_and(|dts| dts.contains(dt_iri))
            {
                return true;
            }
            for sup in above.get(cur).into_iter().flatten() {
                if seen.insert(sup.as_str()) {
                    stack.push(sup.as_str());
                }
            }
        }
        false
    };
    // A datatype is replaced only when all its range occurrences weaken (after
    // simplifying range-implied unary fillers).
    let mut all_weakening: BTreeMap<&str, bool> = BTreeMap::new();
    for occurrence in &walk.occurrences {
        let effective_weakening = occurrence.weakening
            || occurrence
                .range_implied_prop
                .as_deref()
                .is_some_and(|p| prop_has_range(p, &occurrence.iri));
        *all_weakening.entry(occurrence.iri.as_str()).or_insert(true) &= effective_weakening;
    }
    // Evaluate the conservative AST gate (Rules A, B, C, D) on candidate
    // unknown-datatype assertions before rewriting or relaxing ranges.
    if !ranges_only && !candidates.is_empty() {
        fn upward_closure<'a>(
            starts: impl IntoIterator<Item = &'a str>,
            above: &BTreeMap<String, Vec<String>>,
        ) -> BTreeSet<String> {
            let mut seen: BTreeSet<String> = BTreeSet::new();
            let mut stack: Vec<String> = Vec::new();
            for p in starts {
                if seen.insert(p.to_string()) {
                    stack.push(p.to_string());
                }
            }
            while let Some(cur) = stack.pop() {
                for sup in above.get(&cur).into_iter().flatten() {
                    if seen.insert(sup.clone()) {
                        stack.push(sup.clone());
                    }
                }
            }
            seen
        }
        fn usable_core(
            u: &RangeUse,
            all_weakening: &BTreeMap<&str, bool>,
            infinite_only: bool,
        ) -> Option<BTreeSet<&'static str>> {
            if !u.weakening
                || !u
                    .unknown
                    .iter()
                    .all(|d| all_weakening.get(d.as_str()).copied().unwrap_or(false))
            {
                return None;
            }
            let core = u.core.as_ref()?;
            if infinite_only {
                Some(core.iter().copied().filter(|name| is_infinite_local(name)).collect())
            } else {
                Some(core.clone())
            }
        }
        let top_super_props = upward_closure([TOP_DATA_PROPERTY], &above);
        let mut uses_by_prop: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
        for (i, u) in walk.uses.iter().enumerate() {
            uses_by_prop.entry(u.property.as_str()).or_default().push(i);
        }
        struct LitInfo {
            pos_props: BTreeSet<String>,
            neg_props: BTreeSet<String>,
        }
        let mut lit_info: BTreeMap<&str, LitInfo> = BTreeMap::new();
        let mut prop_to_lits: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
        for c in &candidates {
            let entry = lit_info.entry(c.resolved_lit.as_str()).or_insert_with(|| LitInfo {
                pos_props: BTreeSet::new(),
                neg_props: BTreeSet::new(),
            });
            if c.is_pos {
                entry.pos_props.insert(c.prop_iri.clone());
            } else {
                entry.neg_props.insert(c.prop_iri.clone());
            }
            prop_to_lits
                .entry(c.prop_iri.as_str())
                .or_default()
                .insert(c.resolved_lit.as_str());
        }
        let mut can_rewrite: BTreeSet<&str> = BTreeSet::new();
        for (&lit, info) in &lit_info {
            let other = other_uses.get(lit).copied().unwrap_or(0);
            if other > 0 {
                continue;
            }
            if info.neg_props.iter().any(|p| top_super_props.contains(p)) {
                continue;
            }
            let total = total_uses.get(lit).copied().unwrap_or(0);
            // Rule A (single occurrence) and Rule B (pure negative).
            if total == 1 || info.pos_props.is_empty() {
                can_rewrite.insert(lit);
                continue;
            }
            // Rule C (shared-positive non-functional with a common infinite OWL 2
            // datatype T that lies inside every range/`DataAllValuesFrom` on S(L)
            // and is provably disjoint from every counting or non-weakening
            // existential filler on S(L), so adding `(a_i, v*)` with fresh `v* in T`
            // satisfies every range and leaves every qualified count and negative
            // existential extension unchanged).
            let supers = upward_closure(info.pos_props.iter().map(String::as_str), &above);
            let props_ok = supers.iter().all(|q| {
                !info.neg_props.contains(q)
                    && !top_super_props.contains(q)
                    && q != BOTTOM_DATA_PROPERTY
                    && !disjoint_props.contains(q)
                    && !walk.functional.contains(q)
                    && !walk.has_value_or_nary.contains(q)
            });
            if props_ok {
                let mut common = Some(everything_infinite());
                'ranges_c: for q in &supers {
                    if let Some(disjoint) = walk.rule_c_counting_disjoint.get(q.as_str()) {
                        common = common.take().map(|have| {
                            have.intersection(disjoint).copied().collect()
                        });
                        if common.as_ref().is_none_or(BTreeSet::is_empty) {
                            break 'ranges_c;
                        }
                    }
                    for &idx in uses_by_prop.get(q.as_str()).into_iter().flatten() {
                        let u = &walk.uses[idx];
                        let allowed: Option<BTreeSet<&'static str>> = match u.kind {
                            RangeUseKind::RangeOrAll => usable_core(u, &all_weakening, true),
                            RangeUseKind::SomeOrMin1 => {
                                if u.weakening {
                                    match usable_core(u, &all_weakening, true) {
                                        Some(mut c) => {
                                            c.extend(u.disjoint_infinite.iter().copied());
                                            Some(c)
                                        }
                                        None if !u.disjoint_infinite.is_empty() => {
                                            Some(u.disjoint_infinite.clone())
                                        }
                                        None => None,
                                    }
                                } else {
                                    Some(u.disjoint_infinite.clone())
                                }
                            }
                            RangeUseKind::MinZero | RangeUseKind::Counting => continue,
                        };
                        common = match (common.take(), allowed) {
                            (Some(have), Some(c)) => Some(have.intersection(&c).copied().collect()),
                            _ => None,
                        };
                        if common.as_ref().is_none_or(BTreeSet::is_empty) {
                            break 'ranges_c;
                        }
                    }
                }
                if common.is_some_and(|c| !c.is_empty()) {
                    can_rewrite.insert(lit);
                }
            }
        }
        // Rule D (pure-free functional 1-value collapse) on remaining shared-positive
        // literals whose bipartite RBox+literal component has no OWL 2 values,
        // negatives, disjointness, or non-functional counting.
        let mut rule_d_visited: BTreeSet<&str> = BTreeSet::new();
        for (&lit, info) in &lit_info {
            if can_rewrite.contains(lit)
                || rule_d_visited.contains(lit)
                || other_uses.get(lit).copied().unwrap_or(0) > 0
                || !info.neg_props.is_empty()
                || info.pos_props.is_empty()
            {
                continue;
            }
            let mut comp_lits: BTreeSet<&str> = BTreeSet::from([lit]);
            let mut comp_props: BTreeSet<&str> = BTreeSet::new();
            let mut lit_queue: Vec<&str> = vec![lit];
            let mut prop_queue: Vec<&str> = Vec::new();
            while !lit_queue.is_empty() || !prop_queue.is_empty() {
                while let Some(l) = lit_queue.pop() {
                    if let Some(li) = lit_info.get(l) {
                        for p in li.pos_props.iter().chain(li.neg_props.iter()) {
                            if comp_props.insert(p.as_str()) {
                                prop_queue.push(p.as_str());
                            }
                        }
                    }
                }
                while let Some(p) = prop_queue.pop() {
                    for nbr in rbox_undirected.get(p).into_iter().flatten() {
                        if comp_props.insert(nbr.as_str()) {
                            prop_queue.push(nbr.as_str());
                        }
                    }
                    for &l2 in prop_to_lits.get(p).into_iter().flatten() {
                        if comp_lits.insert(l2) {
                            lit_queue.push(l2);
                        }
                    }
                }
            }
            rule_d_visited.extend(comp_lits.iter().copied());
            let lits_ok = comp_lits.iter().all(|&l| {
                other_uses.get(l).copied().unwrap_or(0) == 0
                    && lit_info.get(l).is_some_and(|li| li.neg_props.is_empty())
            });
            let props_ok = lits_ok
                && comp_props.iter().all(|&q| {
                    !top_super_props.contains(q)
                        && q != BOTTOM_DATA_PROPERTY
                        && !disjoint_props.contains(q)
                        && !walk.non_func_counted.contains(q)
                        && !walk.fixed.contains(q)
                        && !neg_any_props.contains(q)
                });
            if props_ok {
                let mut common = Some(everything());
                'ranges_d: for &q in &comp_props {
                    for &idx in uses_by_prop.get(q).into_iter().flatten() {
                        common = match (
                            common.take(),
                            usable_core(&walk.uses[idx], &all_weakening, false),
                        ) {
                            (Some(have), Some(c)) => Some(have.intersection(&c).copied().collect()),
                            _ => None,
                        };
                        if common.as_ref().is_none_or(BTreeSet::is_empty) {
                            break 'ranges_d;
                        }
                    }
                }
                if common.is_some_and(|c| !c.is_empty()) {
                    can_rewrite.extend(comp_lits);
                }
            }
        }
        for c in &candidates {
            if can_rewrite.contains(c.resolved_lit.as_str()) {
                values += 1;
                value_types.insert(c.raw_datatype.clone());
                if total_uses.get(&c.resolved_lit).copied().unwrap_or(0) > 1 {
                    shared += 1;
                }
                let replacement = if c.is_pos {
                    let rdfs = resolve_rdfs(&mut rdfs_cache, &axioms, &walk.names.prefixes);
                    format!(
                        "ClassAssertion(DataSomeValuesFrom({} {rdfs}) {})",
                        c.property, c.individual
                    )
                } else if !c.individual.starts_with("_:") {
                    if let Some(ind_iri) = walk.names.full(c.individual) {
                        if declared_individuals.insert(ind_iri) {
                            format!("Declaration(NamedIndividual({}))", c.individual)
                        } else {
                            String::new()
                        }
                    } else {
                        String::new()
                    }
                } else {
                    String::new()
                };
                edits.push((c.start, c.end, replacement));
            } else {
                walk.fixed.insert(c.prop_iri.clone());
            }
        }
    }
    let mut ranges = 0usize;
    for occurrence in &walk.occurrences {
        if all_weakening[occurrence.iri.as_str()] {
            let rdfs = resolve_rdfs(&mut rdfs_cache, &axioms, &walk.names.prefixes);
            edits.push((occurrence.start, occurrence.end, rdfs.to_string()));
            ranges += 1;
        }
    }
    // Ranges that cannot matter, per linked set of data properties.
    let mut relaxed = 0usize;
    if !ranges_only && !reads_values && walk.demand < 30_000 {
        let mut group: BTreeMap<String, String> = BTreeMap::new();
        fn find(group: &mut BTreeMap<String, String>, name: &str) -> String {
            let parent = group.entry(name.to_string()).or_insert_with(|| name.to_string()).clone();
            if parent == name { return parent; }
            let root = find(group, &parent);
            group.insert(name.to_string(), root.clone());
            root
        }
        let top_involved = linked.iter().any(|(a, b)| a == TOP_DATA_PROPERTY || b == TOP_DATA_PROPERTY)
            || walk.uses.iter().any(|u| u.property == TOP_DATA_PROPERTY)
            || walk.fixed.contains(TOP_DATA_PROPERTY)
            || walk.counted.contains(TOP_DATA_PROPERTY);
        if !top_involved {
            for (a, b) in &linked {
                let (ra, rb) = (find(&mut group, a), find(&mut group, b));
                if ra != rb { group.insert(ra, rb); }
            }
            // Per group: usable, and the datatypes common to all its ranges.
            let mut state: BTreeMap<String, Option<BTreeSet<&'static str>>> = BTreeMap::new();
            let fixed: Vec<String> = walk.fixed.iter().cloned().collect();
            for property in &fixed {
                let root = find(&mut group, property);
                state.insert(root, None);
            }
            for i in 0..walk.uses.len() {
                let root = find(&mut group, &walk.uses[i].property);
                let usable = walk.uses[i].weakening
                    && walk.uses[i].unknown.iter().all(|d| all_weakening.get(d.as_str()).copied().unwrap_or(false));
                let core = if usable { walk.uses[i].core.clone() } else { None };
                let entry = state.entry(root).or_insert_with(|| Some(everything()));
                *entry = match (entry.take(), core) {
                    (Some(have), Some(core)) => Some(have.intersection(&core).copied().collect()),
                    _ => None,
                };
            }
            // Groups in which no axiom counts values: each property with its
            // super-properties needs a common datatype, not the whole group.
            let counted: BTreeSet<String> = walk.counted.iter().cloned().collect::<Vec<_>>().iter()
                .map(|p| find(&mut group, p)).collect();
            let fixed_roots: BTreeSet<String> = fixed.iter().map(|p| find(&mut group, p)).collect();
            let mut usable_use: Vec<Option<BTreeSet<&'static str>>> = Vec::new();
            let mut by_property: BTreeMap<String, Vec<usize>> = BTreeMap::new();
            for i in 0..walk.uses.len() {
                let usable = walk.uses[i].weakening
                    && walk.uses[i].unknown.iter().all(|d| all_weakening.get(d.as_str()).copied().unwrap_or(false));
                usable_use.push(if usable { walk.uses[i].core.clone() } else { None });
                by_property.entry(walk.uses[i].property.clone()).or_default().push(i);
            }
            let members: Vec<String> = group.keys().cloned().chain(walk.uses.iter().map(|u| u.property.clone())).collect();
            let mut chain_ok: BTreeMap<String, bool> = BTreeMap::new();
            for property in &members {
                let root = find(&mut group, property);
                if counted.contains(&root) || fixed_roots.contains(&root) { continue; }
                let mut seen: BTreeSet<&str> = BTreeSet::from([property.as_str()]);
                let mut todo = vec![property.as_str()];
                let mut common = Some(everything());
                while let Some(p) = todo.pop() {
                    for &i in by_property.get(p).into_iter().flatten() {
                        common = match (common.take(), &usable_use[i]) {
                            (Some(have), Some(core)) => Some(have.intersection(core).copied().collect()),
                            _ => None,
                        };
                    }
                    for q in above.get(p).into_iter().flatten() {
                        if seen.insert(q) { todo.push(q); }
                    }
                }
                let ok = common.is_some_and(|c| !c.is_empty());
                *chain_ok.entry(root).or_insert(true) &= ok;
            }
            for (root, ok) in chain_ok {
                if ok { state.insert(root, Some(everything())); }
            }
            for i in 0..walk.uses.len() {
                let root = find(&mut group, &walk.uses[i].property);
                if state.get(&root).is_some_and(|common| common.as_ref().is_some_and(|c| !c.is_empty())) {
                    let already = &text[walk.uses[i].start..walk.uses[i].end];
                    if walk.names.full(already).as_deref() == Some(RDFS_LITERAL) { continue; }
                    let rdfs = resolve_rdfs(&mut rdfs_cache, &axioms, &walk.names.prefixes);
                    edits.push((walk.uses[i].start, walk.uses[i].end, rdfs.to_string()));
                    relaxed += 1;
                }
            }
        }
    }
    if ranges_only {
        walk.unions.clear();
    }
    let unions = walk.unions.len();
    edits.extend(walk.unions.drain(..));
    if edits.is_empty() { return None; }
    edits.sort();
    let is_atom_byte = |b: u8| {
        !matches!(
            b,
            b' ' | b'\t' | b'\n' | b'\r' | b'(' | b')' | b'<' | b'>' | b'"' | b'#' | b'=' | b'^'
        )
    };
    let mut out = String::with_capacity(text.len());
    let mut copied = 0;
    for (start, end, replacement) in edits {
        if start < copied { continue; }
        out.push_str(&text[copied..start]);
        if !replacement.is_empty() {
            if out.as_bytes().last().copied().is_some_and(is_atom_byte)
                && replacement.as_bytes().first().copied().is_some_and(is_atom_byte)
            {
                out.push(' ');
            }
            out.push_str(&replacement);
            if replacement.as_bytes().last().copied().is_some_and(is_atom_byte)
                && text.as_bytes().get(end).copied().is_some_and(is_atom_byte)
            {
                out.push(' ');
            }
        }
        copied = end;
    }
    out.push_str(&text[copied..]);
    if values > 0 {
        let types: Vec<String> = value_types.into_iter().take(4).collect();
        let mut note = format!(
            "read {values} data property assertion(s) with a value of a datatype outside OWL 2 ({}) as an unknown value",
            types.join(", "));
        if shared > 0 {
            note.push_str(&format!("; {shared} of them share their value with another axiom, which is not used"));
        }
        notes.push(note);
    }
    if std::env::var_os("KM_TIMING").is_some() {
        eprintln!("KM_TIMING free datatypes: {ranges} range occurrence(s) read as rdfs:Literal, {values} value(s) read as unknown, \
            {relaxed} range(s) that cannot matter replaced, {unions} union(s) reduced");
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rewritten(body: &str) -> (Option<String>, Vec<String>) {
        let mut notes = Vec::new();
        let out = encode(&format!("Prefix(:=<urn:t#>) Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>) \
            Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>) Ontology(<urn:t> {body})"), &mut notes);
        (out, notes)
    }

    /// Issue #15: `rdf:langString` is not in the OWL 2 datatype map. It was
    /// listed as known here, so the rewrite left it in place.
    #[test]
    fn rdf_langstring_in_a_weakening_position_becomes_the_top_range() {
        let ls = "<http://www.w3.org/1999/02/22-rdf-syntax-ns#langString>";
        let (out, _) = rewritten(&format!("SubClassOf(:Modifier ObjectOneOf(:i1 :i2 :i3 :i4 :i5 :i6 :i7)) \
            SubClassOf(:Form DataMinCardinality(1 :writtenRep {ls}))"));
        let out = out.expect("rewritten");
        assert!(out.contains("DataMinCardinality(1 :writtenRep rdfs:Literal)"), "{out}");
        // On both sides it is neither widened nor narrowed: left for the
        // engines, which answer exactly or refuse.
        let (out, _) = rewritten(&format!("SubClassOf(:Form DataMinCardinality(1 :p {ls})) \
            SubClassOf(DataSomeValuesFrom(:p {ls}) :B)"));
        assert!(out.is_none_or(|out| out.contains("langString")));
    }

    /// The rewrite for the modes that print more than the class taxonomy:
    /// only the unknown datatype in weakening positions changes.
    #[test]
    fn ranges_only_widens_the_unknown_datatype_and_nothing_else() {
        let body = "DataPropertyRange(:p xsd:date) DataPropertyRange(:r xsd:integer) \
            SubClassOf(:A DataAllValuesFrom(:q DataUnionOf(xsd:integer xsd:int))) \
            DataPropertyAssertion(:p :a \"x\") DataPropertyAssertion(:s :a \"2020-01-01\"^^xsd:date)";
        let text = format!("Prefix(:=<urn:t#>) Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>) \
            Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>) Ontology(<urn:t> {body})");
        let out = encode_ranges(&text, &mut Vec::new()).expect("rewritten");
        assert_eq!(out, text.replace("DataPropertyRange(:p xsd:date)", "DataPropertyRange(:p rdfs:Literal)"));
        // The full rewrite also reads the value of the unknown datatype as an
        // unknown value; this one keeps every assertion.
        let full = encode(&text, &mut Vec::new()).expect("rewritten");
        assert!(full.contains("ClassAssertion(DataSomeValuesFrom(:s rdfs:Literal) :a)"), "{full}");
        // An occurrence that does not weaken: nothing changes.
        let both = text.replace("DataPropertyRange(:r xsd:integer)", "SubClassOf(DataSomeValuesFrom(:r xsd:date) :A)");
        assert!(encode_ranges(&both, &mut Vec::new()).is_none());
    }

    /// One list decides what is a datatype of the OWL 2 map: the names of
    /// RDF 1.1 and XSD 1.1 that OWL 2 does not have are unknown, like a user
    /// datatype, and every name of the map is known.
    #[test]
    fn names_outside_the_owl2_map_are_unknown() {
        const XSD: &str = "http://www.w3.org/2001/XMLSchema#";
        const RDF: &str = "http://www.w3.org/1999/02/22-rdf-syntax-ns#";
        for local in ["langString", "HTML", "JSON", "dirLangString", "List", "Property"] {
            let iri = format!("{RDF}{local}");
            assert!(!owl2_datatype(&iri), "{iri}");
            assert!(owl2_partition(&iri).is_none(), "{iri}");
        }
        for local in ["date", "time", "gYear", "gMonth", "gDay", "gYearMonth", "gMonthDay", "duration",
            "dayTimeDuration", "yearMonthDuration", "QName", "NOTATION", "ID", "IDREF", "IDREFS", "ENTITY",
            "ENTITIES", "NMTOKENS", "anySimpleType", "anyAtomicType", "anyType", "precisionDecimal", "integers"] {
            let iri = format!("{XSD}{local}");
            assert!(!owl2_datatype(&iri), "{iri}");
            assert!(owl2_partition(&iri).is_none(), "{iri}");
            let (out, _) = rewritten(&format!("SubClassOf(:A DataMinCardinality(1 :p <{iri}>))"));
            assert!(out.is_some_and(|out| out.contains("DataMinCardinality(1 :p rdfs:Literal)")), "{iri}");
        }
        for (iri, _) in CONTAINS {
            assert!(owl2_datatype(iri), "{iri}");
        }
        for iri in ["http://www.w3.org/2001/XMLSchema#boolean", "http://www.w3.org/2001/XMLSchema#byte",
            "http://www.w3.org/2001/XMLSchema#unsignedByte", "http://www.w3.org/2000/01/rdf-schema#Literal"] {
            assert!(owl2_datatype(iri), "{iri}");
        }
    }

    #[test]
    fn a_datatype_in_weakening_positions_becomes_the_top_range() {
        let (out, _) = rewritten("DataPropertyRange(:p xsd:date) SubClassOf(:A DataSomeValuesFrom(:q xsd:date)) \
            SubClassOf(:A DataAllValuesFrom(:q DataUnionOf(xsd:date xsd:integer))) DataPropertyRange(:r xsd:integer) \
            DataPropertyAssertion(:q :a \"x\") DataPropertyAssertion(:r :a \"3\"^^xsd:integer)");
        let out = out.unwrap();
        assert!(out.contains("DataPropertyRange(:p rdfs:Literal)"), "{out}");
        assert!(out.contains("DataSomeValuesFrom(:q rdfs:Literal)"), "{out}");
        assert!(out.contains("DataUnionOf(rdfs:Literal xsd:integer)"), "{out}");
        assert!(out.contains("DataPropertyRange(:r xsd:integer)"), "{out}");
    }

    #[test]
    fn a_datatype_with_another_occurrence_is_left_alone() {
        for other in [
            "SubClassOf(DataSomeValuesFrom(:q xsd:date) :A)",
            "EquivalentClasses(:A DataSomeValuesFrom(:q xsd:date))",
            "SubClassOf(:A DataMaxCardinality(1 :q xsd:date))",
            "SubClassOf(:A DataSomeValuesFrom(:q DataComplementOf(xsd:date)))",
            "SubClassOf(:A ObjectComplementOf(DataSomeValuesFrom(:q xsd:date)))",
        ] {
            let (out, _) = rewritten(&format!("DataPropertyRange(:p xsd:date) {other}"));
            assert!(out.is_none(), "{other}: {out:?}");
        }
        // Two antitone steps weaken again; a defined datatype is not unknown.
        let (out, _) = rewritten("SubClassOf(DataAllValuesFrom(:q DataComplementOf(xsd:date)) :A)");
        assert!(out.unwrap().contains("DataComplementOf(rdfs:Literal)"));
        let (out, _) = rewritten("SubClassOf(ObjectComplementOf(DataSomeValuesFrom(:q xsd:date)) ObjectComplementOf(:A))");
        assert!(out.unwrap().contains("DataSomeValuesFrom(:q rdfs:Literal)"));
        let (out, _) = rewritten("DatatypeDefinition(:d xsd:integer) DataPropertyRange(:p :d)");
        assert!(out.is_none());
    }

    #[test]
    fn a_value_of_an_unknown_datatype_becomes_an_unknown_value() {
        let (out, notes) = rewritten("DataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date) \
            DataPropertyAssertion(:p :b \"3\"^^xsd:integer) NegativeDataPropertyAssertion(:p :c \"x\"^^:mine)");
        let out = out.unwrap();
        assert!(out.contains("ClassAssertion(DataSomeValuesFrom(:p rdfs:Literal) :a)"), "{out}");
        assert!(out.contains("DataPropertyAssertion(:p :b \"3\"^^xsd:integer)"), "{out}");
        assert!(!out.contains(":mine"), "{out}");
        assert_eq!(notes.len(), 1);
        assert!(!notes[0].contains("share"), "{notes:?}");
        let (_, notes) = rewritten("DataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date) \
            DataPropertyAssertion(:p :b \"2020-01-01\"^^xsd:date)");
        assert!(notes[0].contains("2 of them share"), "{notes:?}");
    }

    #[test]
    fn values_stay_where_a_key_or_a_rule_reads_them() {
        let (out, _) = rewritten("DataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date) HasKey(:A () (:p))");
        assert!(out.is_none());
        let (out, _) = rewritten("DataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date) \
            DLSafeRule(Body(DataPropertyAtom(:p Variable(:x) Variable(:v))) Head(ClassAtom(:A Variable(:x))))");
        assert!(out.is_none());
    }

    #[test]
    fn ranges_that_cannot_matter_are_replaced() {
        let (out, _) = rewritten("SubDataPropertyOf(:p :q) DataPropertyRange(:p xsd:dateTimeStamp) \
            DataPropertyRange(:q DataUnionOf(xsd:dateTime xsd:dateTimeStamp)) \
            SubClassOf(:A DataSomeValuesFrom(:q xsd:dateTime)) SubClassOf(DataSomeValuesFrom(:q rdfs:Literal) :B) \
            DataPropertyRange(:n DataUnionOf(xsd:nonNegativeInteger DataOneOf(\"NA\")))");
        let out = out.unwrap();
        assert!(!out.contains("dateTime"), "{out}");
        assert!(out.contains("DataPropertyRange(:n rdfs:Literal)"), "{out}");
    }

    #[test]
    fn ranges_that_can_matter_stay() {
        for source in [
            // No common datatype.
            "SubDataPropertyOf(:p :q) DataPropertyRange(:p xsd:integer) DataPropertyRange(:q xsd:string)",
            // A named value.
            "DataPropertyRange(:p xsd:integer) DataPropertyAssertion(:p :a \"x\")",
            "DataPropertyRange(:p xsd:integer) SubClassOf(:A DataHasValue(:p \"x\"))",
            "SubDataPropertyOf(:r :p) DataPropertyRange(:p xsd:integer) DataPropertyAssertion(:r :a \"x\")",
            // A range that is read, not only imposed.
            "DataPropertyRange(:p xsd:integer) SubClassOf(DataSomeValuesFrom(:p xsd:integer) :A)",
            "DataPropertyRange(:p xsd:integer) EquivalentClasses(:A DataAllValuesFrom(:p xsd:integer))",
            // Few values, facets, complements.
            "DataPropertyRange(:p xsd:boolean)",
            "DataPropertyRange(:p DatatypeRestriction(xsd:integer xsd:minInclusive \"1\"^^xsd:integer))",
            "DataPropertyRange(:p DataComplementOf(xsd:integer))",
            "DataPropertyRange(:p DataOneOf(\"a\" \"b\"))",
            // A key.
            "DataPropertyRange(:p xsd:integer) HasKey(:A () (:p))",
        ] {
            let (out, _) = rewritten(source);
            assert!(out.is_none(), "{source}: {out:?}");
        }
        // Disjoint properties are one set: both ranges must share a datatype.
        // where an axiom counts their values.
        let (out, _) = rewritten("DisjointDataProperties(:p :q) FunctionalDataProperty(:p) \
            DataPropertyRange(:p xsd:integer) DataPropertyRange(:q xsd:string)");
        assert!(out.is_none());
        let (out, _) = rewritten("DisjointDataProperties(:p :q) FunctionalDataProperty(:p) \
            DataPropertyRange(:p xsd:integer) DataPropertyRange(:q xsd:int)");
        assert!(out.is_some());
    }

    #[test]
    fn without_counting_only_each_chain_of_super_properties_needs_a_common_datatype() {
        let source = "SubDataPropertyOf(:p :top) SubDataPropertyOf(:q :top) \
            DataPropertyRange(:p DataUnionOf(xsd:nonNegativeInteger DataOneOf(\"NA\"))) DataPropertyRange(:q xsd:string)";
        let (out, _) = rewritten(source);
        let out = out.unwrap();
        assert!(out.contains("DataPropertyRange(:p rdfs:Literal)") && out.contains("DataPropertyRange(:q rdfs:Literal)"), "{out}");
        // A count on the common super-property can force one value into both ranges.
        for counting in ["FunctionalDataProperty(:top)", "SubClassOf(:A DataMaxCardinality(1 :top))",
            "SubClassOf(DataMinCardinality(2 :top) :A)"] {
            let (out, _) = rewritten(&format!("{source} {counting}"));
            assert!(out.is_none(), "{counting}: {out:?}");
        }
        // A chain without a common datatype.
        let (out, _) = rewritten("SubDataPropertyOf(:p :top) DataPropertyRange(:p xsd:integer) DataPropertyRange(:top xsd:string)");
        assert!(out.is_none());
    }

    #[test]
    fn a_union_member_inside_another_member_is_removed() {
        let (out, _) = rewritten("SubClassOf(:A DataAllValuesFrom(:p DataUnionOf(xsd:dateTime xsd:dateTimeStamp))) \
            DataPropertyAssertion(:p :a \"2020-01-01T00:00:00\"^^xsd:dateTime) \
            DataPropertyRange(:q DataUnionOf(xsd:integer xsd:string xsd:int)) DataPropertyAssertion(:q :a \"x\")");
        let out = out.unwrap();
        assert!(out.contains("DataAllValuesFrom(:p xsd:dateTime)"), "{out}");
        assert!(out.contains("DataPropertyRange(:q DataUnionOf(xsd:integer xsd:string))"), "{out}");
    }

    #[test]
    fn rule_data_property_atom_blocks_range_and_data_all_relaxation() {
        for source in [
            // A16-4b: direct ground Head(DataPropertyAtom) with conflicting DataPropertyRange
            "DataPropertyRange(:dp2 xsd:string) DLSafeRule(Body() Head(DataPropertyAtom(:dp2 :b \"3\"^^xsd:integer)))",
            // A16-4c: ground Head(DataPropertyAtom) with conflicting DataAllValuesFrom
            "ClassAssertion(:A :b) SubClassOf(:A DataAllValuesFrom(:dp2 xsd:string)) \
             DLSafeRule(Body() Head(DataPropertyAtom(:dp2 :b \"3\"^^xsd:integer)))",
            // Body(DataPropertyAtom) with a ground literal
            "DataPropertyRange(:dp2 xsd:string) \
             DLSafeRule(Body(DataPropertyAtom(:dp2 Variable(:x) \"3\"^^xsd:integer)) Head(ClassAtom(:A Variable(:x))))",
            // Linked via SubDataPropertyOf
            "SubDataPropertyOf(:dp1 :dp2) DataPropertyRange(:dp2 xsd:string) \
             DLSafeRule(Body() Head(DataPropertyAtom(:dp1 :b \"3\"^^xsd:integer)))",
            // Unknown axiom or Import forces fail-closed bail
            "Import(<urn:other>) DataPropertyRange(:p xsd:integer)",
            "DLSafeRule(Body(FutureRuleAtom(:x)) Head()) DataPropertyRange(:p xsd:integer)",
        ] {
            let (out, _) = rewritten(source);
            assert!(out.is_none(), "must not relax {source}: {out:?}");
        }
    }

    fn rewritten_owl(body: &str) -> (Option<String>, Vec<String>) {
        let mut notes = Vec::new();
        let out = encode(
            &format!(
                "Prefix(:=<urn:t#>) Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>) \
                 Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>) \
                 Prefix(owl:=<http://www.w3.org/2002/07/owl#>) Ontology(<urn:t> {body})"
            ),
            &mut notes,
        );
        (out, notes)
    }

    #[test]
    fn conservative_gate_blocks_unsound_shared_and_top_unknown_literals() {
        for source in [
            // a58 OLDER #2a (spelling mismatch) & #2b (same spelling)
            "DataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date) \
             NegativeDataPropertyAssertion(:p :a \"2020-01-01\"^^<http://www.w3.org/2001/XMLSchema#date>)",
            "DataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date) \
             NegativeDataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date)",
            // Positive on sub-property, negative on super-property
            "SubDataPropertyOf(:r :p) DataPropertyAssertion(:r :a \"2020-01-01\"^^xsd:date) \
             NegativeDataPropertyAssertion(:p :b \"2020-01-01\"^^xsd:date)",
            // DisjointDataProperties (distinct operands)
            "DisjointDataProperties(:p :q) DataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date) \
             DataPropertyAssertion(:q :b \"2020-01-01\"^^<http://www.w3.org/2001/XMLSchema#date>)",
            // Occurrence outside assertions (DataHasValue, DataOneOf)
            "DataPropertyAssertion(:p :a \"v\"^^:myDt) \
             ClassAssertion(ObjectComplementOf(DataHasValue(:p \"v\"^^<urn:t#myDt>)) :a)",
            "DataPropertyAssertion(:p :a \"v\"^^:myDt) \
             DataPropertyRange(:q DataOneOf(\"v\"^^:myDt))",
            // Negative assertion on owl:topDataProperty or super-property of it (even unique)
            "NegativeDataPropertyAssertion(owl:topDataProperty :a \"2020-01-01\"^^xsd:date)",
            "SubDataPropertyOf(owl:topDataProperty :p) \
             NegativeDataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date)",
            // Shared positive on owl:bottomDataProperty / sub-property of it
            "SubDataPropertyOf(:p owl:bottomDataProperty) \
             DataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date) \
             DataPropertyAssertion(:p :b \"2020-01-01\"^^xsd:date)",
            // a65 OLDER #1: singleton DataOneOf / DataAllValuesFrom / singleton facet
            "DataPropertyRange(:p DataOneOf(\"1\"^^xsd:integer)) \
             DataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date) \
             DataPropertyAssertion(:q :b \"2020-01-01\"^^xsd:date) \
             NegativeDataPropertyAssertion(:q :b \"1\"^^xsd:integer)",
            "DataPropertyRange(:p DatatypeRestriction(xsd:integer xsd:minInclusive \"1\"^^xsd:integer xsd:maxInclusive \"1\"^^xsd:integer)) \
             DataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date) \
             DataPropertyAssertion(:q :b \"2020-01-01\"^^xsd:date)",
            // a65 OLDER #2: union-oneof intersection with string on :p + DataOneOf on :q
            "DataPropertyRange(:p DataUnionOf(xsd:integer DataOneOf(\"foo\"^^xsd:string))) \
             DataPropertyRange(:p xsd:string) DataPropertyRange(:q DataOneOf(\"bar\"^^xsd:string)) \
             DataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date) \
             DataPropertyAssertion(:q :b \"2020-01-01\"^^xsd:date)",
            // a65 OLDER #3: negated DataMinCardinality(2) / SubClassOf(DataMinCardinality(2) Nothing)
            "ClassAssertion(ObjectComplementOf(DataMinCardinality(2 :p rdfs:Literal)) :a) \
             DataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date) \
             DataPropertyAssertion(:p :b \"2020-01-01\"^^xsd:date) \
             DataPropertyAssertion(:p :a \"1\"^^xsd:integer) \
             DataPropertyAssertion(:p :b \"2\"^^xsd:integer)",
            "SubClassOf(DataMinCardinality(2 :p rdfs:Literal) owl:Nothing) \
             DataPropertyAssertion(:p :a \"v1\"^^:myDt) DataPropertyAssertion(:p :a \"v2\"^^:myDt) \
             DataPropertyAssertion(:q :b \"v1\"^^:myDt) NegativeDataPropertyAssertion(:q :b \"v2\"^^:myDt)",
            // Cross-property disjoint ranges
            "DataPropertyRange(:p xsd:integer) DataPropertyRange(:q xsd:string) \
             DataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date) \
             DataPropertyAssertion(:q :b \"2020-01-01\"^^xsd:date)",
            // Functional equating with OWL 2 literals (r4_func_free_cx)
            "FunctionalDataProperty(:p) FunctionalDataProperty(:q) \
             DataPropertyAssertion(:p :a \"v\"^^:myDt) DataPropertyAssertion(:p :a \"1\"^^xsd:integer) \
             DataPropertyAssertion(:q :b \"v\"^^:myDt) DataPropertyAssertion(:q :b \"2\"^^xsd:integer)",
            // Functional equating two unknown literals into pos/neg clash
            "FunctionalDataProperty(:p) \
             DataPropertyAssertion(:p :a \"v1\"^^:myDt) DataPropertyAssertion(:p :a \"v2\"^^:myDt) \
             DataPropertyAssertion(:q :b \"v1\"^^:myDt) NegativeDataPropertyAssertion(:q :b \"v2\"^^:myDt)",
            // Finite datatype (xsd:short) with shared literal + negative OWL 2 assertion
            "DataPropertyRange(:p xsd:short) \
             DataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date) \
             DataPropertyAssertion(:p :b \"2020-01-01\"^^xsd:date) \
             NegativeDataPropertyAssertion(:p :a \"0\"^^xsd:short)",
            // DataHasValue on property of shared literal
            "SubClassOf(DataHasValue(:p \"1\"^^xsd:integer) :C) \
             DataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date) \
             DataPropertyAssertion(:p :b \"2020-01-01\"^^xsd:date)",
            // Non-weakening range on property of shared literal
            "DataPropertyRange(:p xsd:integer) SubClassOf(DataSomeValuesFrom(:p xsd:integer) :A) \
             DataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date) \
             DataPropertyAssertion(:p :b \"2020-01-01\"^^xsd:date)",
            // Non-weakening unknown datatype range on property of shared literal (kills MA09):
            // `:u` appears in a non-weakening position elsewhere so it stays unrewritten.
            "DataPropertyRange(:p :u) SubClassOf(DataSomeValuesFrom(:q :u) :C) \
             DataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date) \
             DataPropertyAssertion(:p :b \"2020-01-01\"^^xsd:date)",
            // Rule D rejects functional component when a sub-property has OWL 2 assertion
            "FunctionalDataProperty(:p) SubDataPropertyOf(:sub :p) \
             DataPropertyAssertion(:sub :a \"1\"^^xsd:integer) \
             DataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date) \
             DataPropertyAssertion(:p :b \"2020-01-01\"^^xsd:date)",
            // Rule D rejects functional component when ranges across linked literals clash
            "FunctionalDataProperty(:p) FunctionalDataProperty(:q) \
             DataPropertyRange(:p xsd:integer) DataPropertyRange(:q xsd:string) \
             DataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date) \
             DataPropertyAssertion(:q :b \"2020-01-01\"^^xsd:date)",
            // Rule D rejects pure-unknown component with DataMinCardinality(2) or DataMaxCardinality(0)
            "ClassAssertion(DataMinCardinality(2 :p rdfs:Literal) :a) \
             DataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date) \
             DataPropertyAssertion(:p :b \"2020-01-01\"^^xsd:date)",
            "ClassAssertion(DataMaxCardinality(0 :p rdfs:Literal) :a) \
             DataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date) \
             DataPropertyAssertion(:p :b \"2020-01-01\"^^xsd:date)",
        ] {
            let (out, notes) = rewritten_owl(source);
            assert!(
                out.is_none(),
                "conservative gate must leave unsound/hazardous input untouched:\n  source={source}\n  out={out:?}\n  notes={notes:?}"
            );
        }
    }

    #[test]
    fn conservative_gate_rewrites_provably_exact_shapes_identically_to_base() {
        // Rule A: distinct single-occurrence unknown literals even under FunctionalDataProperty + OWL 2 literal
        let (out, notes) = rewritten_owl(
            "FunctionalDataProperty(:p) \
             DataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date) \
             DataPropertyAssertion(:p :b \"2020-01-02\"^^xsd:date) \
             DataPropertyAssertion(:p :c \"1\"^^xsd:integer)",
        );
        let out = out.expect("single-use literals must rewrite under Rule A");
        assert!(out.contains("ClassAssertion(DataSomeValuesFrom(:p rdfs:Literal) :a)"), "{out}");
        assert!(out.contains("ClassAssertion(DataSomeValuesFrom(:p rdfs:Literal) :b)"), "{out}");
        assert!(out.contains("DataPropertyAssertion(:p :c \"1\"^^xsd:integer)"), "{out}");
        assert_eq!(notes.len(), 1);
        assert!(!notes[0].contains("share"), "{notes:?}");

        // Rule B: pure negative shared assertions with declared individuals -> empty replacement, base share note
        let (out, notes) = rewritten_owl(
            "Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b)) \
             NegativeDataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date) \
             NegativeDataPropertyAssertion(:p :b \"2020-01-01\"^^xsd:date)",
        );
        let out = out.expect("pure-negative shared literals must rewrite under Rule B");
        assert!(!out.contains("NegativeDataPropertyAssertion"), "{out}");
        assert!(notes[0].contains("2 of them share"), "{notes:?}");

        // Rule B / A: undeclared named individual preserved on dropped negative assertion, blank node not declared
        let (out, _) = rewritten_owl(
            "NegativeDataPropertyAssertion(:p :undecl \"x\"^^:myDt) \
             NegativeDataPropertyAssertion(:p _:b1 \"y\"^^:myDt)",
        );
        let out = out.expect("single-use negatives must rewrite");
        assert!(out.contains("Declaration(NamedIndividual(:undecl))"), "{out}");
        assert!(!out.contains("Declaration(NamedIndividual(_:b1))"), "{out}");

        // Rule C: shared positive on non-counting property with infinite range (and vacuous DisjointDP)
        for source in [
            "DataPropertyRange(:p xsd:string) \
             DataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date) \
             DataPropertyAssertion(:p :b \"2020-01-01\"^^xsd:date)",
            "DataPropertyRange(:p DataUnionOf(xsd:date xsd:integer)) \
             DataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date) \
             DataPropertyAssertion(:p :b \"2020-01-01\"^^xsd:date)",
            "DisjointDataProperties(:p <urn:t#p>) \
             DataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date) \
             DataPropertyAssertion(:p :b \"2020-01-01\"^^xsd:date)",
            "Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b)) \
             DataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date) \
             NegativeDataPropertyAssertion(:q :b \"2020-01-01\"^^xsd:date)",
            "SubDataPropertyOf(:p :date) DataPropertyRange(:p rdfs:Literal) DataPropertyRange(:date rdfs:Literal) \
             DataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date) \
             DataPropertyAssertion(:p :b \"2020-01-01\"^^xsd:date)",
        ] {
            let (out, notes) = rewritten_owl(source);
            let out = out.unwrap_or_else(|| panic!("Rule C must rewrite {source}"));
            assert!(!out.contains("2020-01-01"), "{source}: {out}");
            assert!(notes[0].contains("2 of them share"), "{source}: {notes:?}");
        }

        // Rule D: pure-free functional 1-value collapse (r4_func_free_cons shape)
        let (out, notes) = rewritten_owl(
            "FunctionalDataProperty(:f) DataPropertyRange(:f xsd:date) \
             DataPropertyAssertion(:f :a \"2008-03-26\"^^xsd:date) \
             DataPropertyAssertion(:f :b \"2008-03-26\"^^xsd:date) \
             DataPropertyAssertion(:f :a \"2008-03-27\"^^xsd:date)",
        );
        let out = out.expect("Rule D must rewrite pure-free functional component");
        assert!(!out.contains("xsd:date"), "{out}");
        assert!(out.contains("DataPropertyRange(:f rdfs:Literal)"), "{out}");
        assert!(notes[0].contains("read 3 data property assertion(s)"), "{notes:?}");
        assert!(notes[0].contains("2 of them share"), "{notes:?}");
    }

    #[test]
    fn verbatim_source_slices_and_rdfs_literal_substrings_are_not_corrupted() {
        // B1: DataUnionOf reduction must preserve "rdfs:Literal"^^xsd:string verbatim
        // even when <rdfs:Literal> is a declared logical class or rdfs: is rebound.
        let (out, _) = rewritten_owl(
            "Declaration(Class(<rdfs:Literal>)) \
             DataPropertyRange(:p DataUnionOf(xsd:integer xsd:int DataOneOf(\"rdfs:Literal\"^^xsd:string))) \
             DataPropertyAssertion(:p :a \"rdfs:Literal\"^^xsd:string)",
        );
        let out = out.expect("DataUnionOf must still reduce xsd:int");
        assert!(
            out.contains("DataUnionOf(xsd:integer DataOneOf(\"rdfs:Literal\"^^xsd:string))"),
            "{out}"
        );
        assert!(
            !out.contains("\"<http://www.w3.org/2000/01/rdf-schema#Literal>\""),
            "{out}"
        );

        // Rebound rdfs: prefix uses full IRI only at synthesized sites, never inside DataUnionOf literals
        // or rebound rdfs:Literal individuals (G13 rm=0).
        let mut notes = Vec::new();
        let rebound = encode(
            "Prefix(:=<urn:t#>) Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>) \
             Prefix(rdfs:=<http://example.org/rebound#>) Ontology(<urn:t> \
             Declaration(NamedIndividual(rdfs:Literal)) \
             DataPropertyRange(:p DataUnionOf(xsd:integer xsd:int DataOneOf(\"rdfs:Literal\"^^xsd:string))) \
             DataPropertyAssertion(:p :a \"rdfs:Literal\"^^xsd:string) \
             DataPropertyAssertion(:q rdfs:Literal \"2020-01-01\"^^xsd:date))",
            &mut notes,
        )
        .expect("rebound rdfs must rewrite");
        assert!(
            rebound.contains("DataUnionOf(xsd:integer DataOneOf(\"rdfs:Literal\"^^xsd:string))"),
            "{rebound}"
        );
        assert!(
            rebound.contains(
                "ClassAssertion(DataSomeValuesFrom(:q <http://www.w3.org/2000/01/rdf-schema#Literal>) rdfs:Literal)"
            ),
            "{rebound}"
        );

        // B2: full IRIs containing `rdfs:Literal` in property or individual positions
        // must never be corrupted, even when <rdfs:Literal> is declared in the document.
        let (out, _) = rewritten_owl(
            "Declaration(Class(<rdfs:Literal>)) \
             NegativeDataPropertyAssertion(:p <http://example.org/rdfs:Literal> \"2020-01-01\"^^xsd:date) \
             DataPropertyAssertion(<http://example.org/prop/rdfs:Literal> <http://example.org/ind/rdfs:Literal> \"2020-01-02\"^^xsd:date)",
        );
        let out = out.expect("B2 witnesses must rewrite cleanly");
        assert!(
            out.contains("Declaration(NamedIndividual(<http://example.org/rdfs:Literal>))"),
            "{out}"
        );
        assert!(
            out.contains(
                "ClassAssertion(DataSomeValuesFrom(<http://example.org/prop/rdfs:Literal> <http://www.w3.org/2000/01/rdf-schema#Literal>) <http://example.org/ind/rdfs:Literal>)"
            ),
            "{out}"
        );

        // Comments, string literals, and annotations mentioning <rdfs:Literal> must not
        // alter the synthesized rdfs:Literal spelling (AST-only check, no text.contains).
        let mut notes = Vec::new();
        let comment_only = encode(
            "Prefix(:=<urn:t#>) Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>) \
             Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>) Ontology(<urn:t> \
             # comment <rdfs:Literal>\n\
             Declaration(AnnotationProperty(<rdfs:Literal>)) \
             AnnotationAssertion(<rdfs:Literal> :a \"<rdfs:Literal>\") \
             DataPropertyAssertion(:q :b \"<rdfs:Literal>\"^^xsd:string) \
             DataPropertyRange(:p xsd:date))",
            &mut notes,
        )
        .expect("weakening xsd:date must rewrite");
        assert!(
            comment_only.contains("DataPropertyRange(:p rdfs:Literal)"),
            "{comment_only}"
        );

        // Logical <rdfs:Literal> (direct or via prefix alias) uses the full IRI spelling
        // across both Rewrite A (unknown range on fixed :p) and Rewrite C (relaxed OWL 2 range on :q).
        let (out, _) = rewritten_owl(
            "Declaration(Class(<rdfs:Literal>)) DataPropertyRange(:p xsd:date) \
             DataPropertyAssertion(:p :a \"1\"^^xsd:integer) DataPropertyRange(:q xsd:integer)",
        );
        let out = out.expect("logical <rdfs:Literal> must rewrite both unknown and relaxed ranges");
        assert!(
            out.contains("DataPropertyRange(:p <http://www.w3.org/2000/01/rdf-schema#Literal>)"),
            "{out}"
        );
        assert!(
            out.contains("DataPropertyRange(:q <http://www.w3.org/2000/01/rdf-schema#Literal>)"),
            "{out}"
        );
        let mut notes = Vec::new();
        let prefix_verbatim = encode(
            "Prefix(:=<urn:t#>) Prefix(a:=<rdfs:>) Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>) \
             Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>) Ontology(<urn:t> \
             Declaration(Class(a:Literal)) DataPropertyRange(:p xsd:date))",
            &mut notes,
        )
        .expect("prefix-aliased verbatim rdfs:Literal must use full IRI");
        assert!(
            prefix_verbatim.contains("DataPropertyRange(:p <http://www.w3.org/2000/01/rdf-schema#Literal>)"),
            "{prefix_verbatim}"
        );

        // Adjacent no-whitespace full IRIs replaced by rdfs:Literal must not glue tokens.
        let (out, _) = rewritten_owl(
            "DataPropertyRange(:p<http://example.org/u1>) \
             DataPropertyRange(:q DataUnionOf(<http://example.org/u1>xsd:integer)) \
             DataPropertyAssertion(:q :a \"1\"^^xsd:integer)",
        );
        let out = out.expect("adjacent full IRI unknown datatype must rewrite");
        assert!(out.contains("DataPropertyRange(:p rdfs:Literal)"), "{out}");
        assert!(out.contains("DataUnionOf(rdfs:Literal xsd:integer)"), "{out}");
    }

    #[test]
    fn range_implied_unknown_datatype_fillers_rewrite_to_literal_when_exact() {
        // Direct DataPropertyRange(p D) + DataExactCardinality(1 p D) + DataMaxCardinality(1 q D)
        let (out, notes) = rewritten(
            "DataPropertyRange(:p xsd:date) \
             DataPropertyRange(:q xsd:date) \
             SubClassOf(:A DataExactCardinality(1 :p xsd:date)) \
             SubClassOf(:B DataMaxCardinality(1 :q xsd:date)) \
             SubClassOf(DataExactCardinality(1 :p xsd:date) :C)",
        );
        let out = out.expect("range-implied fillers must rewrite to rdfs:Literal");
        assert!(notes.is_empty(), "{notes:?}");
        assert!(!out.contains("xsd:date"), "{out}");
        assert!(out.contains("DataExactCardinality(1 :p rdfs:Literal)"), "{out}");
        assert!(out.contains("DataMaxCardinality(1 :q rdfs:Literal)"), "{out}");

        // Inherited via SubDataPropertyOf(sub sup) and EquivalentDataProperties
        let (out, _) = rewritten(
            "SubDataPropertyOf(:sub :mid) \
             EquivalentDataProperties(:mid :sup) \
             DataPropertyRange(:sup xsd:date) \
             SubClassOf(:A DataExactCardinality(1 :sub xsd:date))",
        );
        let out = out.expect("super-property DataPropertyRange must imply sub-property filler");
        assert!(!out.contains("xsd:date"), "{out}");

        // Inherited via owl:topDataProperty range
        let (out, _) = rewritten(
            "DataPropertyRange(<http://www.w3.org/2002/07/owl#topDataProperty> xsd:date) \
             SubClassOf(:A DataMaxCardinality(1 :p xsd:date))",
        );
        let out = out.expect("topDataProperty range must imply filler");
        assert!(!out.contains("xsd:date"), "{out}");

        // Negative: reversed SubDataPropertyOf direction must NOT rewrite
        let (out, _) = rewritten(
            "SubDataPropertyOf(:sub :sup) \
             DataPropertyRange(:sub xsd:date) \
             SubClassOf(:A DataExactCardinality(1 :sup xsd:date))",
        );
        assert!(out.is_none(), "sub-property range must not imply super-property filler: {out:?}");

        // Negative: unrelated property without range must NOT rewrite
        let (out, _) = rewritten(
            "DataPropertyRange(:p xsd:date) \
             SubClassOf(:A DataExactCardinality(1 :p xsd:date)) \
             SubClassOf(:B DataMaxCardinality(1 :r xsd:date))",
        );
        assert!(out.is_none(), "uncovered non-weakening use on :r must block rewrite: {out:?}");

        // Negative: DataComplementOf / DatatypeRestriction / DataUnionOf range must NOT rewrite
        for bad in [
            "DataPropertyRange(:p DataComplementOf(xsd:date)) SubClassOf(:A DataMaxCardinality(1 :p xsd:date))",
            "DataPropertyRange(:p xsd:date) SubClassOf(:A DataMinCardinality(1 :p DataComplementOf(xsd:date)))",
            "DataPropertyRange(:p xsd:date) SubClassOf(:A DataMaxCardinality(1 :p DatatypeRestriction(xsd:date xsd:minInclusive \"2020-01-01\"^^xsd:date)))",
            "DataPropertyRange(:p DataUnionOf(xsd:date xsd:integer)) SubClassOf(:A DataMaxCardinality(1 :p xsd:date))",
        ] {
            let (out, _) = rewritten(bad);
            assert!(out.is_none(), "must fail closed on `{bad}`: {out:?}");
        }
    }

    #[test]
    fn rdfs_literal_assertions_and_disjoint_qualified_counting_rule_c() {
        // PGHDPROV shape: shared ""^^rdfs:Literal across properties with rdfs:Literal
        // range and DataExactCardinality(1 :dataSource xsd:string) rewrites via Rule C
        // (fresh v* in xsd:integer, disjoint from xsd:string).
        let (out, notes) = rewritten_owl(
            "DataPropertyRange(:dataSource rdfs:Literal) \
             DataPropertyRange(:name rdfs:Literal) \
             SubClassOf(:PGHD DataExactCardinality(1 :dataSource xsd:string)) \
             ClassAssertion(:PGHD :bp1) \
             DataPropertyAssertion(:dataSource :bp1 \"\"^^rdfs:Literal) \
             DataPropertyAssertion(:name :bp1 \"\"^^rdfs:Literal) \
             DataPropertyAssertion(:name :pat1 \"\")",
        );
        let out = out.expect("PGHDPROV shape must rewrite via disjoint-partition Rule C");
        assert!(
            out.contains("ClassAssertion(DataSomeValuesFrom(:dataSource rdfs:Literal) :bp1)"),
            "{out}"
        );
        assert!(
            out.contains("ClassAssertion(DataSomeValuesFrom(:name rdfs:Literal) :bp1)"),
            "{out}"
        );
        assert!(out.contains("DataPropertyAssertion(:name :pat1 \"\")"), "{out}");
        assert!(!out.contains("\"\"^^rdfs:Literal"), "{out}");
        assert!(notes[0].contains("2 of them share"), "{notes:?}");

        // Same literal spelled with abbreviated and full rdfs:Literal IRI unifies.
        let (out, notes) = rewritten_owl(
            "DataPropertyRange(:p rdfs:Literal) \
             SubClassOf(:A DataExactCardinality(1 :p xsd:string)) \
             DataPropertyAssertion(:p :a \"\"^^rdfs:Literal) \
             DataPropertyAssertion(:p :b \"\"^^<http://www.w3.org/2000/01/rdf-schema#Literal>)",
        );
        let out = out.expect("dual rdfs:Literal spellings must unify and rewrite");
        assert!(!out.contains("\"\"^^"), "{out}");
        assert!(notes[0].contains("2 of them share"), "{notes:?}");

        // Sound blocks: range + counting in same partition, unqualified counting,
        // functional + counting, DataHasValue/other_uses, pos+neg clash on rdfs:Literal.
        for blocked in [
            // Range xsd:string + DataExactCardinality(1 :p xsd:string) -> empty T!
            "DataPropertyRange(:p xsd:string) \
             SubClassOf(:A DataExactCardinality(1 :p xsd:string)) \
             DataPropertyAssertion(:p :a \"\"^^rdfs:Literal) \
             DataPropertyAssertion(:p :b \"\"^^rdfs:Literal)",
            // Range xsd:string + DataExactCardinality(1 :p rdf:PlainLiteral) -> same String partition!
            "DataPropertyRange(:p xsd:string) \
             SubClassOf(:A DataExactCardinality(1 :p <http://www.w3.org/1999/02/22-rdf-syntax-ns#PlainLiteral>)) \
             DataPropertyAssertion(:p :a \"\"^^rdfs:Literal) \
             DataPropertyAssertion(:p :b \"\"^^rdfs:Literal)",
            // Unqualified DataExactCardinality(1 :p) -> forbids Rule C!
            "SubClassOf(:A DataExactCardinality(1 :p)) \
             DataPropertyAssertion(:p :a \"\"^^rdfs:Literal) \
             DataPropertyAssertion(:p :b \"\"^^rdfs:Literal)",
            // rdfs:Literal-qualified DataMaxCardinality(1 :p rdfs:Literal) -> forbids Rule C!
            "SubClassOf(:A DataMaxCardinality(1 :p rdfs:Literal)) \
             DataPropertyAssertion(:p :a \"\"^^rdfs:Literal) \
             DataPropertyAssertion(:p :b \"\"^^rdfs:Literal)",
            // Super-property with DataExactCardinality(1 :sup xsd:string) + DataPropertyRange(:sup xsd:string)
            "SubDataPropertyOf(:p :sup) DataPropertyRange(:sup xsd:string) \
             SubClassOf(:A DataExactCardinality(1 :sup xsd:string)) \
             DataPropertyAssertion(:p :a \"\"^^rdfs:Literal) \
             DataPropertyAssertion(:p :b \"\"^^rdfs:Literal)",
            // Functional + OWL 2 literal blocks both Rule C and Rule D
            "FunctionalDataProperty(:p) \
             DataPropertyAssertion(:p :a \"\"^^rdfs:Literal) \
             DataPropertyAssertion(:p :b \"\"^^rdfs:Literal) \
             DataPropertyAssertion(:p :a \"1\"^^xsd:integer)",
            // Positive + negative on same rdfs:Literal
            "DataPropertyAssertion(:p :a \"\"^^rdfs:Literal) \
             NegativeDataPropertyAssertion(:p :a \"\"^^<http://www.w3.org/2000/01/rdf-schema#Literal>)",
            // Occurrence in DataHasValue (other_uses > 0)
            "DataPropertyAssertion(:p :a \"NULL\"^^rdfs:Literal) \
             SubClassOf(ObjectIntersectionOf(:A DataHasValue(:p \"NULL\"^^rdfs:Literal)) owl:Nothing)",
            // All 7 infinite OWL 2 partitions excluded by counting fillers
            "SubClassOf(:A DataMaxCardinality(1 :p xsd:decimal)) \
             SubClassOf(:A DataMaxCardinality(1 :p xsd:string)) \
             SubClassOf(:A DataMaxCardinality(1 :p xsd:dateTime)) \
             SubClassOf(:A DataMaxCardinality(1 :p xsd:anyURI)) \
             SubClassOf(:A DataMaxCardinality(1 :p xsd:hexBinary)) \
             SubClassOf(:A DataMaxCardinality(1 :p xsd:base64Binary)) \
             SubClassOf(:A DataMaxCardinality(1 :p <http://www.w3.org/1999/02/22-rdf-syntax-ns#XMLLiteral>)) \
             DataPropertyAssertion(:p :a \"\"^^rdfs:Literal) \
             DataPropertyAssertion(:p :b \"\"^^rdfs:Literal)",
            // Defined datatype in counting filler stays conservative (blocked when range is string? No, blocked always!)
            "DatatypeDefinition(:MyStr xsd:string) \
             SubClassOf(:A DataExactCardinality(1 :p :MyStr)) \
             DataPropertyAssertion(:p :a \"\"^^rdfs:Literal) \
             DataPropertyAssertion(:p :b \"\"^^rdfs:Literal)",
        ] {
            let (out, notes) = rewritten_owl(blocked);
            assert!(
                out.is_none(),
                "must stay blocked:\n  source={blocked}\n  out={out:?}\n  notes={notes:?}"
            );
        }
    }
}
