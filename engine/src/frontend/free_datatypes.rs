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
//! Values. `DataPropertyAssertion(p a "l"^^D)` says that `a` has the unknown
//! value of the literal as a `p`-value (under W7 `--unknown-datatypes=free`,
//! `conformance.rs` / `docs/DATATYPES.md`, the value is opaque and need not
//! lie in `D`, while every occurrence of the same resolved literal denotes the
//! same value). Where the literal occurs in no other axiom (matching by
//! resolved datatype IRI, not spelling) this is exactly
//! `a : DataSomeValuesFrom(p rdfs:Literal)`, and a negative assertion says
//! nothing unless `p` transitively contains `owl:topDataProperty`. Where a
//! literal is shared across axioms (or equated to another literal by a
//! functional / max-card property), its assertions stay untouched ONLY when a
//! value-equality clash is structurally possible (occurrence outside
//! assertions, positive vs negative on related properties `p <=* q`, distinct
//! `DisjointDataProperties`, equating property with a fixed OWL 2 value, or
//! incompatible data ranges); otherwise base's rewrite runs unchanged with a
//! note that the shared value is not used. Literals inside class expressions,
//! keys and rules are left alone, and so is every assertion of a source with a
//! key or with a rule that reads data values.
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

use super::parse::{glue_literal, glue_literal_resolved, strip_annotations};
use super::sexpr::{tokens, Node, Parser};

fn owl2_datatype(iri: &str) -> bool {
    if let Some(local) = iri.strip_prefix("http://www.w3.org/2001/XMLSchema#") {
        return matches!(local, "string" | "normalizedString" | "token" | "language" | "Name" | "NCName" | "NMTOKEN"
            | "boolean" | "decimal" | "integer" | "nonNegativeInteger" | "nonPositiveInteger" | "positiveInteger"
            | "negativeInteger" | "long" | "int" | "short" | "byte" | "unsignedLong" | "unsignedInt" | "unsignedShort"
            | "unsignedByte" | "double" | "float" | "hexBinary" | "base64Binary" | "anyURI" | "dateTime"
            | "dateTimeStamp");
    }
    matches!(iri, "http://www.w3.org/2002/07/owl#real" | "http://www.w3.org/2002/07/owl#rational"
        | "http://www.w3.org/1999/02/22-rdf-syntax-ns#PlainLiteral"
        | "http://www.w3.org/1999/02/22-rdf-syntax-ns#XMLLiteral"
        | "http://www.w3.org/1999/02/22-rdf-syntax-ns#langString"
        | "http://www.w3.org/2000/01/rdf-schema#Literal")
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
/// range to replace, and whether a larger datatype weakens the axiom there.
struct Occurrence {
    iri: String,
    start: usize,
    end: usize,
    weakening: bool,
}

/// One data range on a data property.
struct RangeUse {
    property: String,
    start: usize,
    end: usize,
    weakening: bool,
    /// `true` for a top-level `DataPropertyRange`, `false` for class restrictions.
    is_property_range: bool,
    /// Datatypes contained in the range; `None` for a shape outside (b).
    core: Option<BTreeSet<&'static str>>,
    /// Unknown datatypes the range names.
    unknown: Vec<String>,
}

struct Walk<'t> {
    text: &'t str,
    names: Names,
    defined: BTreeSet<String>,
    occurrences: Vec<Occurrence>,
    uses: Vec<RangeUse>,
    /// Data properties with a named value, and those in n-ary restrictions.
    fixed: BTreeSet<String>,
    /// Sum of the data cardinalities: no individual needs more values.
    demand: u64,
    /// Data properties whose values some axiom counts.
    counted: BTreeSet<String>,
    /// Data properties that can force two data values equal (`FunctionalDataProperty`,
    /// `DataMaxCardinality`, `DataExactCardinality`).
    equating: BTreeSet<String>,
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
                let Some(iri) = self.names.full(token) else { return };
                if owl2_datatype(&iri) || self.defined.contains(&iri) { return; }
                let start = self.offset(token);
                self.occurrences.push(Occurrence { iri, start, end: start + token.len(), weakening: sign == Some(true) });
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
                    self.occurrences.push(Occurrence { iri, start, end, weakening: sign == Some(true) });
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

    /// A data range on the data property `property`.
    fn range_on(
        &mut self,
        property: Option<&Node<'t>>,
        node: &Node<'t>,
        sign: Option<bool>,
        is_property_range: bool,
    ) {
        self.range(node, sign);
        let Some(property) = property.and_then(|n| n.as_atom()).and_then(|t| self.names.full(t)) else { return };
        // `rdfs:Literal` restricts nothing.
        if node.as_atom().and_then(|t| self.names.full(t)).as_deref() == Some("http://www.w3.org/2000/01/rdf-schema#Literal") {
            return;
        }
        let (start, end) = match node {
            Node::Atom(token) => { let start = self.offset(token); (start, start + token.len()) }
            Node::List(kind, _) => {
                let start = self.offset(kind);
                match self.list_end(start, kind) { Some(end) => (start, end), None => return }
            }
        };
        let mut unknown = Vec::new();
        let core = self.core(node, &mut unknown);
        self.uses.push(RangeUse {
            property,
            start,
            end,
            weakening: sign == Some(true),
            is_property_range,
            core,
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
                    self.range_on(Some(args[0]), args[1], sign, false);
                } else if let Some(arg) = args.last() {
                    // An n-ary restriction: its properties keep their ranges.
                    for property in &args[..args.len() - 1] { self.fix(Some(property)); }
                    self.range(arg, sign);
                }
            }
            "DataHasValue" => self.fix(args.first()),
            "DataMinCardinality" | "DataMaxCardinality" | "DataExactCardinality" => {
                let bound: u64 = args.first().and_then(|n| n.as_atom()).and_then(|t| t.parse().ok()).unwrap_or(u64::MAX / 4);
                self.demand = self.demand.saturating_add(bound);
                if let Some(iri) = args.get(1).and_then(|n| n.as_atom()).and_then(|t| self.names.full(t)) {
                    if !(*kind == "DataMinCardinality" && bound <= 1) {
                        self.counted.insert(iri.clone());
                    }
                    if *kind != "DataMinCardinality" {
                        self.equating.insert(iri);
                    }
                }
                let sign = match *kind { "DataMinCardinality" => sign, "DataMaxCardinality" => sign.map(|s| !s), _ => None };
                if let Some(arg) = args.get(2) { self.range_on(args.get(1).copied(), arg, sign, false); }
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
                if let Some(arg) = args.get(1) {
                    self.range_on(args.first().copied(), arg, Some(true), true);
                } else {
                    self.bail = true;
                }
            }
            "HasKey" => if let Some(arg) = args.first() { self.class(arg, Some(false)); },
            "DatatypeDefinition" => if let Some(arg) = args.get(1) { self.range(arg, None); },
            "FunctionalDataProperty" => if let Some(iri) = args.first().and_then(|n| n.as_atom()).and_then(|t| self.names.full(t)) {
                self.counted.insert(iri.clone());
                self.equating.insert(iri);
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
        fixed: BTreeSet::new(),
        demand: 0,
        counted: BTreeSet::new(),
        equating: BTreeSet::new(),
        unions: Vec::new(),
        bail: false,
    };
    for axiom in &axioms {
        if let Node::List("DatatypeDefinition", raw) = axiom {
            if let Some(iri) = strip_annotations(raw).first().and_then(|n| n.as_atom()).and_then(|t| walk.names.full(t)) {
                walk.defined.insert(iri);
            }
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
    // Literals of unknown datatypes: how often each occurs outside annotations,
    // keyed by resolved literal spelling so prefix and full-IRI spellings unify,
    // plus the subset occurring outside well-formed top-level data assertions.
    let mut literal_uses: HashMap<String, usize> = HashMap::new();
    let mut other_lit_uses: BTreeSet<String> = BTreeSet::new();
    fn count<'a>(
        node: &Node<'a>,
        prefixes: &BTreeMap<String, String>,
        uses: &mut HashMap<String, usize>,
        other: &mut BTreeSet<String>,
    ) {
        let Node::List(kind, raw) = node else { return };
        if matches!(*kind, "Annotation" | "AnnotationAssertion") { return; }
        let args = strip_annotations(raw);
        let mut i = 0;
        while i < args.len() {
            if let Some((literal, used)) = glue_literal_resolved(&args, i, prefixes) {
                *uses.entry(literal.clone()).or_default() += 1;
                other.insert(literal);
                i += used;
            } else {
                count(args[i], prefixes, uses, other);
                i += 1;
            }
        }
    }
    let mut edits: Vec<(usize, usize, String)> = Vec::new();
    let mut linked: Vec<(String, String)> = Vec::new();
    let mut above: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut disjoint_pairs: Vec<(String, String)> = Vec::new();
    let mut values = 0usize;
    let mut shared = 0usize;
    let mut value_types: BTreeSet<String> = BTreeSet::new();
    for axiom in &axioms {
        if let Node::List("DataPropertyAssertion" | "NegativeDataPropertyAssertion", raw) = axiom {
            let args = strip_annotations(raw);
            if let Some((literal, used)) = glue_literal_resolved(&args, 2, &walk.names.prefixes) {
                if args.len() == 2 + used {
                    *literal_uses.entry(literal).or_default() += 1;
                    continue;
                }
            }
        }
        count(axiom, &walk.names.prefixes, &mut literal_uses, &mut other_lit_uses);
    }
    for axiom in &axioms {
        walk.axiom(axiom);
        if let Node::List(kind @ ("SubDataPropertyOf" | "EquivalentDataProperties" | "DisjointDataProperties"), raw) = axiom {
            let members: Vec<String> = strip_annotations(raw).iter()
                .filter_map(|n| n.as_atom()).filter_map(|t| walk.names.full(t)).collect();
            for pair in members.windows(2) {
                // Every data property is below the top data property.
                if *kind == "SubDataPropertyOf" && pair[1] == "http://www.w3.org/2002/07/owl#topDataProperty" { continue; }
                linked.push((pair[0].clone(), pair[1].clone()));
                if *kind != "DisjointDataProperties" { above.entry(pair[0].clone()).or_default().push(pair[1].clone()); }
                if *kind == "EquivalentDataProperties" { above.entry(pair[1].clone()).or_default().push(pair[0].clone()); }
            }
            if *kind == "DisjointDataProperties" {
                // OWL 2 §9.3.3 set semantics: deduplicate resolved property IRIs
                // so vacuous `DisjointDataProperties(:p :p)` creates zero pairs.
                let unique: Vec<String> = members
                    .into_iter()
                    .collect::<BTreeSet<_>>()
                    .into_iter()
                    .collect();
                for i in 0..unique.len() {
                    for j in (i + 1)..unique.len() {
                        disjoint_pairs.push((unique[i].clone(), unique[j].clone()));
                    }
                }
            }
        }
    }
    // Data properties that transitively contain `owl:topDataProperty`: every
    // negative assertion on them is unsatisfiable regardless of literal sharing.
    const TOP_DATA_PROP: &str = "http://www.w3.org/2002/07/owl#topDataProperty";
    let mut top_super_props: BTreeSet<String> = BTreeSet::from([TOP_DATA_PROP.to_string()]);
    let mut todo_top: Vec<String> = vec![TOP_DATA_PROP.to_string()];
    while let Some(prop) = todo_top.pop() {
        for sup in above.get(&prop).into_iter().flatten() {
            if top_super_props.insert(sup.clone()) {
                todo_top.push(sup.clone());
            }
        }
    }
    // A datatype is replaced only when all its range occurrences weaken.
    let mut all_weakening: BTreeMap<String, bool> = BTreeMap::new();
    for occurrence in &walk.occurrences {
        *all_weakening.entry(occurrence.iri.clone()).or_insert(true) &= occurrence.weakening;
    }

    struct UnknownAssertion<'a> {
        is_pos: bool,
        kind: &'a str,
        property: &'a str,
        prop_iri: String,
        individual: &'a str,
        resolved_lit: String,
        raw_datatype: String,
    }
    let mut candidates: Vec<UnknownAssertion<'_>> = Vec::new();
    for axiom in &axioms {
        let Node::List(kind @ ("DataPropertyAssertion" | "NegativeDataPropertyAssertion"), raw) = axiom else { continue };
        let args = strip_annotations(raw);
        if reads_values { walk.fix(args.first()); continue; }
        let (Some(property), Some(individual)) = (
            args.first().and_then(|n| n.as_atom()),
            args.get(1).and_then(|n| n.as_atom()),
        ) else {
            walk.fix(args.first());
            continue;
        };
        let Some(prop_iri) = walk.names.full(property) else { walk.fix(args.first()); continue };
        let Some((literal, used)) = glue_literal_resolved(&args, 2, &walk.names.prefixes)
            else { walk.fix(args.first()); continue };
        if args.len() != 2 + used { walk.fix(args.first()); continue; }
        let Some(close) = literal.rfind('"') else { walk.fix(args.first()); continue };
        let Some(datatype) = literal[close + 1..].strip_prefix("^^") else { walk.fix(args.first()); continue };
        let Some(iri) = walk.names.full(datatype) else { walk.fix(args.first()); continue };
        if owl2_datatype(&iri) || walk.defined.contains(&iri) { walk.fix(args.first()); continue; }
        let raw_datatype = glue_literal(&args, 2)
            .and_then(|(raw_lit, _)| {
                let c = raw_lit.rfind('"')?;
                raw_lit[c + 1..].strip_prefix("^^").map(|s| s.to_string())
            })
            .unwrap_or_else(|| datatype.to_string());
        candidates.push(UnknownAssertion {
            is_pos: *kind == "DataPropertyAssertion",
            kind,
            property,
            prop_iri,
            individual,
            resolved_lit: literal,
            raw_datatype,
        });
    }

    // Identify ONLY the unknown-datatype literals for which replacing
    // assertions with existential/empty axioms could lose a clash or
    // value-equality consequence. Every other literal follows base's exact
    // rewrite path unchanged (no extra `walk.fix`, identical notes/counters).
    let mut hazardous_lits: BTreeSet<String> = BTreeSet::new();
    if !candidates.is_empty() {
        let mut sup_cache: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        fn get_supers(
            prop: &str,
            above: &BTreeMap<String, Vec<String>>,
            top_super_props: &BTreeSet<String>,
            sup_cache: &mut BTreeMap<String, BTreeSet<String>>,
        ) -> BTreeSet<String> {
            if let Some(cached) = sup_cache.get(prop) {
                return cached.clone();
            }
            let mut seen: BTreeSet<String> = top_super_props.clone();
            let mut stack: Vec<String> = vec![prop.to_string()];
            seen.insert(prop.to_string());
            while let Some(cur) = stack.pop() {
                for sup in above.get(&cur).into_iter().flatten() {
                    if seen.insert(sup.clone()) {
                        stack.push(sup.clone());
                    }
                }
            }
            sup_cache.insert(prop.to_string(), seen.clone());
            seen
        }

        let mut lit_ids: HashMap<&str, usize> = HashMap::new();
        let mut lits: Vec<&str> = Vec::new();
        let mut pos_props_lit: Vec<BTreeSet<String>> = Vec::new();
        let mut neg_props_lit: Vec<BTreeSet<String>> = Vec::new();
        for cand in &candidates {
            let idx = *lit_ids.entry(cand.resolved_lit.as_str()).or_insert_with(|| {
                let id = lits.len();
                lits.push(cand.resolved_lit.as_str());
                pos_props_lit.push(BTreeSet::new());
                neg_props_lit.push(BTreeSet::new());
                id
            });
            if cand.is_pos {
                pos_props_lit[idx].insert(cand.prop_iri.clone());
            } else {
                neg_props_lit[idx].insert(cand.prop_iri.clone());
            }
        }

        let mut uf_parent: Vec<usize> = (0..lits.len()).collect();
        fn uf_find(parent: &mut [usize], mut x: usize) -> usize {
            while parent[x] != x {
                parent[x] = parent[parent[x]];
                x = parent[x];
            }
            x
        }
        if !walk.equating.is_empty() {
            for eq in &walk.equating {
                let mut first: Option<usize> = None;
                for (li, props) in pos_props_lit.iter().enumerate() {
                    if props.iter().any(|p| {
                        get_supers(p, &above, &top_super_props, &mut sup_cache).contains(eq)
                    }) {
                        match first {
                            None => first = Some(li),
                            Some(f) => {
                                let rf = uf_find(&mut uf_parent, f);
                                let rl = uf_find(&mut uf_parent, li);
                                if rf != rl {
                                    uf_parent[rl] = rf;
                                }
                            }
                        }
                    }
                }
            }
        }

        let mut root_to_cls: BTreeMap<usize, usize> = BTreeMap::new();
        struct LitClass {
            lit_indices: Vec<usize>,
            pos_props: BTreeSet<String>,
            neg_props: BTreeSet<String>,
            pos_supers: BTreeSet<String>,
            total_uses: usize,
            has_other: bool,
        }
        let mut classes: Vec<LitClass> = Vec::new();
        for li in 0..lits.len() {
            let root = uf_find(&mut uf_parent, li);
            let ci = *root_to_cls.entry(root).or_insert_with(|| {
                let id = classes.len();
                classes.push(LitClass {
                    lit_indices: Vec::new(),
                    pos_props: BTreeSet::new(),
                    neg_props: BTreeSet::new(),
                    pos_supers: BTreeSet::new(),
                    total_uses: 0,
                    has_other: false,
                });
                id
            });
            let cls = &mut classes[ci];
            cls.lit_indices.push(li);
            for p in &pos_props_lit[li] {
                cls.pos_props.insert(p.clone());
                cls.pos_supers
                    .extend(get_supers(p, &above, &top_super_props, &mut sup_cache));
            }
            for q in &neg_props_lit[li] {
                cls.neg_props.insert(q.clone());
            }
            cls.total_uses += literal_uses.get(lits[li]).copied().unwrap_or(0);
            cls.has_other |= other_lit_uses.contains(lits[li]);
        }

        let mut uses_by_prop: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
        let mut usable_core: Vec<Option<BTreeSet<&'static str>>> = Vec::with_capacity(walk.uses.len());
        for (ui, u) in walk.uses.iter().enumerate() {
            let usable = u.weakening
                && u.unknown
                    .iter()
                    .all(|d| all_weakening.get(d.as_str()).copied().unwrap_or(false));
            usable_core.push(if usable { u.core.clone() } else { None });
            uses_by_prop.entry(u.property.as_str()).or_default().push(ui);
        }

        let mut fixed_equating: BTreeSet<&str> = BTreeSet::new();
        for eq in &walk.equating {
            if walk.fixed.iter().any(|f| {
                get_supers(f, &above, &top_super_props, &mut sup_cache).contains(eq)
            }) {
                fixed_equating.insert(eq.as_str());
            }
        }
        for cls in &classes {
            let multi = cls.total_uses > 1 || cls.lit_indices.len() > 1;
            // H1: literal occurs outside top-level assertions (DataHasValue / DataOneOf / ...)
            let h1 = cls.has_other;
            // H2: positive and negative assertions on related properties (p <=* q)
            let h2 = cls.neg_props.iter().any(|q| cls.pos_supers.contains(q));
            // H3: DisjointDataProperties with strictly distinct resolved operands (r1 != r2)
            let h3 = disjoint_pairs
                .iter()
                .any(|(r1, r2)| cls.pos_supers.contains(r1) && cls.pos_supers.contains(r2));
            // H4: shared/equated literal carried by an equating property with a fixed sub-property
            let h4 = multi && cls.pos_supers.iter().any(|s| fixed_equating.contains(s.as_str()));
            // H5: shared/equated literal constrained by incompatible ranges (or finite range + negative assertion)
            let h5 = if multi && !cls.pos_props.is_empty() {
                let mut use_indices: Vec<usize> = Vec::new();
                for sup in &cls.pos_supers {
                    if let Some(idxs) = uses_by_prop.get(sup.as_str()) {
                        use_indices.extend_from_slice(idxs);
                    }
                }
                if !use_indices.is_empty()
                    && (use_indices.len() >= 2 || !cls.neg_props.is_empty())
                {
                    let mut common = Some(everything());
                    for &ui in &use_indices {
                        common = match (common.take(), &usable_core[ui]) {
                            (Some(have), Some(core)) => {
                                Some(have.intersection(core).copied().collect())
                            }
                            _ => None,
                        };
                    }
                    let has_common_infinite = common.is_some_and(|c| !c.is_empty());
                    let single_prop_empty_dp_range = cls.pos_props.iter().any(|prop| {
                        let sups = get_supers(prop, &above, &top_super_props, &mut sup_cache);
                        let mut dp_uses: Vec<usize> = Vec::new();
                        for s in &sups {
                            if let Some(idxs) = uses_by_prop.get(s.as_str()) {
                                for &ui in idxs {
                                    if walk.uses[ui].is_property_range {
                                        dp_uses.push(ui);
                                    }
                                }
                            }
                        }
                        if dp_uses.len() < 2 {
                            return false;
                        }
                        let mut dp_common = Some(everything());
                        for &ui in &dp_uses {
                            let Some(core) = usable_core[ui].as_ref().filter(|c| !c.is_empty())
                            else {
                                return false;
                            };
                            dp_common =
                                dp_common.map(|have| have.intersection(core).copied().collect());
                        }
                        dp_common.is_some_and(|c| c.is_empty())
                    });
                    !has_common_infinite && !single_prop_empty_dp_range
                } else {
                    false
                }
            } else {
                false
            };
            if h1 || h2 || h3 || h4 || h5 {
                for &li in &cls.lit_indices {
                    hazardous_lits.insert(lits[li].to_string());
                }
            }
        }
    }

    for cand in candidates {
        if hazardous_lits.contains(&cand.resolved_lit) {
            walk.fixed.insert(cand.prop_iri);
            continue;
        }
        if !cand.is_pos && top_super_props.contains(&cand.prop_iri) {
            walk.fixed.insert(cand.prop_iri);
            continue;
        }
        let start = walk.offset(cand.kind);
        let Some(end) = walk.list_end(start, cand.kind) else {
            walk.fixed.insert(cand.prop_iri);
            continue;
        };
        values += 1;
        value_types.insert(cand.raw_datatype);
        if literal_uses.get(&cand.resolved_lit).copied().unwrap_or(0) > 1 {
            shared += 1;
        }
        let replacement = if cand.is_pos {
            format!(
                "ClassAssertion(DataSomeValuesFrom({} rdfs:Literal) {})",
                cand.property, cand.individual
            )
        } else if cand.individual.starts_with("_:") {
            String::new()
        } else {
            format!("Declaration(NamedIndividual({}))", cand.individual)
        };
        edits.push((start, end, replacement));
    }
    if walk.bail {
        return None;
    }
    let mut ranges = 0usize;
    for occurrence in &walk.occurrences {
        if all_weakening[occurrence.iri.as_str()] {
            edits.push((occurrence.start, occurrence.end, "rdfs:Literal".to_string()));
            ranges += 1;
        }
    }
    // Ranges that cannot matter, per linked set of data properties.
    let mut relaxed = 0usize;
    if !reads_values && walk.demand < 30_000 {
        const TOP: &str = "http://www.w3.org/2002/07/owl#topDataProperty";
        let mut group: BTreeMap<String, String> = BTreeMap::new();
        fn find(group: &mut BTreeMap<String, String>, name: &str) -> String {
            let parent = group.entry(name.to_string()).or_insert_with(|| name.to_string()).clone();
            if parent == name { return parent; }
            let root = find(group, &parent);
            group.insert(name.to_string(), root.clone());
            root
        }
        let top_involved = linked.iter().any(|(a, b)| a == TOP || b == TOP)
            || walk.uses.iter().any(|u| u.property == TOP) || walk.fixed.contains(TOP) || walk.counted.contains(TOP);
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
                    if walk.names.full(already).as_deref() == Some("http://www.w3.org/2000/01/rdf-schema#Literal") { continue; }
                    edits.push((walk.uses[i].start, walk.uses[i].end, "rdfs:Literal".to_string()));
                    relaxed += 1;
                }
            }
        }
    }
    let unions = walk.unions.len();
    edits.extend(walk.unions.drain(..));
    if edits.is_empty() {
        return None;
    }
    // `rdfs:` must map to its standard meaning and must not collide with a
    // verbatim full IRI `<rdfs:Literal>` in the document.
    let rdfs = match walk.names.prefixes.get("rdfs").map(String::as_str) {
        Some("http://www.w3.org/2000/01/rdf-schema#") if !text.contains("<rdfs:Literal>") => {
            "rdfs:Literal"
        }
        _ => "<http://www.w3.org/2000/01/rdf-schema#Literal>",
    };
    edits.sort();
    let mut out = String::with_capacity(text.len());
    let mut copied = 0;
    for (start, end, replacement) in edits {
        if start < copied { continue; }
        out.push_str(&text[copied..start]);
        out.push_str(&replacement.replace("rdfs:Literal", rdfs));
        copied = end;
    }
    out.push_str(&text[copied..]);
    if values > 0 {
        let types: Vec<String> = value_types.into_iter().take(4).collect();
        let mut note = format!(
            "read {values} data property assertion(s) with a value of a datatype outside OWL 2 ({}) as an unknown value",
            types.join(", "));
        if shared > 0 {
            note.push_str(&format!(
                "; {shared} of them share their value with another axiom, which is not used"
            ));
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
        // Shared literals on a value-blind property (same spelling or mixed
        // prefix/full-IRI spelling) are rewritten exactly with the share note.
        let (out, notes) = rewritten("DataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date) \
            DataPropertyAssertion(:p :b \"2020-01-01\"^^xsd:date)");
        let out = out.expect("value-blind shared same-spelling literal rewrites cleanly");
        assert!(out.contains("ClassAssertion(DataSomeValuesFrom(:p rdfs:Literal) :a)"), "{out}");
        assert!(out.contains("ClassAssertion(DataSomeValuesFrom(:p rdfs:Literal) :b)"), "{out}");
        assert!(notes[0].contains("2 of them share"), "{notes:?}");
        let (out, notes) = rewritten("DataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date) \
            DataPropertyAssertion(:p :b \"2020-01-01\"^^<http://www.w3.org/2001/XMLSchema#date>)");
        let out = out.expect("value-blind shared mixed-spelling literal rewrites cleanly");
        assert!(out.contains("ClassAssertion(DataSomeValuesFrom(:p rdfs:Literal) :a)"), "{out}");
        assert!(out.contains("ClassAssertion(DataSomeValuesFrom(:p rdfs:Literal) :b)"), "{out}");
        assert!(notes[0].contains("2 of them share"), "{notes:?}");
        // Non-value-blind shared literals (negative assertion or disjoint properties) stay untouched.
        let (out, notes) = rewritten("DataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date) \
            NegativeDataPropertyAssertion(:p :a \"2020-01-01\"^^<http://www.w3.org/2001/XMLSchema#date>)");
        assert!(out.is_none(), "shared mixed-spelling clash must stay: {out:?}");
        assert!(notes.is_empty(), "{notes:?}");
        let (out, notes) = rewritten("DisjointDataProperties(:p :q) \
            DataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date) \
            DataPropertyAssertion(:q :a \"2020-01-01\"^^xsd:date)");
        assert!(out.is_none(), "shared disjoint-property clash must stay: {out:?}");
        assert!(notes.is_empty(), "{notes:?}");
        // Unique NegativeDataPropertyAssertion on owl:topDataProperty or a super-property stays.
        let (out, _) = rewritten("NegativeDataPropertyAssertion(owl:topDataProperty :a \"x\"^^:mine)");
        assert!(out.is_none(), "negative assertion on topDataProperty must stay: {out:?}");
        let (out, _) = rewritten("SubDataPropertyOf(owl:topDataProperty :p) \
            NegativeDataPropertyAssertion(:p :a \"x\"^^:mine)");
        assert!(out.is_none(), "negative assertion on super-property of topDataProperty must stay: {out:?}");
    }

    #[test]
    fn values_stay_where_a_key_or_a_rule_reads_them() {
        let (out, _) = rewritten("DataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date) HasKey(:A () (:p))");
        assert!(out.is_none());
        let (out, _) = rewritten("DataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date) \
            DLSafeRule(Body(DataPropertyAtom(:p Variable(:x) Variable(:v))) Head(ClassAtom(:A Variable(:x))))");
        assert!(out.is_none());
        // Shared assertions must also stay untouched under HasKey, DataRangeAtom,
        // DataPropertyAtom, and BuiltInAtom even with FunctionalDataProperty present.
        let shared = "FunctionalDataProperty(:p) FunctionalDataProperty(:f) \
            DataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date) \
            DataPropertyAssertion(:p :b \"2020-01-01\"^^xsd:date)";
        for blocker in [
            "HasKey(:A () (:k))",
            "DLSafeRule(Body(ClassAtom(:A Variable(:x)) DataRangeAtom(xsd:integer Variable(:v))) Head(ClassAtom(:B Variable(:x))))",
            "DLSafeRule(Body(ClassAtom(:A Variable(:x)) DataPropertyAtom(:r Variable(:x) Variable(:v))) Head(ClassAtom(:B Variable(:x))))",
            "DLSafeRule(Body(ClassAtom(:A Variable(:x)) BuiltInAtom(<urn:bi#f> Variable(:x))) Head(ClassAtom(:B Variable(:x))))",
        ] {
            let (out, notes) = rewritten(&format!("{shared} {blocker}"));
            assert!(out.is_none(), "must stay untouched with {blocker}: {out:?}");
            assert!(notes.is_empty(), "must emit no notes with {blocker}: {notes:?}");
        }
        // Decoy BuiltInAtom / DataPropertyAtom class IRIs and comments with a
        // pure class-atom rule do NOT read values and rewrite value-blind `:p`.
        let (out, notes) = rewritten(
            "# BuiltInAtom DataPropertyAtom\n\
             Declaration(Class(:BuiltInAtom)) Declaration(Class(:DataPropertyAtom)) \
             DataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date) \
             DataPropertyAssertion(:p :b \"2020-01-01\"^^xsd:date) \
             DLSafeRule(Body(ClassAtom(:A Variable(:x))) Head(ClassAtom(:BuiltInAtom Variable(:x))))",
        );
        let out = out.expect("decoy BuiltInAtom/DataPropertyAtom must not block free_datatypes");
        assert!(!out.contains("xsd:date"), "{out}");
        assert!(notes.len() == 1 && notes[0].contains("2 of them share"), "{notes:?}");
        // Annotated positive assertions on a pure-free functional property also rewrite cleanly.
        let (out, notes) = rewritten(
            "FunctionalDataProperty(:p) \
             DataPropertyAssertion(Annotation(rdfs:comment \"hi\") :p :a \"2020-01-01\"^^xsd:date) \
             DataPropertyAssertion(:p :b \"2020-01-01\"^^xsd:date)",
        );
        let out = out.expect("annotated shared pure-free functional assertions rewrite cleanly");
        assert!(!out.contains("xsd:date"), "{out}");
        assert!(notes.len() == 1 && notes[0].contains("2 of them share"), "{notes:?}");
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

    #[test]
    fn non_weakening_unknown_datatype_assertion_follows_w7_opaque_semantics() {
        // Under W7 (`docs/DATATYPES.md` / `conformance.rs`), an unknown-datatype
        // literal denotes an opaque value that need not lie in its datatype,
        // matching base and HermiT's `ignoreUnsupportedDatatypes` across
        // classify and --realize alike.
        let (out, notes) = rewritten(
            "DataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date) \
             SubClassOf(DataSomeValuesFrom(:p xsd:date) :B) \
             ClassAssertion(ObjectComplementOf(:B) :a)",
        );
        let out = out.expect("unique assertion rewrites to existential over rdfs:Literal per W7");
        assert!(
            out.contains("ClassAssertion(DataSomeValuesFrom(:p rdfs:Literal) :a)"),
            "{out}"
        );
        assert_eq!(notes.len(), 1);
    }

    #[test]
    fn non_hazardous_shared_and_negative_assertions_match_base_behavior() {
        // a64 BLOCKER #1a: two NegativeDataPropertyAssertions sharing xsd:date (0 positive).
        let (out, notes) = rewritten(
            "NegativeDataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date) \
             NegativeDataPropertyAssertion(:p :b \"2020-01-01\"^^xsd:date)",
        );
        let out = out.expect("two shared negative assertions rewrite as base");
        assert!(!out.contains("xsd:date"), "{out}");
        assert_eq!(notes.len(), 1);
        assert!(notes[0].contains("2 of them share"), "{notes:?}");

        // a64 BLOCKER #1b: positive :p + negative :q sharing xsd:date on disconnected properties.
        let (out, notes) = rewritten(
            "DataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date) \
             NegativeDataPropertyAssertion(:q :b \"2020-01-01\"^^xsd:date)",
        );
        let out = out.expect("disconnected positive/negative shared literal rewrites as base");
        assert!(out.contains("ClassAssertion(DataSomeValuesFrom(:p rdfs:Literal) :a)"), "{out}");
        assert!(!out.contains("xsd:date"), "{out}");
        assert_eq!(notes.len(), 1);
        assert!(notes[0].contains("2 of them share"), "{notes:?}");

        // a64 BLOCKER #1c: unique negative assertion with non-weakening unknown datatype on another property.
        let (out, notes) = rewritten(
            "ClassAssertion(:A :a) \
             SubClassOf(:A DataAllValuesFrom(:q DataComplementOf(:myDt))) \
             NegativeDataPropertyAssertion(:p :a \"x\"^^:myDt)",
        );
        let out = out.expect("unique negative assertion with non-weakening :myDt rewrites as base");
        assert!(!out.contains("NegativeDataPropertyAssertion"), "{out}");
        assert_eq!(notes.len(), 1);

        // a64 BLOCKER #2a: DataPropertyRange(:p xsd:string) + shared xsd:date relaxes range as base.
        let (out, notes) = rewritten(
            "DataPropertyRange(:p xsd:string) \
             DataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date) \
             DataPropertyAssertion(:p :b \"2020-01-01\"^^xsd:date)",
        );
        let out = out.expect("range string + shared date rewrites and relaxes range as base");
        assert!(out.contains("DataPropertyRange(:p rdfs:Literal)"), "{out}");
        assert!(!out.contains("xsd:date"), "{out}");
        assert_eq!(notes.len(), 1);
        assert!(notes[0].contains("2 of them share"), "{notes:?}");

        // a64 BLOCKER #2b: DataPropertyRange(:p DataUnionOf(xsd:date xsd:integer)) + shared xsd:date.
        let (out, notes) = rewritten(
            "DataPropertyRange(:p DataUnionOf(xsd:date xsd:integer)) \
             DataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date) \
             DataPropertyAssertion(:p :b \"2020-01-01\"^^xsd:date)",
        );
        let out = out.expect("range union + shared date rewrites and relaxes range as base");
        assert!(out.contains("DataPropertyRange(:p rdfs:Literal)"), "{out}");
        assert!(!out.contains("xsd:date"), "{out}");
        assert_eq!(notes.len(), 1);
        assert!(notes[0].contains("2 of them share"), "{notes:?}");

        // a64 BLOCKER #2 (a59/blocker_01c): vacuous DisjointDataProperties(:p :p) + shared xsd:date.
        let (out, notes) = rewritten(
            "DisjointDataProperties(:p :p) \
             DataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date) \
             DataPropertyAssertion(:p :b \"2020-01-01\"^^xsd:date)",
        );
        let out = out.expect("vacuous self-disjoint property rewrites shared date as base");
        assert!(!out.contains("xsd:date"), "{out}");
        assert_eq!(notes.len(), 1);
        assert!(notes[0].contains("2 of them share"), "{notes:?}");
    }

    #[test]
    fn hazardous_shared_and_equated_unknown_literals_stay_untouched() {
        for (label, body) in [
            (
                "h1_data_has_value",
                "DataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date) \
                 ClassAssertion(ObjectComplementOf(DataHasValue(:p \"2020-01-01\"^^xsd:date)) :a)",
            ),
            (
                "h2_subprop_pos_neg",
                "SubDataPropertyOf(:p :q) \
                 DataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date) \
                 NegativeDataPropertyAssertion(:q :b \"2020-01-01\"^^xsd:date)",
            ),
            (
                "h3_distinct_disjoint",
                "DisjointDataProperties(:p :q) \
                 DataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date) \
                 DataPropertyAssertion(:q :b \"2020-01-01\"^^xsd:date)",
            ),
            (
                "h4_functional_mixed_owl2",
                "FunctionalDataProperty(:p) \
                 DataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date) \
                 DataPropertyAssertion(:p :b \"2020-01-01\"^^xsd:date) \
                 DataPropertyAssertion(:p :a \"1\"^^xsd:integer) \
                 DataPropertyAssertion(:p :b \"2\"^^xsd:integer)",
            ),
            (
                "h4_h2_functional_equates_distinct_lits_into_pos_neg",
                "FunctionalDataProperty(:p) \
                 DataPropertyAssertion(:p :a \"v1\"^^:myDt) \
                 DataPropertyAssertion(:p :a \"v2\"^^:myDt) \
                 DataPropertyAssertion(:q :b \"v1\"^^:myDt) \
                 NegativeDataPropertyAssertion(:q :b \"v2\"^^:myDt)",
            ),
            (
                "h5_cross_property_disjoint_ranges",
                "DataPropertyRange(:p xsd:integer) \
                 DataPropertyRange(:q xsd:string) \
                 DataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date) \
                 DataPropertyAssertion(:q :b \"2020-01-01\"^^xsd:date)",
            ),
            (
                "h5_same_property_disjoint_data_all",
                "ClassAssertion(:A :a) ClassAssertion(:B :b) \
                 SubClassOf(:A DataAllValuesFrom(:p xsd:integer)) \
                 SubClassOf(:B DataAllValuesFrom(:p xsd:string)) \
                 DataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date) \
                 DataPropertyAssertion(:p :b \"2020-01-01\"^^xsd:date)",
            ),
            (
                "h4_data_max_card_equating_with_owl2_lit",
                "SubClassOf(:A DataMaxCardinality(1 :p rdfs:Literal)) \
                 DataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date) \
                 DataPropertyAssertion(:p :b \"2020-01-01\"^^xsd:date) \
                 DataPropertyAssertion(:p :a \"1\"^^xsd:integer) \
                 DataPropertyAssertion(:p :b \"2\"^^xsd:integer)",
            ),
            (
                "h5_data_oneof_range_plus_disconnected_neg",
                "DataPropertyRange(:p DataOneOf(\"1\"^^xsd:integer)) \
                 DataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date) \
                 NegativeDataPropertyAssertion(:q :b \"2020-01-01\"^^xsd:date) \
                 DataPropertyAssertion(:q :b \"1\"^^xsd:integer)",
            ),
        ] {
            let (out, notes) = rewritten(body);
            assert!(
                out.is_none(),
                "hazard {label} must stay untouched (no unsound rewrite): {out:?}"
            );
            assert!(notes.is_empty(), "hazard {label} must emit no notes: {notes:?}");
        }

        // Same-property unconditionally disjoint DataPropertyRanges already clash
        // via DataSomeValuesFrom(:p rdfs:Literal), so base's exact rewrite stays active.
        let (out, _) = rewritten(
            "DataPropertyRange(:p xsd:integer) \
             DataPropertyRange(:p xsd:string) \
             DataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date) \
             DataPropertyAssertion(:p :b \"2020-01-01\"^^xsd:date)",
        );
        let out = out.expect("same-property disjoint DataPropertyRanges keep base rewrite");
        assert!(out.contains("DataPropertyRange(:p xsd:integer)"), "{out}");
        assert!(out.contains("DataPropertyRange(:p xsd:string)"), "{out}");
        assert!(!out.contains("xsd:date"), "{out}");
    }
}
