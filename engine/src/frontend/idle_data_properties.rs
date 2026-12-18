//! Exact source rewrite: axioms about data properties that no axiom uses.
//!
//! # Proof obligation (`encode`)
//!
//! A data property `p` is idle when, outside annotations and declarations, it
//! occurs only in `DataPropertyRange`, `DataPropertyDomain` (as the subject
//! property, with its domain class expression scanned for every nested
//! property, named individual, and class), `FunctionalDataProperty`, a binary
//! `DisjointDataProperties`, as the sub-property of a `SubDataPropertyOf`, as
//! the super-property of one whose sub-property is idle, or in an
//! `EquivalentDataProperties` of idle properties.
//!
//! Removing these axioms while preserving `Declaration(NamedIndividual(a))` for
//! any named individual and `Declaration(Class(C))` for any non-built-in class
//! occurring inside a removed `DataPropertyDomain` class expression is exact:
//!
//! * Every model of `O` satisfies `O'` (a subset of axioms plus declarations of
//!   already-occurring entities).
//! * Conversely, any model `I` of `O'` extends to a model `J` of `O` with the
//!   same domain, class extensions, named individuals, object properties, and
//!   non-idle data properties by setting `p^J = empty` for every idle `p`. The
//!   empty relation vacuously satisfies every removed domain, range (even an
//!   empty data range), functionality, disjointness, inclusion, and equivalence
//!   axiom. Every property mentioned inside a `DataPropertyDomain` class
//!   expression is marked used (`killed`), and preserving declarations keeps
//!   `N_I(O') = N_I(O)` and `N_C(O') = N_C(O)`, so DL-safe rules and all
//!   non-idle facts between named individuals have identical truth values. In
//!   particular, an inconsistent `O` remains inconsistent in `O'`.
//!
//! Without this, a data range that the tableau has no exact reading for (a
//! union with an enumeration, say) keeps an ontology away from it although no
//! individual can ever have a value. `KM_NO_IDLE_DATA_PROPERTIES` disables it.

use std::collections::{BTreeMap, BTreeSet};

use crate::fxhash::FxHashSet;

use super::closed_enumerations::axiom_end;
use super::free_datatypes::Names;
use super::parse::strip_annotations;
use super::sexpr::{tokens, Node, Parser};

/// Base stem of the fresh classes added by [`existence_only`]. On collision
/// with the source, `fresh_iri::fresh_namespace` selects a non-colliding
/// sibling namespace.
const EXISTENCE_NAMESPACE_STEM: &str = "urn:km:internal:existence-data";

/// Default namespace of the fresh classes added by [`existence_only`]. Live
/// runs track the exact generated class IRIs via [`existence_only_tracked`].
pub const EXISTENCE_NAMESPACE: &str = "urn:km:internal:existence-data#";

const TOP: &str = "http://www.w3.org/2002/07/owl#topDataProperty";
const BOTTOM: &str = "http://www.w3.org/2002/07/owl#bottomDataProperty";
const LITERAL: &str = "http://www.w3.org/2000/01/rdf-schema#Literal";
const THING: &str = "http://www.w3.org/2002/07/owl#Thing";

fn atoms<'a>(node: &Node<'a>, out: &mut Vec<&'a str>) {
    match node {
        Node::Atom(token) => out.push(token),
        Node::List("Annotation", _) => {}
        Node::List(_, args) => for arg in args { atoms(arg, out); },
    }
}

fn collect_atom_tokens<'a>(node: &Node<'a>, out: &mut FxHashSet<&'a str>) {
    match node {
        Node::Atom(token) => {
            out.insert(token);
        }
        Node::List("Annotation", _) => {}
        Node::List(_, args) => {
            for arg in args {
                collect_atom_tokens(arg, out);
            }
        }
    }
}

/// Exact single-pass lexical prefilter for [`existence_only_tracked`].
/// Every `used_props.insert(...)` in `existence_only_tracked` occurs inside one
/// of these 10 OWL functional-syntax keywords (all containing `"Data"`).
fn has_existence_only_candidate(text: &str) -> bool {
    let bytes = text.as_bytes();
    let mut pos = 0;
    while let Some(offset) = text[pos..].find("Data") {
        let start = pos + offset;
        let rest = &text[start..];
        if rest.starts_with("DataSomeValuesFrom")
            || rest.starts_with("DataAllValuesFrom")
            || rest.starts_with("DataMinCardinality")
            || rest.starts_with("DataMaxCardinality")
            || rest.starts_with("DataExactCardinality")
            || rest.starts_with("DataPropertyRange")
            || rest.starts_with("DataPropertyDomain")
            || rest.starts_with("DataProperties")
            || (rest.starts_with("DataProperty")
                && ((start >= 10 && &bytes[start - 10..start] == b"Functional")
                    || (start >= 3 && &bytes[start - 3..start] == b"Sub")))
        {
            return true;
        }
        pos = start + 4;
    }
    false
}

/// The source without the axioms of idle data properties, or `None`.
pub fn encode(text: &str) -> Option<String> {
    encode_impl(text, false)
}

/// Removes top-level positive `SubClassOf(LHS DataAllValuesFrom(p R))` and
/// `SubClassOf(LHS DataMaxCardinality(n p [R]))` (`n >= 0`) axioms, along
/// with any other idle axioms on `p` and its sub/equivalent properties, when
/// `p` (and every sub-property of `p`) is otherwise idle. Setting `p^J = ∅`
/// for those properties (leaving all other properties' interpretations
/// unchanged) makes every removed axiom hold vacuously while preserving
/// `N_I(O)` and `N_C(O)` via added declarations. Properties that appear only
/// in `DataPropertyRange`/`Domain`/`FunctionalDataProperty` without a vacuous
/// `DataAllValuesFrom`/`DataMaxCardinality` are left untouched so strict
/// routing and definer numbering remain unchanged on pure-range fixtures.
pub fn encode_vacuous(text: &str) -> Option<String> {
    encode_impl(text, true)
}

fn encode_impl(text: &str, include_vacuous_restrictions: bool) -> Option<String> {
    if std::env::var_os("KM_NO_IDLE_DATA_PROPERTIES").is_some() {
        return None;
    }
    if include_vacuous_restrictions {
        if !text.contains("DataAllValuesFrom") && !text.contains("DataMaxCardinality") {
            return None;
        }
    } else if !text.contains("DataProperty") {
        return None;
    }
    let mut parser = Parser::new(text);
    let names = Names::parse(&mut parser)?;
    if parser.next_tok() != Some("Ontology") || parser.next_tok() != Some("(") {
        return None;
    }
    let base = text.as_ptr() as usize;
    struct IdleAxiom<'a> {
        start: usize,
        kind: &'a str,
        members: Vec<String>,
        individuals: Vec<(String, String)>,
        classes: Vec<(String, String)>,
    }
    let mut axioms: Vec<IdleAxiom<'_>> = Vec::new();
    let mut killed: FxHashSet<String> = FxHashSet::default();
    killed.insert(TOP.to_string());
    killed.insert(BOTTOM.to_string());
    let mut killed_tokens: FxHashSet<&str> = FxHashSet::default();
    let mut declared_individuals: FxHashSet<String> = FxHashSet::default();
    let mut declared_classes: FxHashSet<String> = FxHashSet::default();
    let end_of_ontology = loop {
        match parser.peek() {
            None => return None,
            Some(")") => {
                let token = parser.peek()?;
                break token.as_ptr() as usize - base;
            }
            Some(
                "AnnotationAssertion"
                | "SubAnnotationPropertyOf"
                | "AnnotationPropertyDomain"
                | "AnnotationPropertyRange"
                | "Annotation",
            ) => {
                parser.skip_node().ok()?;
                continue;
            }
            Some(_) => {
                let Ok(node) = parser.parse() else { return None };
                let Node::List(kind, raw) = &node else { continue };
                let args = strip_annotations(raw);
                let name = |i: usize| args.get(i).and_then(|n| n.as_atom()).and_then(|t| names.full(t));
                let start = kind.as_ptr() as usize - base;
                match *kind {
                    "Import" => return None,
                    "AnnotationAssertion" | "SubAnnotationPropertyOf" | "AnnotationPropertyDomain"
                    | "AnnotationPropertyRange" | "Annotation" => continue,
                    "Declaration" => {
                        match args.first() {
                            Some(Node::List("NamedIndividual", inner)) => {
                                if let Some(iri) = inner
                                    .first()
                                    .and_then(Node::as_atom)
                                    .and_then(|t| names.full(t))
                                {
                                    declared_individuals.insert(iri);
                                }
                            }
                            Some(Node::List("Class", inner)) => {
                                if let Some(iri) = inner
                                    .first()
                                    .and_then(Node::as_atom)
                                    .and_then(|t| names.full(t))
                                {
                                    declared_classes.insert(iri);
                                }
                            }
                            _ => {}
                        }
                        continue;
                    }
                    "FunctionalDataProperty" if args.len() == 1 => {
                        if let Some(p) = name(0) {
                            axioms.push(IdleAxiom {
                                start,
                                kind: *kind,
                                members: vec![p],
                                individuals: Vec::new(),
                                classes: Vec::new(),
                            });
                            continue;
                        }
                    }
                    "DataPropertyRange" if args.len() == 2 => {
                        if let Some(p) = name(0) {
                            // A data range cannot mention classes or individuals,
                            // but kill any IRI atoms inside defensively against punning.
                            let mut used = Vec::new();
                            atoms(args[1], &mut used);
                            killed.extend(used.into_iter().filter_map(|t| names.full(t)));
                            axioms.push(IdleAxiom {
                                start,
                                kind: *kind,
                                members: vec![p],
                                individuals: Vec::new(),
                                classes: Vec::new(),
                            });
                            continue;
                        }
                    }
                    "DataPropertyDomain" if args.len() == 2 => {
                        if let Some(p) = name(0) {
                            // `DataPropertyDomain(p CE)` takes an arbitrary class
                            // expression `CE`: mark every property/name inside `CE`
                            // as used (`killed`) so nested expressions like
                            // `DataSomeValuesFrom(q rdfs:Literal)` keep `q` alive,
                            // and collect any named individuals / undeclared classes
                            // so removing the domain axiom never shrinks `N_I(O)`
                            // or `N_C(O)`. Fail closed on unrecognized syntax.
                            let mut inds = Vec::new();
                            let mut classes = Vec::new();
                            if super::idle_object_properties::collect_class_expr_entities(
                                args[1],
                                &names,
                                &mut inds,
                                &mut classes,
                                &mut killed,
                            ) {
                                let mut used = Vec::new();
                                atoms(args[1], &mut used);
                                killed.extend(used.into_iter().filter_map(|t| names.full(t)));
                                axioms.push(IdleAxiom {
                                    start,
                                    kind: *kind,
                                    members: vec![p],
                                    individuals: inds,
                                    classes,
                                });
                                continue;
                            }
                        }
                    }
                    "SubDataPropertyOf" | "EquivalentDataProperties" | "DisjointDataProperties" => {
                        let members: Option<Vec<String>> = (0..args.len()).map(name).collect();
                        if let Some(members) = members {
                            let valid_arity = match *kind {
                                "SubDataPropertyOf" | "DisjointDataProperties" => members.len() == 2,
                                _ => members.len() >= 2,
                            };
                            if valid_arity {
                                axioms.push(IdleAxiom {
                                    start,
                                    kind: *kind,
                                    members,
                                    individuals: Vec::new(),
                                    classes: Vec::new(),
                                });
                                continue;
                            }
                        }
                    }
                    "SubClassOf" if include_vacuous_restrictions && args.len() == 2 => {
                        let vacuous_prop = match args[1] {
                            Node::List("DataAllValuesFrom", inner) if inner.len() == 2 => inner[0]
                                .as_atom()
                                .and_then(|t| names.full(t))
                                .map(|p| (p, Some(&inner[1]))),
                            Node::List("DataMaxCardinality", inner)
                                if (inner.len() == 2 || inner.len() == 3)
                                    && inner[0]
                                        .as_atom()
                                        .and_then(|s| s.parse::<u64>().ok())
                                        .is_some() =>
                            {
                                inner[1]
                                    .as_atom()
                                    .and_then(|t| names.full(t))
                                    .map(|p| (p, inner.get(2)))
                            }
                            _ => None,
                        };
                        if let Some((p, range_node)) = vacuous_prop {
                            let mut inds = Vec::new();
                            let mut classes = Vec::new();
                            if super::idle_object_properties::collect_class_expr_entities(
                                args[0],
                                &names,
                                &mut inds,
                                &mut classes,
                                &mut killed,
                            ) {
                                let mut lhs_used = Vec::new();
                                atoms(args[0], &mut lhs_used);
                                killed.extend(lhs_used.into_iter().filter_map(|t| names.full(t)));
                                if let Some(rn) = range_node {
                                    let mut rhs_used = Vec::new();
                                    atoms(rn, &mut rhs_used);
                                    killed.extend(rhs_used.into_iter().filter_map(|t| names.full(t)));
                                }
                                axioms.push(IdleAxiom {
                                    start,
                                    kind: *kind,
                                    members: vec![p],
                                    individuals: inds,
                                    classes,
                                });
                                continue;
                            }
                        }
                    }
                    _ => {}
                }
                // Every name in any other axiom is in use.
                collect_atom_tokens(&node, &mut killed_tokens);
            }
        }
    };
    if axioms.is_empty() { return None; }
    for tok in killed_tokens {
        if let Some(iri) = names.full(tok) {
            killed.insert(iri);
        }
    }
    loop {
        let mut changed = false;
        for ax in &axioms {
            match ax.kind {
                "SubDataPropertyOf" if ax.members.len() == 2 => {
                    if killed.contains(&ax.members[0]) && killed.insert(ax.members[1].clone()) { changed = true; }
                }
                "SubDataPropertyOf" => for m in &ax.members { changed |= killed.insert(m.clone()); },
                "EquivalentDataProperties" => {
                    if ax.members.iter().any(|m| killed.contains(m)) {
                        for m in &ax.members { changed |= killed.insert(m.clone()); }
                    }
                }
                _ => {}
            }
        }
        if !changed { break; }
    }
    let mut vacuous_props: FxHashSet<&str> = FxHashSet::default();
    if include_vacuous_restrictions {
        for ax in &axioms {
            if ax.kind == "SubClassOf" && ax.members.len() == 1 && !killed.contains(&ax.members[0])
            {
                vacuous_props.insert(ax.members[0].as_str());
            }
        }
        if vacuous_props.is_empty() {
            return None;
        }
        // Close downward under `SubDataPropertyOf` and `EquivalentDataProperties`:
        // since `killed` is closed upward, every added property is also idle, so
        // setting `v^J = ∅` for all `v ∈ vacuous_props` satisfies every kept and
        // removed axiom without disturbing any non-vacuous property.
        loop {
            let mut changed = false;
            for ax in &axioms {
                match ax.kind {
                    "SubDataPropertyOf" if ax.members.len() == 2 => {
                        if vacuous_props.contains(ax.members[1].as_str())
                            && !killed.contains(&ax.members[0])
                            && vacuous_props.insert(ax.members[0].as_str())
                        {
                            changed = true;
                        }
                    }
                    "EquivalentDataProperties" => {
                        if ax.members.iter().any(|m| vacuous_props.contains(m.as_str())) {
                            for m in &ax.members {
                                if !killed.contains(m) && vacuous_props.insert(m.as_str()) {
                                    changed = true;
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
            if !changed {
                break;
            }
        }
    }
    let is_target = |m: &str| {
        !killed.contains(m) && (!include_vacuous_restrictions || vacuous_props.contains(m))
    };
    let mut spans: BTreeMap<usize, usize> = BTreeMap::new();
    let mut keep_individuals: BTreeMap<String, String> = BTreeMap::new();
    let mut keep_classes: BTreeMap<String, String> = BTreeMap::new();
    for ax in &axioms {
        let removable = match ax.kind {
            "DisjointDataProperties" => ax.members.iter().any(|m| is_target(m)),
            "SubDataPropertyOf" => is_target(&ax.members[0]),
            _ => ax.members.iter().all(|m| is_target(m)),
        };
        if !removable { continue; }
        let mut depth = 0usize;
        for token in tokens(&text[ax.start + ax.kind.len()..]) {
            match token {
                "(" => depth += 1,
                ")" => {
                    depth = depth.checked_sub(1)?;
                    if depth == 0 {
                        spans.insert(ax.start, token.as_ptr() as usize - base + 1);
                        for (iri, tok) in &ax.individuals {
                            if !declared_individuals.contains(iri) {
                                keep_individuals.entry(iri.clone()).or_insert_with(|| tok.clone());
                            }
                        }
                        for (iri, tok) in &ax.classes {
                            if !declared_classes.contains(iri) {
                                keep_classes.entry(iri.clone()).or_insert_with(|| tok.clone());
                            }
                        }
                        break;
                    }
                }
                _ => {}
            }
        }
    }
    if spans.is_empty() { return None; }
    let mut out = String::with_capacity(text.len());
    let mut copied = 0;
    for (start, end) in &spans {
        out.push_str(&text[copied..*start]);
        copied = *end;
    }
    out.push_str(&text[copied..end_of_ontology]);
    if !keep_individuals.is_empty() || !keep_classes.is_empty() {
        out.push('\n');
        for tok in keep_individuals.values() {
            out.push_str(&format!("Declaration(NamedIndividual({tok}))\n"));
        }
        for tok in keep_classes.values() {
            out.push_str(&format!("Declaration(Class({tok}))\n"));
        }
    }
    out.push_str(&text[end_of_ontology..]);
    if std::env::var_os("KM_TIMING").is_some() {
        eprintln!("KM_TIMING idle data properties: {} axiom(s) removed", spans.len());
    }
    Some(out)
}

/// Exact rewrite of data property assertions whose value cannot matter.
///
/// A data property is value-blind when, outside annotations and
/// declarations, it occurs only in positive assertions, in
/// `DataPropertyDomain`, in `DataPropertyRange(p rdfs:Literal)`, in
/// `DataSomeValuesFrom(p rdfs:Literal)` and `DataMinCardinality(1 p)`, and in
/// `SubDataPropertyOf`/`EquivalentDataProperties` with value-blind
/// properties (or below the top data property). Its assertions of a string
/// (plain, language-tagged, `xsd:string`, `xsd:anyURI`: every lexical form is
/// a value) become `ClassAssertion(DataSomeValuesFrom(p rdfs:Literal) a)`.
///
/// The source entails the result. A model of the result becomes a model of
/// the source by adding, for each rewritten assertion, the asserted value to
/// the property and its super-properties: the individual already has a value
/// of each of them, so no `DataSomeValuesFrom(q rdfs:Literal)` changes its
/// extension, and no other class expression reads these properties.
pub fn value_blind(text: &str) -> Option<String> {
    value_blind_impl(
        text,
        false,
        false,
        false,
        true,
        false,
        &format!("<{LITERAL}>"),
    )
    .map(|(out, _, _)| out)
}

/// Fast conservative prefilter: returns `false` ONLY when every `^^` typed
/// literal in `text` is provably a built-in OWL 2 datatype under the parsed
/// `Prefix(...)` bindings. Any non-OWL-2 datatype, unknown full IRI, or
/// non-standard/rebound prefix conservatively returns `true`.
pub(crate) fn has_non_owl2_typed_literal(text: &str) -> bool {
    if !text.contains("^^") {
        return false;
    }
    let mut parser = Parser::new(text.trim_start_matches('\u{feff}'));
    let Some(names) = Names::parse(&mut parser) else {
        return true;
    };
    let standard_prefix = |name: &str, expected_ns: &str| -> bool {
        names.prefixes.get(name).map(String::as_str) == Some(expected_ns)
    };
    let xsd_std = standard_prefix("xsd", "http://www.w3.org/2001/XMLSchema#");
    let rdf_std = standard_prefix("rdf", "http://www.w3.org/1999/02/22-rdf-syntax-ns#");
    let rdfs_std = standard_prefix("rdfs", "http://www.w3.org/2000/01/rdf-schema#");
    let owl_std = standard_prefix("owl", "http://www.w3.org/2002/07/owl#");

    for (pos, _) in text.match_indices("^^") {
        let rest = text[pos + 2..].trim_start();
        if let Some(after_lt) = rest.strip_prefix('<') {
            let Some(end) = after_lt.find('>') else {
                return true;
            };
            if !super::free_datatypes::is_owl2_datatype(&after_lt[..end]) {
                return true;
            }
            continue;
        }
        let tok_len = rest
            .bytes()
            .take_while(|b| !b.is_ascii_whitespace() && !matches!(b, b'(' | b')' | b'"' | b'<'))
            .count();
        let tok = &rest[..tok_len];
        let known = if let Some(local) = tok.strip_prefix("xsd:") {
            xsd_std
                && matches!(
                    local,
                    "string"
                        | "normalizedString"
                        | "token"
                        | "language"
                        | "Name"
                        | "NCName"
                        | "NMTOKEN"
                        | "boolean"
                        | "decimal"
                        | "integer"
                        | "nonNegativeInteger"
                        | "nonPositiveInteger"
                        | "positiveInteger"
                        | "negativeInteger"
                        | "long"
                        | "int"
                        | "short"
                        | "byte"
                        | "unsignedLong"
                        | "unsignedInt"
                        | "unsignedShort"
                        | "unsignedByte"
                        | "double"
                        | "float"
                        | "hexBinary"
                        | "base64Binary"
                        | "anyURI"
                        | "dateTime"
                        | "dateTimeStamp"
                )
        } else if let Some(local) = tok.strip_prefix("rdf:") {
            rdf_std && matches!(local, "PlainLiteral" | "XMLLiteral" | "langString")
        } else if let Some(local) = tok.strip_prefix("rdfs:") {
            rdfs_std && local == "Literal"
        } else if let Some(local) = tok.strip_prefix("owl:") {
            owl_std && matches!(local, "real" | "rational")
        } else {
            false
        };
        if !known {
            return true;
        }
    }
    false
}

/// Post-`free_datatypes` value-blind rewrite for unknown datatypes: rewrites
/// ONLY unconstrained unknown-datatype assertions (including pure-free
/// `FunctionalDataProperty` hierarchies; never OWL 2 strings or plain
/// literals), so it is a guaranteed no-op on strict-valid OWL 2 DL inputs.
pub fn value_blind_free_only(text: &str) -> Option<String> {
    let allow_free = super::conformance::unknown_datatypes_free();
    if !allow_free {
        return None;
    }
    value_blind_impl(
        text,
        true,
        true,
        true,
        true,
        false,
        &format!("<{LITERAL}>"),
    )
    .map(|(out, _, _)| out)
}

/// Internal helper invoked by [`super::free_datatypes::encode`] (when
/// `!reads_values` and shared positive unknown-datatype assertions remain
/// after Stage 1): rewrites only provably value-blind (or pure-free
/// functional) unknown-datatype assertions, returning `(rewritten, count,
/// raw_datatype_tokens)` without setting env vars or emitting a separate
/// `KM_TIMING value-blind` line.
pub(crate) fn value_blind_free_only_for_free_datatypes(
    text: &str,
    rdfs_spelling: &str,
    has_functional_dp: bool,
) -> Option<(String, usize, BTreeSet<String>)> {
    value_blind_impl(
        text,
        true,
        true,
        has_functional_dp,
        false,
        true,
        rdfs_spelling,
    )
}

fn value_blind_impl(
    text: &str,
    free_dt_only: bool,
    allow_free_datatypes: bool,
    track_functional_free: bool,
    emit_timing: bool,
    for_free_datatypes: bool,
    rdfs_spelling: &str,
) -> Option<(String, usize, BTreeSet<String>)> {
    if (!for_free_datatypes && std::env::var_os("KM_NO_IDLE_DATA_PROPERTIES").is_some())
        || !text.contains("DataPropertyAssertion")
        || (free_dt_only && (!allow_free_datatypes || !has_non_owl2_typed_literal(text)))
    {
        return None;
    }
    let track_functional_free = free_dt_only && allow_free_datatypes && track_functional_free;
    let mut parser = Parser::new(text);
    let names = Names::parse(&mut parser)?;
    if parser.next_tok() != Some("Ontology") || parser.next_tok() != Some("(") {
        return None;
    }
    let base = text.as_ptr() as usize;
    let mut killed: BTreeSet<String> = BTreeSet::from([TOP.to_string(), BOTTOM.to_string()]);
    let mut defined_datatypes: BTreeSet<String> = BTreeSet::new();
    let mut functional_props: BTreeSet<String> = BTreeSet::new();
    let mut has_non_free_assertion: BTreeSet<String> = BTreeSet::new();
    let mut non_assertion_iris: BTreeSet<String> = BTreeSet::new();
    let mut other_literals: BTreeSet<String> = BTreeSet::new();
    let mut linked: Vec<Vec<String>> = Vec::new();
    // (start, property IRI, replacement, optional unknown-datatype IRI, resolved literal key, raw datatype token)
    let mut assertions: Vec<(usize, String, String, Option<String>, Option<String>, Option<String>)> =
        Vec::new();
    fn walk(node: &Node<'_>, names: &Names, killed: &mut BTreeSet<String>) {
        let is_literal = |n: &Node<'_>| n.as_atom().and_then(|t| names.full(t)).as_deref() == Some(LITERAL);
        match node {
            Node::Atom(token) => { if let Some(iri) = names.full(token) { killed.insert(iri); } }
            Node::List("Annotation", _) => {}
            Node::List("DataSomeValuesFrom", args) if args.len() == 2 && args[0].as_atom().is_some() && is_literal(&args[1]) => {}
            Node::List("DataMinCardinality", args) if (args.len() == 2 || (args.len() == 3 && is_literal(&args[2])))
                && args[0].as_atom() == Some("1") && args[1].as_atom().is_some() => {}
            Node::List(_, args) => for arg in args { walk(arg, names, killed); },
        }
    }
    fn collect_refs(
        node: &Node<'_>,
        names: &Names,
        iris: &mut BTreeSet<String>,
        lits: &mut BTreeSet<String>,
    ) {
        match node {
            Node::Atom(token) => {
                if let Some(iri) = names.full(token) {
                    iris.insert(iri);
                }
            }
            Node::List("Annotation", _) => {}
            Node::List(_, raw) => {
                let args = strip_annotations(raw);
                let mut i = 0;
                while i < args.len() {
                    if let Some((lit, used)) =
                        super::parse::glue_literal_resolved(&args, i, &names.prefixes)
                    {
                        if let Some(close) = lit.rfind('"') {
                            if let Some(dt) = lit[close + 1..].strip_prefix("^^") {
                                if let Some(dt_iri) = names.full(dt) {
                                    iris.insert(dt_iri);
                                }
                            }
                        }
                        lits.insert(lit);
                        i += used;
                    } else {
                        collect_refs(args[i], names, iris, lits);
                        i += 1;
                    }
                }
            }
        }
    }
    loop {
        match parser.peek() {
            None => return None,
            Some(")") => break,
            Some(_) => {
                let Ok(node) = parser.parse() else { return None };
                let Node::List(kind, raw) = &node else { continue };
                let args = strip_annotations(raw);
                let name = |i: usize| args.get(i).and_then(|n| n.as_atom()).and_then(|t| names.full(t));
                match *kind {
                    "Import" => return None,
                    "Declaration" | "AnnotationAssertion" | "SubAnnotationPropertyOf" | "AnnotationPropertyDomain"
                    | "AnnotationPropertyRange" | "Annotation" => continue,
                    "DatatypeDefinition" => {
                        if let Some(dt) = name(0) {
                            defined_datatypes.insert(dt);
                        }
                    }
                    "FunctionalDataProperty" if track_functional_free && args.len() == 1 => {
                        if let Some(p) = name(0) {
                            functional_props.insert(p);
                            continue;
                        }
                    }
                    "DataPropertyAssertion" => {
                        if let (Some(p), Some(property), Some(individual)) =
                            (name(0), args.first().and_then(|n| n.as_atom()), args.get(1).and_then(|n| n.as_atom()))
                        {
                            if let Some((literal, used)) = super::parse::glue_literal(&args, 2) {
                                let resolved_lit = if track_functional_free {
                                    super::parse::glue_literal_resolved(&args, 2, &names.prefixes)
                                        .map(|(l, _)| l)
                                } else {
                                    None
                                };
                                let (admitted, free_dt, raw_dt) = literal.rfind('"').map_or((false, None, None), |close| {
                                    let rest = &literal[close + 1..];
                                    if !free_dt_only
                                        && (rest.is_empty()
                                            || (rest.len() > 1 && rest.starts_with('@')
                                                && rest[1..].chars().all(|c| c.is_ascii_alphanumeric() || c == '-')))
                                    {
                                        (true, None, None)
                                    } else if let Some(raw_tok) = rest.strip_prefix("^^") {
                                        if let Some(d) = names.full(raw_tok) {
                                            if !free_dt_only
                                                && matches!(
                                                    d.as_str(),
                                                    "http://www.w3.org/2001/XMLSchema#string"
                                                        | "http://www.w3.org/2001/XMLSchema#anyURI"
                                                )
                                            {
                                                (true, None, None)
                                            } else if free_dt_only
                                                && allow_free_datatypes
                                                && !super::free_datatypes::is_owl2_datatype(&d)
                                            {
                                                (true, Some(d), Some(raw_tok.to_string()))
                                            } else {
                                                (false, None, None)
                                            }
                                        } else {
                                            (false, None, None)
                                        }
                                    } else {
                                        (false, None, None)
                                    }
                                });
                                if args.len() == 2 + used {
                                    if admitted && (for_free_datatypes || raw.len() == args.len()) {
                                        if free_dt.is_none() {
                                            has_non_free_assertion.insert(p.clone());
                                        }
                                        assertions.push((
                                            kind.as_ptr() as usize - base,
                                            p,
                                            format!("ClassAssertion(DataSomeValuesFrom({property} {rdfs_spelling}) {individual})"),
                                            free_dt,
                                            resolved_lit,
                                            raw_dt,
                                        ));
                                    } else {
                                        if track_functional_free {
                                            has_non_free_assertion.insert(p);
                                            if let Some(lit) = resolved_lit {
                                                if let Some(close) = lit.rfind('"') {
                                                    if let Some(dt) = lit[close + 1..].strip_prefix("^^") {
                                                        if let Some(dt_iri) = names.full(dt) {
                                                            non_assertion_iris.insert(dt_iri);
                                                        }
                                                    }
                                                }
                                                other_literals.insert(lit);
                                            }
                                        }
                                    }
                                    continue;
                                }
                            }
                        }
                    }
                    "DataPropertyDomain" => if args.len() == 2 && name(0).is_some() {
                        walk(args[1], &names, &mut killed);
                        if track_functional_free {
                            collect_refs(args[1], &names, &mut non_assertion_iris, &mut other_literals);
                        }
                        continue;
                    },
                    "DataPropertyRange" => if name(0).is_some()
                        && args.len() == 2 && args[1].as_atom().and_then(|t| names.full(t)).as_deref() == Some(LITERAL) {
                        continue;
                    },
                    "SubDataPropertyOf" | "EquivalentDataProperties" => {
                        let members: Option<Vec<String>> = (0..args.len()).map(name).collect();
                        if let Some(mut members) = members {
                            let valid_arity = if *kind == "SubDataPropertyOf" {
                                members.len() == 2
                            } else {
                                members.len() >= 2
                            };
                            if valid_arity {
                                if *kind == "SubDataPropertyOf" && members[1] == TOP { members.pop(); }
                                linked.push(members);
                                continue;
                            }
                        }
                    }
                    _ => {}
                }
                walk(&node, &names, &mut killed);
                if track_functional_free {
                    collect_refs(&node, &names, &mut non_assertion_iris, &mut other_literals);
                }
            }
        }
    }
    if assertions.is_empty() { return None; }
    loop {
        let mut changed = false;
        for members in &linked {
            if members.iter().any(|m| killed.contains(m)) {
                for m in members { changed |= killed.insert(m.clone()); }
            }
        }
        if !changed { break; }
    }
    // Under `--unknown-datatypes=free`, a `FunctionalDataProperty` whose
    // hierarchy component carries ONLY positive assertions of unconstrained
    // free datatypes (not mentioned outside `Declaration` and rewritten
    // positive assertions, and sharing no literal with any unrewritten
    // assertion or other axiom) is exact under the singleton interpretation
    // `D^J = Delta_D`, `L^J = v_0`, `p^J = {(x, v_0) | exists v. (x, v) in p^I}`:
    // every individual gets at most one value `v_0`, so `FunctionalDataProperty`
    // holds automatically while class extensions, individuals, object
    // properties, and `DataSomeValuesFrom(p rdfs:Literal)` remain identical.
    if !functional_props.is_empty() {
        loop {
            let mut changed = false;
            for members in &linked {
                if members.iter().any(|m| functional_props.contains(m)) {
                    for m in members {
                        changed |= functional_props.insert(m.clone());
                    }
                }
            }
            if !changed {
                break;
            }
        }
        let mut func_killed = killed.clone();
        func_killed.extend(has_non_free_assertion.into_iter());
        for (_, property, _, free_dt, resolved_lit, _) in &assertions {
            let dt_ok = free_dt.as_ref().is_some_and(|dt| {
                !defined_datatypes.contains(dt) && !non_assertion_iris.contains(dt)
            });
            let lit_ok = resolved_lit
                .as_ref()
                .is_some_and(|lit| !other_literals.contains(lit));
            if !dt_ok || !lit_ok {
                func_killed.insert(property.clone());
            }
        }
        loop {
            let before = func_killed.len();
            for members in &linked {
                if members.iter().any(|m| func_killed.contains(m)) {
                    for m in members {
                        func_killed.insert(m.clone());
                    }
                }
            }
            let mut bad_lits: BTreeSet<&str> = BTreeSet::new();
            for (_, property, _, _, resolved_lit, _) in &assertions {
                if func_killed.contains(property) {
                    if let Some(lit) = resolved_lit.as_deref() {
                        bad_lits.insert(lit);
                    }
                }
            }
            if !bad_lits.is_empty() {
                for (_, property, _, _, resolved_lit, _) in &assertions {
                    if resolved_lit.as_deref().is_some_and(|lit| bad_lits.contains(lit)) {
                        func_killed.insert(property.clone());
                    }
                }
            }
            if func_killed.len() == before {
                break;
            }
        }
        for p in &functional_props {
            if func_killed.contains(p) {
                killed.insert(p.clone());
            }
        }
    }
    let mut out = String::with_capacity(text.len());
    let mut copied = 0;
    let mut count = 0usize;
    let mut raw_dts: BTreeSet<String> = BTreeSet::new();
    for (start, property, replacement, free_dt, _, raw_dt) in &assertions {
        if killed.contains(property) { continue; }
        if free_dt.as_ref().is_some_and(|dt| defined_datatypes.contains(dt)) { continue; }
        let mut depth = 0usize;
        let mut end = None;
        for token in tokens(&text[start + "DataPropertyAssertion".len()..]) {
            match token {
                "(" => depth += 1,
                ")" => {
                    depth = depth.checked_sub(1)?;
                    if depth == 0 { end = Some(token.as_ptr() as usize - base + 1); break; }
                }
                _ => {}
            }
        }
        out.push_str(&text[copied..*start]);
        out.push_str(replacement);
        copied = end?;
        count += 1;
        if let Some(dt) = raw_dt {
            raw_dts.insert(dt.clone());
        }
    }
    if count == 0 { return None; }
    out.push_str(&text[copied..]);
    if emit_timing && std::env::var_os("KM_TIMING").is_some() {
        eprintln!("KM_TIMING value-blind data properties: {count} assertion(s) read as having some value");
    }
    Some((out, count, raw_dts))
}

/// Exact rewrite of unconstrained `rdfs:Literal`-only data properties to
/// ordinary fresh classes.
///
/// # Proof obligation
///
/// Suppose a closed `SubDataPropertyOf`/`EquivalentDataProperties` component
/// `P` of named data properties (excluding `owl:topDataProperty` and
/// `owl:bottomDataProperty`) occurs, outside annotations and declarations,
/// only in:
///
/// * `DataPropertyDomain(p C)`
/// * `DataPropertyRange(p rdfs:Literal)`
/// * `FunctionalDataProperty(p)`
/// * `SubDataPropertyOf(p q)` (with `q` in `P` or `owl:topDataProperty`)
/// * `EquivalentDataProperties(p1 ... pk)` (all in `P`)
/// * `DataSomeValuesFrom(p rdfs:Literal)`, `DataMinCardinality(1 p [rdfs:Literal])`
/// * `DataMaxCardinality(0 p [rdfs:Literal])`, `DataExactCardinality(0 p [rdfs:Literal])`
/// * `DataMinCardinality(0 p [rdfs:Literal])`, `DataAllValuesFrom(p rdfs:Literal)`
/// * and, when `p` is functional (directly or via a functional super-property),
///   `DataExactCardinality(1 p [rdfs:Literal])` and
///   `DataMaxCardinality(1 p [rdfs:Literal])`.
///
/// Note that no removed axiom (`Declaration(DataProperty(p))`,
/// `DataPropertyRange(p rdfs:Literal)`, `FunctionalDataProperty(p)`,
/// `SubDataPropertyOf(p owl:topDataProperty)`) mentions any named individual or
/// source class, and `DataPropertyDomain(p C)` preserves `C` verbatim as
/// `SubClassOf(Has_p C)` (recursively rewriting nested `P` expressions inside
/// `C`). Hence `N_I(O') = N_I(O)` and `N_C(O') = N_C(O) union {Has_p : p in P}`.
///
/// Replacing each `p in P` by a fresh class `Has_p` (`Has_p^I = {x : exists v,
/// (x, v) in p^I}`) is a model-preserving bijection modulo `P` and `{Has_p}`:
/// * Every model `I` of `O` expands to a model of `O'` via that definition of
///   `Has_p^I` without changing any source class, individual, object property,
///   or non-`P` data property (in particular, every `DLSafeRule` ground
///   instance has the exact same truth value, including rules whose `ClassAtom`
///   contained a rewritten `DataSomeValuesFrom(p rdfs:Literal)`).
/// * Conversely, every model `J` of `O'` expands to a model of `O` without
///   altering any source class, individual, object property, or non-`P` data
///   property by picking one fixed value `v_0` of the non-empty OWL 2 data
///   domain `rdfs:Literal^J` and setting `p^J = {(x, v_0) : x in Has_p^J}`,
///   which satisfies `FunctionalDataProperty`, `rdfs:Literal` range, inclusions,
///   equivalences, domains, and every rewritten existential/cardinality
///   expression (including `DataExactCardinality(1)` / `DataMaxCardinality(1)`
///   on functional properties).
/// * Therefore `O` and `O'` are equisatisfiable (an inconsistent `O` stays
///   inconsistent), preserve all facts between named individuals outside `P`,
///   and have identical named-class subsumptions and unsatisfiable classes once
///   [`EXISTENCE_NAMESPACE`] is filtered out of a transitively closed output.
///
/// `KM_NO_IDLE_DATA_PROPERTIES` disables this rewrite. The caller must filter
/// the returned exact fresh class IRIs from published subsumptions and
/// unsatisfiable lists.
pub fn existence_only(text: &str) -> Option<String> {
    existence_only_tracked(text).map(|(out, _)| out)
}

/// [`existence_only`], returning `(rewritten_source, fresh_class_iris)` where
/// `fresh_class_iris` contains the exact full IRIs (without `<...>`) generated
/// in this run.
pub fn existence_only_tracked(text: &str) -> Option<(String, BTreeSet<String>)> {
    if std::env::var_os("KM_NO_IDLE_DATA_PROPERTIES").is_some()
        || !has_existence_only_candidate(text)
    {
        return None;
    }
    let mut parser = Parser::new(text);
    let names = Names::parse(&mut parser)?;
    if parser.next_tok() != Some("Ontology") || parser.next_tok() != Some("(") {
        return None;
    }
    let base = text.as_ptr() as usize;

    #[derive(Clone, Copy)]
    enum ExprKind {
        Has,
        NotHas,
        Top,
    }
    enum Edit {
        Remove { start: usize, end: usize, prop: String },
        DomainPrefix { start: usize, c_start: usize, prop: String },
        SubData { start: usize, end: usize, sub: String, sup: String },
        EquivData { start: usize, end: usize, members: Vec<String> },
        Expr { start: usize, end: usize, prop: String, kind: ExprKind },
    }

    let mut killed_tokens: FxHashSet<&str> = FxHashSet::default();
    let mut functional: FxHashSet<String> = FxHashSet::default();
    let mut needs_functional: FxHashSet<String> = FxHashSet::default();
    let mut sub_pairs: Vec<(String, String)> = Vec::new();
    let mut equiv_groups: Vec<Vec<String>> = Vec::new();
    let mut used_props: BTreeSet<String> = BTreeSet::new();
    let mut edits: Vec<Edit> = Vec::new();

    struct ExprWalk<'a, 't> {
        text: &'t str,
        base: usize,
        names: &'a Names,
        killed_tokens: &'a mut FxHashSet<&'t str>,
        needs_functional: &'a mut FxHashSet<String>,
        used_props: &'a mut BTreeSet<String>,
        edits: &'a mut Vec<Edit>,
    }

    impl<'t> ExprWalk<'_, 't> {
        fn is_literal(&self, node: &Node<'_>) -> bool {
            node.as_atom()
                .and_then(|t| self.names.full(t))
                .as_deref()
                == Some(LITERAL)
        }

        fn visit(&mut self, node: &Node<'t>) -> bool {
            match node {
                Node::Atom(token) => {
                    self.killed_tokens.insert(token);
                    true
                }
                Node::List("Annotation", _) => true,
                Node::List(kind, args) => {
                    let matched: Option<(String, ExprKind, bool)> = match *kind {
                        "DataSomeValuesFrom" if args.len() == 2 && self.is_literal(&args[1]) => {
                            args[0]
                                .as_atom()
                                .and_then(|t| self.names.full(t))
                                .map(|p| (p, ExprKind::Has, false))
                        }
                        "DataAllValuesFrom" if args.len() == 2 && self.is_literal(&args[1]) => {
                            args[0]
                                .as_atom()
                                .and_then(|t| self.names.full(t))
                                .map(|p| (p, ExprKind::Top, false))
                        }
                        "DataMinCardinality"
                            if args.len() == 2 || (args.len() == 3 && self.is_literal(&args[2])) =>
                        {
                            match (
                                args[0].as_atom(),
                                args[1].as_atom().and_then(|t| self.names.full(t)),
                            ) {
                                (Some("1"), Some(p)) => Some((p, ExprKind::Has, false)),
                                (Some("0"), Some(p)) => Some((p, ExprKind::Top, false)),
                                _ => None,
                            }
                        }
                        "DataMaxCardinality"
                            if args.len() == 2 || (args.len() == 3 && self.is_literal(&args[2])) =>
                        {
                            match (
                                args[0].as_atom(),
                                args[1].as_atom().and_then(|t| self.names.full(t)),
                            ) {
                                (Some("0"), Some(p)) => Some((p, ExprKind::NotHas, false)),
                                (Some("1"), Some(p)) => Some((p, ExprKind::Top, true)),
                                _ => None,
                            }
                        }
                        "DataExactCardinality"
                            if args.len() == 2 || (args.len() == 3 && self.is_literal(&args[2])) =>
                        {
                            match (
                                args[0].as_atom(),
                                args[1].as_atom().and_then(|t| self.names.full(t)),
                            ) {
                                (Some("0"), Some(p)) => Some((p, ExprKind::NotHas, false)),
                                (Some("1"), Some(p)) => Some((p, ExprKind::Has, true)),
                                _ => None,
                            }
                        }
                        _ => None,
                    };
                    if let Some((prop, expr_kind, req_func)) = matched {
                        let start = kind.as_ptr() as usize - self.base;
                        let Some(end) = axiom_end(self.text, start) else { return false };
                        if req_func {
                            self.needs_functional.insert(prop.clone());
                        }
                        self.used_props.insert(prop.clone());
                        self.edits.push(Edit::Expr {
                            start,
                            end,
                            prop,
                            kind: expr_kind,
                        });
                        return true;
                    }
                    for arg in args {
                        if !self.visit(arg) {
                            return false;
                        }
                    }
                    true
                }
            }
        }
    }

    let node_start = |node: &Node<'_>| -> usize {
        match node {
            Node::Atom(tok) => tok.as_ptr() as usize - base,
            Node::List(head, _) => head.as_ptr() as usize - base,
        }
    };

    let end_of_ontology = loop {
        let token = parser.peek()?;
        if token == ")" {
            break token.as_ptr() as usize - base;
        }
        if matches!(
            token,
            "AnnotationAssertion"
                | "SubAnnotationPropertyOf"
                | "AnnotationPropertyDomain"
                | "AnnotationPropertyRange"
                | "Annotation"
        ) {
            parser.skip_node().ok()?;
            continue;
        }
        let Ok(node) = parser.parse() else { return None };
        let Node::List(kind, raw) = &node else { continue };
        let args = strip_annotations(raw);
        let name = |i: usize| args.get(i).and_then(|n| n.as_atom()).and_then(|t| names.full(t));
        let start = kind.as_ptr() as usize - base;
        match *kind {
            "Import" => return None,
            "AnnotationAssertion"
            | "SubAnnotationPropertyOf"
            | "AnnotationPropertyDomain"
            | "AnnotationPropertyRange"
            | "Annotation" => continue,
            "Declaration" => {
                if let Some(Node::List("DataProperty", inner)) = args.first() {
                    if let Some(p) = inner.first().and_then(Node::as_atom).and_then(|t| names.full(t)) {
                        let end = axiom_end(text, start)?;
                        edits.push(Edit::Remove { start, end, prop: p });
                    }
                }
                continue;
            }
            "DataPropertyRange" => {
                if let Some(p) = name(0) {
                    if args.len() == 2
                        && args[1]
                            .as_atom()
                            .and_then(|t| names.full(t))
                            .as_deref()
                            == Some(LITERAL)
                    {
                        let end = axiom_end(text, start)?;
                        used_props.insert(p.clone());
                        edits.push(Edit::Remove { start, end, prop: p });
                        continue;
                    }
                }
            }
            "FunctionalDataProperty" => {
                if args.len() == 1 {
                    if let Some(p) = name(0) {
                        let end = axiom_end(text, start)?;
                        functional.insert(p.clone());
                        used_props.insert(p.clone());
                        edits.push(Edit::Remove { start, end, prop: p });
                        continue;
                    }
                }
            }
            "DataPropertyDomain" => {
                if args.len() == 2 {
                    if let Some(p) = name(0) {
                        let c_start = node_start(args[1]);
                        let end = axiom_end(text, start)?;
                        if c_start > start && c_start < end {
                            let mut walker = ExprWalk {
                                text,
                                base,
                                names: &names,
                                killed_tokens: &mut killed_tokens,
                                needs_functional: &mut needs_functional,
                                used_props: &mut used_props,
                                edits: &mut edits,
                            };
                            if !walker.visit(args[1]) {
                                return None;
                            }
                            used_props.insert(p.clone());
                            edits.push(Edit::DomainPrefix {
                                start,
                                c_start,
                                prop: p,
                            });
                            continue;
                        }
                    }
                }
            }
            "SubDataPropertyOf" => {
                if args.len() == 2 {
                    if let (Some(sub), Some(sup)) = (name(0), name(1)) {
                        let end = axiom_end(text, start)?;
                        if sup == TOP {
                            used_props.insert(sub.clone());
                            edits.push(Edit::Remove { start, end, prop: sub });
                        } else {
                            used_props.insert(sub.clone());
                            used_props.insert(sup.clone());
                            sub_pairs.push((sub.clone(), sup.clone()));
                            edits.push(Edit::SubData { start, end, sub, sup });
                        }
                        continue;
                    }
                }
            }
            "EquivalentDataProperties" => {
                let members: Option<Vec<String>> = (0..args.len()).map(name).collect();
                if let Some(members) = members {
                    if members.len() >= 2 {
                        let end = axiom_end(text, start)?;
                        for m in &members {
                            used_props.insert(m.clone());
                        }
                        equiv_groups.push(members.clone());
                        edits.push(Edit::EquivData { start, end, members });
                        continue;
                    }
                }
            }
            _ => {}
        }
        let mut walker = ExprWalk {
            text,
            base,
            names: &names,
            killed_tokens: &mut killed_tokens,
            needs_functional: &mut needs_functional,
            used_props: &mut used_props,
            edits: &mut edits,
        };
        if !walker.visit(&node) {
            return None;
        }
    };

    if used_props.is_empty() {
        return None;
    }

    let mut killed: FxHashSet<String> = FxHashSet::default();
    killed.insert(TOP.to_string());
    killed.insert(BOTTOM.to_string());
    for tok in killed_tokens {
        if let Some(iri) = names.full(tok) {
            killed.insert(iri);
        }
    }

    // Close functionality downward along SubDataPropertyOf and across EquivalentDataProperties.
    loop {
        let before = functional.len();
        for (sub, sup) in &sub_pairs {
            if functional.contains(sup) {
                functional.insert(sub.clone());
            }
        }
        for group in &equiv_groups {
            if group.iter().any(|m| functional.contains(m)) {
                for m in group {
                    functional.insert(m.clone());
                }
            }
        }
        if functional.len() == before {
            break;
        }
    }

    for p in &needs_functional {
        if !functional.contains(p) {
            killed.insert(p.clone());
        }
    }

    // Close killed bidirectionally across inclusions and equivalences so every
    // rewritten component is self-contained.
    loop {
        let before = killed.len();
        for (sub, sup) in &sub_pairs {
            if killed.contains(sub) || killed.contains(sup) {
                killed.insert(sub.clone());
                killed.insert(sup.clone());
            }
        }
        for group in &equiv_groups {
            if group.iter().any(|m| killed.contains(m)) {
                for m in group {
                    killed.insert(m.clone());
                }
            }
        }
        if killed.len() == before {
            break;
        }
    }

    if !used_props.iter().any(|prop| !killed.contains(prop)) {
        return None;
    }
    let ns = super::fresh_iri::fresh_namespace(text, EXISTENCE_NAMESPACE_STEM, "#");

    let mut fresh_class: BTreeMap<String, String> = BTreeMap::new();
    let mut fresh_iris: BTreeSet<String> = BTreeSet::new();
    for prop in &used_props {
        if !killed.contains(prop) {
            let idx = fresh_class.len();
            let full_iri = format!("{ns}p_{idx}");
            fresh_class.insert(prop.clone(), format!("<{full_iri}>"));
            fresh_iris.insert(full_iri);
        }
    }
    if fresh_class.is_empty() {
        return None;
    }

    let mut applied: Vec<(usize, usize, String)> = Vec::new();
    for edit in edits {
        match edit {
            Edit::Remove { start, end, prop } => {
                if fresh_class.contains_key(&prop) {
                    applied.push((start, end, String::new()));
                }
            }
            Edit::DomainPrefix { start, c_start, prop } => {
                if let Some(cls) = fresh_class.get(&prop) {
                    applied.push((start, c_start, format!("SubClassOf({cls} ")));
                }
            }
            Edit::SubData { start, end, sub, sup } => {
                if let (Some(sub_c), Some(sup_c)) = (fresh_class.get(&sub), fresh_class.get(&sup)) {
                    applied.push((start, end, format!("SubClassOf({sub_c} {sup_c})")));
                }
            }
            Edit::EquivData { start, end, members } => {
                if members.iter().all(|m| fresh_class.contains_key(m)) {
                    let classes: Vec<&str> = members
                        .iter()
                        .map(|m| fresh_class[m].as_str())
                        .collect();
                    applied.push((start, end, format!("EquivalentClasses({})", classes.join(" "))));
                }
            }
            Edit::Expr { start, end, prop, kind } => {
                if let Some(cls) = fresh_class.get(&prop) {
                    let replacement = match kind {
                        ExprKind::Has => cls.clone(),
                        ExprKind::NotHas => format!("ObjectComplementOf({cls})"),
                        ExprKind::Top => format!("<{THING}>"),
                    };
                    applied.push((start, end, replacement));
                }
            }
        }
    }
    if applied.is_empty() {
        return None;
    }
    applied.sort_by_key(|(start, end, _)| (*start, *end));
    for pair in applied.windows(2) {
        if pair[0].1 > pair[1].0 {
            return None;
        }
    }
    if applied.last().is_some_and(|(_, end, _)| *end > end_of_ontology) {
        return None;
    }

    let mut out = String::with_capacity(text.len() + fresh_class.len() * 64);
    let mut copied = 0usize;
    for (start, end, replacement) in &applied {
        out.push_str(&text[copied..*start]);
        out.push_str(replacement);
        copied = *end;
    }
    out.push_str(&text[copied..end_of_ontology]);
    out.push('\n');
    for cls in fresh_class.values() {
        out.push_str(&format!("Declaration(Class({cls}))\n"));
    }
    out.push_str(&text[end_of_ontology..]);
    if std::env::var_os("KM_TIMING").is_some() {
        eprintln!(
            "KM_TIMING existence-only data properties: {} property(ies) rewritten to fresh classes ({} edit(s))",
            fresh_class.len(),
            applied.len()
        );
    }
    Some((out, fresh_iris))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rewritten(body: &str) -> Option<String> {
        encode(&format!("Prefix(:=<urn:t#>) Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>) Ontology(<urn:t> {body})"))
    }

    #[test]
    fn axioms_of_unused_data_properties_are_removed() {
        let out = rewritten("Declaration(DataProperty(:p)) AnnotationAssertion(:label :p \"p\") \
            DataPropertyRange(:p DataUnionOf(xsd:integer DataOneOf(\"NA\"))) FunctionalDataProperty(:p) \
            DataPropertyDomain(:p :A) SubDataPropertyOf(:p :q) SubDataPropertyOf(:q owl:topDataProperty) \
            DisjointDataProperties(:p :u) SubClassOf(:A DataSomeValuesFrom(:u xsd:string)) DataPropertyRange(:u xsd:string) \
            SubClassOf(:A :B)").unwrap();
        assert!(!out.contains("DataUnionOf") && !out.contains("FunctionalDataProperty") && !out.contains("DataPropertyDomain"), "{out}");
        assert!(!out.contains("SubDataPropertyOf") && !out.contains("DisjointDataProperties"), "{out}");
        assert!(out.contains("DataPropertyRange(:u xsd:string)") && out.contains("SubClassOf(:A :B)"), "{out}");
        assert!(out.contains("Declaration(DataProperty(:p))"), "{out}");
    }

    #[test]
    fn axioms_of_used_data_properties_stay() {
        for source in [
            "DataPropertyRange(:p xsd:integer) DataPropertyAssertion(:p :a \"1\"^^xsd:integer)",
            "DataPropertyRange(:p xsd:integer) SubClassOf(:A DataAllValuesFrom(<urn:t#p> xsd:string))",
            "DataPropertyRange(:p xsd:integer) HasKey(:A () (:p))",
            // A used sub-property gives its super-property values.
            "SubDataPropertyOf(:r :p) DataPropertyRange(:p xsd:integer) SubClassOf(:A DataSomeValuesFrom(:r xsd:string)) \
             DataPropertyRange(:r xsd:string)",
            "EquivalentDataProperties(:r :p) DataPropertyRange(:p xsd:integer) DataPropertyAssertion(:r :a \"x\") \
             DataPropertyRange(:r xsd:string)",
            "SubDataPropertyOf(owl:topDataProperty :p) DataPropertyRange(:p xsd:integer)",
            "DataPropertyDomain(owl:topDataProperty :A)",
            "DisjointDataProperties(:p :q :r)",
            // `DataPropertyDomain` with nested data-property expression keeps `:q` alive.
            "DataPropertyDomain(:p DataSomeValuesFrom(:q rdfs:Literal)) DataPropertyDomain(:q :B) \
             SubClassOf(:A DataMinCardinality(1 :p))",
        ] {
            assert!(rewritten(source).is_none(), "{source}");
        }
        // Removing an idle `DataPropertyDomain` whose class expression mentions an
        // undeclared named individual or class must preserve their declarations.
        let preserved = rewritten(
            "DataPropertyDomain(:p ObjectIntersectionOf(:UndeclaredC ObjectOneOf(:a)))",
        )
        .unwrap();
        assert!(!preserved.contains("DataPropertyDomain"), "{preserved}");
        assert!(preserved.contains("Declaration(NamedIndividual(:a))"), "{preserved}");
        assert!(preserved.contains("Declaration(Class(:UndeclaredC))"), "{preserved}");
    }

    fn blind(body: &str) -> Option<String> {
        value_blind(&format!("Prefix(:=<urn:t#>) Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>) Ontology(<urn:t> {body})"))
    }

    #[test]
    fn string_values_of_value_blind_properties_become_some_value() {
        let out = blind("DataPropertyAssertion(:p :a \"x y\"@en) DataPropertyAssertion(:p :b \"z\") \
            DataPropertyAssertion(:p :c \"7\"^^xsd:integer) DataPropertyDomain(:p :A) SubDataPropertyOf(:p :q) \
            SubClassOf(DataSomeValuesFrom(:q rdfs:Literal) :B) DataPropertyAssertion(:u :a \"u\"^^xsd:anyURI)").unwrap();
        assert!(out.contains("ClassAssertion(DataSomeValuesFrom(:p <http://www.w3.org/2000/01/rdf-schema#Literal>) :a)"), "{out}");
        assert!(out.contains("ClassAssertion(DataSomeValuesFrom(:p <http://www.w3.org/2000/01/rdf-schema#Literal>) :b)"), "{out}");
        assert!(out.contains("ClassAssertion(DataSomeValuesFrom(:u <http://www.w3.org/2000/01/rdf-schema#Literal>) :a)"), "{out}");
        assert!(out.contains("DataPropertyAssertion(:p :c \"7\"^^xsd:integer)"), "{out}");
    }

    #[test]
    fn values_that_an_axiom_can_read_stay() {
        for rest in [
            "FunctionalDataProperty(:p)",
            "DataPropertyRange(:p xsd:string)",
            "SubClassOf(:A DataHasValue(:p \"x\"))",
            "SubClassOf(:A DataAllValuesFrom(:p xsd:string))",
            "SubClassOf(:A DataSomeValuesFrom(:p xsd:string))",
            "SubClassOf(:A DataMaxCardinality(1 :p))",
            "SubClassOf(:A DataMinCardinality(2 :p))",
            "HasKey(:A () (:p))",
            "NegativeDataPropertyAssertion(:p :b \"x\")",
            "DisjointDataProperties(:p :q)",
            "SubDataPropertyOf(:p :q) FunctionalDataProperty(:q)",
            "SubDataPropertyOf(:r :p) SubClassOf(:A DataHasValue(:r \"x\"))",
            "DLSafeRule(Body(DataPropertyAtom(:p Variable(:x) Variable(:v))) Head(ClassAtom(:A Variable(:x))))",
        ] {
            assert!(blind(&format!("DataPropertyAssertion(:p :a \"x\") {rest}")).is_none(), "{rest}");
        }
    }

    #[test]
    fn value_blind_rewrites_unknown_datatypes_only_in_free_mode() {
        let _lock = crate::test_env::write();
        let shared = "DataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date) \
                      DataPropertyAssertion(:p :b \"2020-01-01\"^^xsd:date)";
        {
            let _free = crate::test_env::EnvVar::remove("KM_UNKNOWN_DATATYPES");
            assert!(blind(shared).is_none(), "strict mode must not rewrite xsd:date");
        }
        {
            let _free = crate::test_env::EnvVar::set("KM_UNKNOWN_DATATYPES", "free");
            // Pre-free `value_blind` must leave non-OWL-2 typed literals for
            // `free_datatypes::encode` so free-datatype notes stay identical to base.
            assert!(
                blind(shared).is_none(),
                "pre-free value_blind must not steal xsd:date before free_datatypes::encode"
            );
            let blind_post = |body: &str| {
                value_blind_free_only(&format!(
                    "Prefix(:=<urn:t#>) Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>) Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>) Ontology(<urn:t> {body})"
                ))
            };
            let out = blind_post(shared).expect("free mode post-free rewrites shared xsd:date on value-blind property");
            assert!(out.contains("ClassAssertion(DataSomeValuesFrom(:p <http://www.w3.org/2000/01/rdf-schema#Literal>) :a)"), "{out}");
            assert!(out.contains("ClassAssertion(DataSomeValuesFrom(:p <http://www.w3.org/2000/01/rdf-schema#Literal>) :b)"), "{out}");
            // Negative assertion kills `:p` so clashes remain untouched.
            assert!(
                blind_post(&format!("{shared} NegativeDataPropertyAssertion(:p :a \"2020-01-01\"^^xsd:date)")).is_none(),
                "negative assertion must kill value-blind rewrite"
            );
            // Defined datatype is not a free unknown datatype.
            assert!(
                blind_post("DatatypeDefinition(:myDt xsd:integer) DataPropertyAssertion(:p :a \"1\"^^:myDt)").is_none(),
                "defined datatype must not be rewritten by value_blind"
            );
        }
    }

    #[test]
    fn value_blind_rewrites_functional_pure_free_datatype_only_when_exact() {
        let _lock = crate::test_env::write();
        let blind_post = |body: &str| {
            value_blind_free_only(&format!(
                "Prefix(:=<urn:t#>) Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>) Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>) Ontology(<urn:t> {body})"
            ))
        };
        let func_shared = "FunctionalDataProperty(:p) \
            DataPropertyRange(:p rdfs:Literal) \
            DataPropertyAssertion(:p :a \"2008-03-26\"^^xsd:date) \
            DataPropertyAssertion(:p :b \"2008-03-26\"^^xsd:date) \
            DataPropertyAssertion(:p :c \"2008-03-28\"^^xsd:date)";
        {
            let _strict = crate::test_env::EnvVar::remove("KM_UNKNOWN_DATATYPES");
            assert!(blind_post(func_shared).is_none(), "strict mode must not rewrite functional xsd:date");
        }
        {
            let _free = crate::test_env::EnvVar::set("KM_UNKNOWN_DATATYPES", "free");
            assert!(
                blind(func_shared).is_none(),
                "pre-free value_blind leaves functional properties for free_datatypes first"
            );
            let out = blind_post(func_shared)
                .expect("free mode post-free rewrites pure-free functional property with shared xsd:date");
            assert!(!out.contains("DataPropertyAssertion"), "{out}");
            assert!(out.contains("ClassAssertion(DataSomeValuesFrom(:p <http://www.w3.org/2000/01/rdf-schema#Literal>) :a)"), "{out}");
            assert!(out.contains("ClassAssertion(DataSomeValuesFrom(:p <http://www.w3.org/2000/01/rdf-schema#Literal>) :b)"), "{out}");
            assert!(out.contains("ClassAssertion(DataSomeValuesFrom(:p <http://www.w3.org/2000/01/rdf-schema#Literal>) :c)"), "{out}");

            // Every negative soundness guard must decline rewriting `:p`.
            for (label, body) in [
                (
                    "owl2_string_literal_on_functional",
                    "FunctionalDataProperty(:p) DataPropertyAssertion(:p :a \"x\"^^xsd:string)",
                ),
                (
                    "mixed_free_and_int_on_functional",
                    "FunctionalDataProperty(:p) \
                     DataPropertyAssertion(:p :a \"2008-03-26\"^^xsd:date) \
                     DataPropertyAssertion(:p :a \"1\"^^xsd:integer)",
                ),
                (
                    "shared_literal_with_killed_int_range_prop",
                    "FunctionalDataProperty(:p) \
                     DataPropertyAssertion(:p :a \"2008-03-26\"^^xsd:date) \
                     DataPropertyRange(:q xsd:integer) \
                     DataPropertyAssertion(:q :b \"2008-03-26\"^^xsd:date)",
                ),
                (
                    "shared_literal_with_functional_int_prop",
                    "FunctionalDataProperty(:p) FunctionalDataProperty(:q) \
                     DataPropertyAssertion(:p :a \"v\"^^:myDt) \
                     DataPropertyAssertion(:q :b \"v\"^^:myDt) \
                     DataPropertyAssertion(:q :b \"1\"^^xsd:integer)",
                ),
                (
                    "shared_literal_mixed_prefix_negative_assertion",
                    "FunctionalDataProperty(:p) \
                     DataPropertyAssertion(:p :a \"2008-03-26\"^^xsd:date) \
                     NegativeDataPropertyAssertion(:q :b \"2008-03-26\"^^<http://www.w3.org/2001/XMLSchema#date>)",
                ),
                (
                    "datatype_used_in_non_weakening_some",
                    "FunctionalDataProperty(:p) \
                     DataPropertyAssertion(:p :a \"2008-03-26\"^^xsd:date) \
                     SubClassOf(DataSomeValuesFrom(:q xsd:date) :B)",
                ),
                (
                    "datatype_defined",
                    "DatatypeDefinition(:myDt xsd:integer) \
                     FunctionalDataProperty(:p) \
                     DataPropertyAssertion(:p :a \"1\"^^:myDt)",
                ),
                (
                    "disjoint_data_properties",
                    "FunctionalDataProperty(:p) DisjointDataProperties(:p :q) \
                     DataPropertyAssertion(:p :a \"2008-03-26\"^^xsd:date)",
                ),
                (
                    "subproperty_has_owl2_literal",
                    "SubDataPropertyOf(:r :p) FunctionalDataProperty(:p) \
                     DataPropertyAssertion(:p :a \"2008-03-26\"^^xsd:date) \
                     DataPropertyAssertion(:r :b \"1\"^^xsd:integer)",
                ),
                (
                    "rule_mentions_datatype",
                    "FunctionalDataProperty(:p) \
                     DataPropertyAssertion(:p :a \"2008-03-26\"^^xsd:date) \
                     DLSafeRule(Body(DataRangeAtom(xsd:date Variable(:v))) Head(ClassAtom(:A :a)))",
                ),
            ] {
                let res = blind_post(body);
                assert!(
                    res.is_none() || !res.as_ref().unwrap().contains("DataSomeValuesFrom(:p "),
                    "guard failed for {label}: {res:?}"
                );
            }

            // `value_blind_free_only` rewrites unknown-datatype assertions
            // (functional and non-functional) while leaving OWL 2 strings and
            // plain literals untouched.
            let free_only = |body: &str| {
                value_blind_free_only(&format!(
                    "Prefix(:=<urn:t#>) Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>) Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>) Ontology(<urn:t> {body})"
                ))
            };
            assert!(
                free_only(
                    "DataPropertyAssertion(:s :a \"plain\") \
                     DataPropertyAssertion(:s :b \"hi\"@en) \
                     DataPropertyAssertion(:s :c \"str\"^^xsd:string)"
                )
                .is_none(),
                "value_blind_free_only must never touch OWL 2 strings/plain literals"
            );
            let mixed_out = free_only(&format!(
                "{func_shared} DataPropertyAssertion(:s :a \"keep\"^^xsd:string)"
            ))
            .expect("value_blind_free_only rewrites shared functional xsd:date");
            assert!(
                mixed_out.contains("DataPropertyAssertion(:s :a \"keep\"^^xsd:string)"),
                "OWL 2 string assertion must remain untouched: {mixed_out}"
            );
            assert!(
                !mixed_out.contains("xsd:date"),
                "pure-free functional xsd:date assertions must be rewritten: {mixed_out}"
            );
            // Prefilter fast-skips OWL 2 datatypes and preserves rebound prefixes.
            assert!(!has_non_owl2_typed_literal(
                "Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>) Ontology(<urn:t> DataPropertyAssertion(:p :a \"1\"^^xsd:integer) DataPropertyAssertion(:p :b \"true\"^^xsd:boolean))"
            ));
            assert!(has_non_owl2_typed_literal(
                "Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>) Ontology(<urn:t> DataPropertyAssertion(:p :a \"2008-03-26\"^^xsd:date))"
            ));
            assert!(has_non_owl2_typed_literal(
                "Prefix(xsd:=<http://example.org/custom#>) Ontology(<urn:t> DataPropertyAssertion(:p :a \"1\"^^xsd:integer))"
            ));
            // MINOR #2: leading `# Ontology(` comment must not defeat prefix parsing.
            assert!(!has_non_owl2_typed_literal(
                "# Ontology( decoy in leading comment\nPrefix(xsd:=<http://www.w3.org/2001/XMLSchema#>) Ontology(<urn:t> DataPropertyAssertion(:p :a \"1\"^^xsd:integer))"
            ));
        }
    }

    fn exist(body: &str) -> Option<String> {
        existence_only(&format!(
            "Prefix(:=<urn:t#>) Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>) Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>) Ontology(<urn:t> {body})"
        ))
    }

    #[test]
    fn existence_only_rewrites_unconstrained_literal_data_properties() {
        let out = exist(
            "Declaration(DataProperty(:p)) Declaration(DataProperty(:q)) Declaration(DataProperty(:f)) \
             SubDataPropertyOf(:p :q) DataPropertyDomain(:p :A) DataPropertyDomain(:q :B) \
             DataPropertyRange(:p rdfs:Literal) FunctionalDataProperty(:f) \
             DataPropertyDomain(:f :C) DataPropertyRange(:f rdfs:Literal) \
             SubClassOf(:D DataMinCardinality(1 :p)) \
             SubClassOf(:E DataExactCardinality(1 :f)) \
             SubClassOf(:F DataMaxCardinality(0 :q)) \
             SubClassOf(:G DataMaxCardinality(1 :f)) \
             SubClassOf(:H DataSomeValuesFrom(:p rdfs:Literal))",
        )
        .unwrap();
        assert!(!out.contains("DataProperty"), "{out}");
        assert!(!out.contains("DataMinCardinality"), "{out}");
        assert!(!out.contains("DataExactCardinality"), "{out}");
        assert!(!out.contains("DataMaxCardinality"), "{out}");
        assert!(!out.contains("DataSomeValuesFrom"), "{out}");
        assert!(out.contains("Declaration(Class(<urn:km:internal:existence-data#p_0>))"), "{out}");
        assert!(out.contains("ObjectComplementOf(<urn:km:internal:existence-data#p_"), "{out}");
        assert!(out.contains("SubClassOf(:G <http://www.w3.org/2002/07/owl#Thing>)"), "{out}");
    }

    #[test]
    fn existence_only_keeps_nonfunctional_exact_one_and_constrained_properties() {
        for body in [
            // Non-functional DataExactCardinality(1) distinguishes 1 vs 2 values.
            "SubClassOf(:A DataExactCardinality(1 :p))",
            "SubClassOf(:A DataMaxCardinality(1 :p))",
            "SubClassOf(:A DataMinCardinality(2 :p))",
            // Constrained datatype range.
            "DataPropertyRange(:p xsd:integer) SubClassOf(:A DataMinCardinality(1 :p))",
            "SubClassOf(:A DataSomeValuesFrom(:p xsd:string))",
            "SubClassOf(:A DataAllValuesFrom(:p xsd:string))",
            "SubClassOf(:A DataHasValue(:p \"x\"))",
            // Coupled to a constrained super-property or sub-property.
            "SubDataPropertyOf(:p :q) DataPropertyRange(:q xsd:integer) SubClassOf(:A DataMinCardinality(1 :p))",
            "SubDataPropertyOf(:p :q) DataPropertyRange(:p xsd:integer) SubClassOf(:A DataMinCardinality(1 :q))",
            // Disjointness, keys, rules, assertions.
            "DisjointDataProperties(:p :q) SubClassOf(:A DataMinCardinality(1 :p))",
            "HasKey(:A () (:p)) SubClassOf(:A DataMinCardinality(1 :p))",
            "DataPropertyAssertion(:p :a \"x\") SubClassOf(:A DataMinCardinality(1 :p))",
            "DLSafeRule(Body(DataPropertyAtom(:p Variable(:x) Variable(:v))) Head(ClassAtom(:A Variable(:x)))) SubClassOf(:B DataMinCardinality(1 :p))",
        ] {
            assert!(exist(body).is_none(), "should not rewrite: {body}");
        }
        // Inherited functionality from a functional super-property DOES permit Exact(1).
        let inherited = exist(
            "SubDataPropertyOf(:p :q) FunctionalDataProperty(:q) SubClassOf(:A DataExactCardinality(1 :p))",
        );
        assert!(inherited.is_some());
    }

    #[test]
    fn existence_only_prefilter_rejects_unrelated_data_substring_and_accepts_all_keywords() {
        assert!(!has_existence_only_candidate(
            "Ontology(<urn:t> AnnotationAssertion(rdfs:comment :A \"Database DataItem\") Declaration(DataProperty(:p)))"
        ));
        for kw in [
            "DataSomeValuesFrom",
            "DataAllValuesFrom",
            "DataMinCardinality",
            "DataMaxCardinality",
            "DataExactCardinality",
            "DataPropertyRange",
            "DataPropertyDomain",
            "FunctionalDataProperty",
            "SubDataPropertyOf",
            "EquivalentDataProperties",
        ] {
            assert!(
                has_existence_only_candidate(&format!("Ontology(<urn:t> {kw}(:p))")),
                "prefilter missed keyword {kw}"
            );
        }
    }
}
