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
const ISOLATED_CARD_NAMESPACE_STEM: &str = "urn:km:internal:isolated-card-data";

/// Default namespace of the fresh classes added by [`existence_only`]. Live
/// runs track the exact generated class IRIs via [`existence_only_tracked`].
pub const EXISTENCE_NAMESPACE: &str = "urn:km:internal:existence-data#";

const TOP: &str = "http://www.w3.org/2002/07/owl#topDataProperty";
const BOTTOM: &str = "http://www.w3.org/2002/07/owl#bottomDataProperty";
const LITERAL: &str = "http://www.w3.org/2000/01/rdf-schema#Literal";
const THING: &str = "http://www.w3.org/2002/07/owl#Thing";
const NOTHING: &str = "http://www.w3.org/2002/07/owl#Nothing";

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

/// Removes top-level positive `SubClassOf(LHS DataAllValuesFrom(p R))`,
/// `SubClassOf(LHS DataMaxCardinality(n p [R]))` (`n >= 0`), and
/// `SubClassOf(LHS DataMinCardinality(0 p [R]))` axioms, along
/// with any other idle axioms on `p` and its sub/equivalent properties, when
/// `p` (and every sub-property of `p`) is otherwise idle. Setting `p^J = ∅`
/// for those properties (leaving all other properties' interpretations
/// unchanged) makes every removed axiom hold vacuously (`DataMinCardinality(0)`
/// holds identically as `owl:Thing`) while preserving `N_I(O)` and `N_C(O)`
/// via added declarations. Properties that appear only in
/// `DataPropertyRange`/`Domain`/`FunctionalDataProperty` without a vacuous
/// `DataAllValuesFrom`/`DataMaxCardinality`/`DataMinCardinality(0)` are left
/// untouched so strict routing and definer numbering remain unchanged on
/// pure-range fixtures.
pub fn encode_vacuous(text: &str) -> Option<String> {
    encode_impl(text, true)
}

fn encode_impl(text: &str, include_vacuous_restrictions: bool) -> Option<String> {
    if std::env::var_os("KM_NO_IDLE_DATA_PROPERTIES").is_some() {
        return None;
    }
    if include_vacuous_restrictions {
        if !text.contains("DataAllValuesFrom")
            && !text.contains("DataMaxCardinality")
            && !text.contains("DataMinCardinality")
        {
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
                            Node::List("DataMinCardinality", inner)
                                if (inner.len() == 2 || inner.len() == 3)
                                    && inner[0]
                                        .as_atom()
                                        .and_then(|s| s.parse::<u64>().ok())
                                        == Some(0) =>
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
/// properties (or below the top data property). Its assertions of any valid
/// literal in the OWL 2 datatype map (every such literal denotes a value in
/// `Δ_D = rdfs:Literal^I`) become
/// `ClassAssertion(DataSomeValuesFrom(p rdfs:Literal) a)`.
///
/// The source entails the result. A model of the result becomes a model of
/// the source by adding, for each rewritten assertion, the asserted value to
/// the property and its super-properties: the individual already has a value
/// of each of them, so no `DataSomeValuesFrom(q rdfs:Literal)` changes its
/// extension, and no other class expression reads these properties.
fn valid_owl2_concrete_literal(literal: &str, names: &Names) -> bool {
    const XSD_STRING: &str = "http://www.w3.org/2001/XMLSchema#string";
    const OWL_REAL: &str = "http://www.w3.org/2002/07/owl#real";
    let Some(close) = literal.rfind('"') else { return false };
    if !literal.starts_with('"') || close == 0 {
        return false;
    }
    let quoted = &literal[..=close];
    let rest = &literal[close + 1..];
    if rest.is_empty() {
        return super::conformance::lexical::check(quoted, XSD_STRING).is_ok();
    }
    if let Some(tag) = rest.strip_prefix('@') {
        return !tag.is_empty()
            && oxilangtag::LanguageTag::parse(tag).is_ok()
            && super::conformance::lexical::check(quoted, XSD_STRING).is_ok();
    }
    let Some(dt_tok) = rest.strip_prefix("^^") else { return false };
    let Some(dt) = names.full(dt_tok) else { return false };
    if dt == LITERAL || dt == OWL_REAL || !super::conformance::datatypes::builtin(&dt) {
        return false;
    }
    super::conformance::lexical::check(quoted, &dt).is_ok()
}

pub fn value_blind(text: &str) -> Option<String> {
    if std::env::var_os("KM_NO_IDLE_DATA_PROPERTIES").is_some() || !text.contains("DataPropertyAssertion") {
        return None;
    }
    let mut parser = Parser::new(text);
    let names = Names::parse(&mut parser)?;
    if parser.next_tok() != Some("Ontology") || parser.next_tok() != Some("(") {
        return None;
    }
    let base = text.as_ptr() as usize;
    let mut killed: BTreeSet<String> = BTreeSet::from([TOP.to_string(), BOTTOM.to_string()]);
    let mut linked: Vec<Vec<String>> = Vec::new();
    // (start, property IRI, replacement)
    let mut assertions: Vec<(usize, String, String)> = Vec::new();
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
                    "DataPropertyAssertion" => {
                        if let (Some(p), Some(property), Some(individual)) =
                            (name(0), args.first().and_then(|n| n.as_atom()), args.get(1).and_then(|n| n.as_atom()))
                        {
                            if let Some((literal, used)) = super::parse::glue_literal(&args, 2) {
                                let valid = valid_owl2_concrete_literal(&literal, &names);
                                if args.len() == 2 + used {
                                    if valid && raw.len() == args.len() {
                                        assertions.push((kind.as_ptr() as usize - base, p,
                                            format!("ClassAssertion(DataSomeValuesFrom({property} <{LITERAL}>) {individual})")));
                                    }
                                    continue;
                                }
                            }
                        }
                    }
                    "DataPropertyDomain" => if args.len() == 2 && name(0).is_some() {
                        walk(args[1], &names, &mut killed);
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
    let mut out = String::with_capacity(text.len());
    let mut copied = 0;
    let mut count = 0usize;
    for (start, property, replacement) in &assertions {
        if killed.contains(property) { continue; }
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
    }
    if count == 0 { return None; }
    out.push_str(&text[copied..]);
    if std::env::var_os("KM_TIMING").is_some() {
        eprintln!("KM_TIMING value-blind data properties: {count} assertion(s) read as having some value");
    }
    Some(out)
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

fn exact_named_range_size(abs_iri: &str) -> Option<u128> {
    let key = super::datatypes::builtin_datatype_key_abs(abs_iri)?;
    match key {
        "boolean" => Some(2),
        "byte" | "unsignedByte" => Some(256),
        "short" | "unsignedShort" => Some(65_536),
        "int" | "unsignedInt" => Some(1u128 << 32),
        "long" | "unsignedLong" => Some(1u128 << 64),
        // IEEE 754 binary32/binary64 value spaces in OWL 2 (+0.0 != -0.0,
        // single NaN value, plus +INF and -INF).
        "float" => Some((1u128 << 32) - (1u128 << 24) + 3),
        "double" => Some((1u128 << 64) - (1u128 << 53) + 3),
        "rdfs:Literal"
        | "real"
        | "rational"
        | "decimal"
        | "integer"
        | "nonNegativeInteger"
        | "positiveInteger"
        | "nonPositiveInteger"
        | "negativeInteger"
        | "string"
        | "normalizedString"
        | "token"
        | "language"
        | "Name"
        | "NCName"
        | "NMTOKEN"
        | "anyURI"
        | "hexBinary"
        | "base64Binary"
        | "dateTime"
        | "dateTimeStamp"
        | "XMLLiteral" => Some(u128::MAX),
        _ => None,
    }
}

fn named_dt_concept(abs_iri: &str) -> String {
    format!("__dt__{}", super::datatypes::datatype_concept_key_abs(abs_iri))
}

fn has_isolated_card_candidate(text: &str) -> bool {
    text.contains("DataMinCardinality")
        || text.contains("DataMaxCardinality")
        || text.contains("DataExactCardinality")
        || text.contains("DataPropertyRange")
}

/// Exact threshold-class rewrite of isolated data properties with cardinality
/// bounds (`>= 2`) or fillers disjoint from their global `DataPropertyRange`.
///
/// # Proof obligation
///
/// Suppose a named data property `p` (excluding `owl:topDataProperty` and
/// `owl:bottomDataProperty`) occurs, outside annotations, only in:
/// * unannotated `Declaration(DataProperty(p))`,
/// * unannotated `DataPropertyRange(p R_i)` with named OWL 2 built-in ranges
///   having a unique tightest range `R` (`R ⊆ R_i` for all `i`),
/// * unannotated `DataPropertyDomain(p CE)` (with `CE` recursively rewritten),
/// * unannotated `DataPropertyAssertion(p ind lit)` where `lit ∈ R`, and
/// * named-datatype restrictions `DataSomeValuesFrom(p F)`,
///   `DataAllValuesFrom(p F)`, `DataMinCardinality(k p [F])`,
///   `DataMaxCardinality(k p [F])`, `DataExactCardinality(k p [F])`
///   where every filler `F` (default `rdfs:Literal`) is either a super-range
///   of `R`, provably disjoint from `R`, or the single strict sub-range
///   `A ⊊ R` of `p` (with no `DataAllValuesFrom(p A)` and no non-existence
///   cardinality on `R` when `A ⊊ R`).
///
/// Let `S = {1 = s_1 < s_2 < ... < s_m}` be the sorted split points of all
/// restrictions on the active range `A` (`k` for `Min(k)`/`Exact(k)`, `k + 1`
/// for `Max(k)`/`Exact(k)`), and let `K` be the number of distinct asserted
/// values of `p` in `A`. When `|A| >= s_m` and (`K <= 1` or `m == 1` or
/// `s_2 > K`), replacing `[|{v ∈ A : (x,v) ∈ p}| >= s_i]` by fresh monotone
/// classes `E_{s_m} ⊑ ... ⊑ E_{s_1} (⊑ E_any)` is an exact model bijection
/// modulo `p` and the fresh classes, preserving `N_I(O)` and `N_C(O)`,
/// `SameIndividual`, nominals, and `DLSafeRule` truth values.
///
/// Returns `(rewritten_source, fresh_class_iris)` where the caller must strip
/// `fresh_class_iris` from published classification outputs.
pub fn isolated_cardinality_tracked(text: &str) -> Option<(String, BTreeSet<String>)> {
    if std::env::var_os("KM_NO_IDLE_DATA_PROPERTIES").is_some()
        || !has_isolated_card_candidate(text)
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
    enum RestrKind {
        SomeValues,
        AllValues,
        Min(u64),
        Max(u64),
        Exact(u64),
    }

    struct RestrEdit {
        start: usize,
        end: usize,
        prop: String,
        kind: RestrKind,
        filler_iri: String,
    }

    struct DomainEdit {
        start: usize,
        c_start: usize,
        prop: String,
    }

    struct RemoveEdit {
        start: usize,
        end: usize,
        prop: String,
    }

    struct AssertionRec<'t> {
        start: usize,
        end: usize,
        ind_tok: &'t str,
        canon_lit: String,
    }

    let mut killed_tokens: FxHashSet<&str> = FxHashSet::default();
    let mut used_props: BTreeSet<String> = BTreeSet::new();
    let mut ranges: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut assertions: BTreeMap<String, Vec<AssertionRec<'_>>> = BTreeMap::new();
    let mut restr_edits: Vec<RestrEdit> = Vec::new();
    let mut domain_edits: Vec<DomainEdit> = Vec::new();
    let mut remove_edits: Vec<RemoveEdit> = Vec::new();

    struct CardWalk<'a, 't> {
        text: &'t str,
        base: usize,
        names: &'a Names,
        killed_tokens: &'a mut FxHashSet<&'t str>,
        used_props: &'a mut BTreeSet<String>,
        restr_edits: &'a mut Vec<RestrEdit>,
    }

    impl<'t> CardWalk<'_, 't> {
        fn named_datatype_arg(&self, node: &Node<'t>) -> Option<(&'t str, String)> {
            let tok = node.as_atom()?;
            let iri = self.names.full(tok)?;
            exact_named_range_size(&iri)?;
            let dt = named_dt_concept(&iri);
            if !super::datatypes::bridge_tbox_atomic_name(&dt) {
                return None;
            }
            Some((tok, iri))
        }

        fn visit(&mut self, node: &Node<'t>) -> bool {
            match node {
                Node::Atom(token) => {
                    self.killed_tokens.insert(token);
                    true
                }
                Node::List("Annotation", _) => true,
                Node::List(kind, args) => {
                    let matched: Option<(String, RestrKind, String, Option<&'t str>)> =
                        match *kind {
                            "DataSomeValuesFrom" if args.len() == 2 => {
                                if let (Some(p), Some((f_tok, f_iri))) = (
                                    args[0].as_atom().and_then(|t| self.names.full(t)),
                                    self.named_datatype_arg(&args[1]),
                                ) {
                                    Some((p, RestrKind::SomeValues, f_iri, Some(f_tok)))
                                } else {
                                    None
                                }
                            }
                            "DataAllValuesFrom" if args.len() == 2 => {
                                if let (Some(p), Some((f_tok, f_iri))) = (
                                    args[0].as_atom().and_then(|t| self.names.full(t)),
                                    self.named_datatype_arg(&args[1]),
                                ) {
                                    Some((p, RestrKind::AllValues, f_iri, Some(f_tok)))
                                } else {
                                    None
                                }
                            }
                            "DataMinCardinality" | "DataMaxCardinality" | "DataExactCardinality"
                                if args.len() == 2 || args.len() == 3 =>
                            {
                                let k = args[0].as_atom().and_then(|s| s.parse::<u64>().ok());
                                let p = args[1].as_atom().and_then(|t| self.names.full(t));
                                let filler = if args.len() == 3 {
                                    self.named_datatype_arg(&args[2])
                                        .map(|(tok, iri)| (iri, Some(tok)))
                                } else {
                                    Some((LITERAL.to_string(), None))
                                };
                                match (k, p, filler) {
                                    (Some(k), Some(p), Some((f_iri, f_tok))) => {
                                        let rk = match *kind {
                                            "DataMinCardinality" => RestrKind::Min(k),
                                            "DataMaxCardinality" => RestrKind::Max(k),
                                            _ => RestrKind::Exact(k),
                                        };
                                        Some((p, rk, f_iri, f_tok))
                                    }
                                    _ => None,
                                }
                            }
                            _ => None,
                        };
                    if let Some((prop, rk, filler_iri, filler_tok)) = matched {
                        let start = kind.as_ptr() as usize - self.base;
                        let Some(end) = axiom_end(self.text, start) else { return false };
                        if let Some(tok) = filler_tok {
                            self.killed_tokens.insert(tok);
                        }
                        self.used_props.insert(prop.clone());
                        self.restr_edits.push(RestrEdit {
                            start,
                            end,
                            prop,
                            kind: rk,
                            filler_iri,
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
        let unannotated = raw.len() == args.len();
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
                if unannotated {
                    if let Some(Node::List("DataProperty", inner)) = args.first() {
                        if let Some(p) =
                            inner.first().and_then(Node::as_atom).and_then(|t| names.full(t))
                        {
                            let end = axiom_end(text, start)?;
                            remove_edits.push(RemoveEdit { start, end, prop: p });
                        }
                    }
                }
                continue;
            }
            "DataPropertyRange" if unannotated && args.len() == 2 => {
                if let (Some(p), Some(r_tok)) = (name(0), args[1].as_atom()) {
                    if let Some(r_iri) = names.full(r_tok) {
                        let dt = named_dt_concept(&r_iri);
                        if exact_named_range_size(&r_iri).is_some()
                            && super::datatypes::bridge_tbox_atomic_name(&dt)
                        {
                            let end = axiom_end(text, start)?;
                            killed_tokens.insert(r_tok);
                            ranges.entry(p.clone()).or_default().push(r_iri);
                            used_props.insert(p.clone());
                            remove_edits.push(RemoveEdit { start, end, prop: p });
                            continue;
                        }
                    }
                }
            }
            "DataPropertyDomain" if unannotated && args.len() == 2 => {
                if let Some(p) = name(0) {
                    let c_start = node_start(args[1]);
                    let end = axiom_end(text, start)?;
                    if c_start > start && c_start < end {
                        let mut walker = CardWalk {
                            text,
                            base,
                            names: &names,
                            killed_tokens: &mut killed_tokens,
                            used_props: &mut used_props,
                            restr_edits: &mut restr_edits,
                        };
                        if !walker.visit(args[1]) {
                            return None;
                        }
                        used_props.insert(p.clone());
                        domain_edits.push(DomainEdit { start, c_start, prop: p });
                        continue;
                    }
                }
            }
            "DataPropertyAssertion" if unannotated => {
                if let (Some(p), Some(ind_tok)) = (name(0), args.get(1).and_then(|n| n.as_atom())) {
                    if let Some((canon_lit, used)) =
                        super::parse::glue_literal_resolved(&args, 2, &names.prefixes)
                    {
                        if args.len() == 2 + used {
                            let end = axiom_end(text, start)?;
                            killed_tokens.insert(ind_tok);
                            for arg in &args[2..] {
                                collect_atom_tokens(arg, &mut killed_tokens);
                            }
                            assertions.entry(p.clone()).or_default().push(AssertionRec {
                                start,
                                end,
                                ind_tok,
                                canon_lit,
                            });
                            used_props.insert(p);
                            continue;
                        }
                    }
                }
            }
            _ => {}
        }
        let mut walker = CardWalk {
            text,
            base,
            names: &names,
            killed_tokens: &mut killed_tokens,
            used_props: &mut used_props,
            restr_edits: &mut restr_edits,
        };
        if !walker.visit(&node) {
            return None;
        }
    };

    if restr_edits.is_empty() {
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

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum FillerRel {
        FullRange,
        Disjoint,
        StrictSub,
    }

    struct PropPlan {
        strict_sub: bool,
        has_any_cls: String,
        ge_cls: BTreeMap<u64, String>,
        splits: Vec<u64>,
        restr_rels: Vec<(usize, FillerRel)>,
        assertion_in_a: Vec<bool>,
    }

    let mut restr_by_prop: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    for (idx, edit) in restr_edits.iter().enumerate() {
        restr_by_prop.entry(edit.prop.clone()).or_default().push(idx);
    }

    let ns = super::fresh_iri::fresh_namespace(text, ISOLATED_CARD_NAMESPACE_STEM, "#");
    let mut plans: BTreeMap<String, PropPlan> = BTreeMap::new();
    let mut fresh_iris: BTreeSet<String> = BTreeSet::new();
    let mut decl_lines: Vec<String> = Vec::new();
    let mut sub_lines: Vec<String> = Vec::new();

    for prop in &used_props {
        if killed.contains(prop) {
            continue;
        }
        let Some(r_indices) = restr_by_prop.get(prop) else {
            continue;
        };

        // Determine unique tightest global range R (default rdfs:Literal).
        let r_iri = if let Some(prop_ranges) = ranges.get(prop) {
            let mut tightest: Option<&String> = None;
            for cand in prop_ranges {
                let cand_dt = named_dt_concept(cand);
                let subsumes_all = prop_ranges.iter().all(|other| {
                    cand == other
                        || super::datatypes::bridge_exact_atomic_subsumed(
                            &cand_dt,
                            &named_dt_concept(other),
                        ) == Some(true)
                });
                if subsumes_all {
                    tightest = Some(cand);
                    break;
                }
            }
            let Some(r) = tightest else { continue };
            r.clone()
        } else {
            LITERAL.to_string()
        };
        let r_name = named_dt_concept(&r_iri);

        // Classify every restriction filler relative to R.
        let mut strict_sub_iri: Option<String> = None;
        let mut restr_rels: Vec<(usize, FillerRel)> = Vec::with_capacity(r_indices.len());
        let mut has_trigger = false;
        let mut ok = true;
        for &idx in r_indices {
            let edit = &restr_edits[idx];
            let f_name = named_dt_concept(&edit.filler_iri);
            let rel = if edit.filler_iri == r_iri
                || super::datatypes::bridge_exact_atomic_subsumed(&r_name, &f_name) == Some(true)
            {
                FillerRel::FullRange
            } else if super::datatypes::bridge_exact_atomic_disjoint(&f_name, &r_name) == Some(true)
            {
                FillerRel::Disjoint
            } else if super::datatypes::bridge_exact_atomic_subsumed(&f_name, &r_name) == Some(true)
            {
                match &strict_sub_iri {
                    None => strict_sub_iri = Some(edit.filler_iri.clone()),
                    Some(prev) if prev == &edit.filler_iri => {}
                    Some(_) => {
                        ok = false;
                        break;
                    }
                }
                FillerRel::StrictSub
            } else {
                ok = false;
                break;
            };
            if rel == FillerRel::Disjoint
                || matches!(
                    edit.kind,
                    RestrKind::Min(k) | RestrKind::Max(k) | RestrKind::Exact(k) if k >= 2
                )
            {
                has_trigger = true;
            }
            restr_rels.push((idx, rel));
        }
        if !ok || !has_trigger {
            continue;
        }

        let strict_sub = strict_sub_iri.is_some();
        let a_iri = strict_sub_iri.unwrap_or_else(|| r_iri.clone());
        let a_name = named_dt_concept(&a_iri);
        let Some(a_size) = exact_named_range_size(&a_iri) else {
            continue;
        };
        if a_size == 0 {
            continue;
        }

        // Validate bucket compatibility and collect split points on A.
        let mut splits: BTreeSet<u64> = BTreeSet::from([1u64]);
        for &(idx, rel) in &restr_rels {
            let kind = restr_edits[idx].kind;
            match (strict_sub, rel) {
                (_, FillerRel::Disjoint) => {}
                (true, FillerRel::FullRange) => {
                    if matches!(
                        kind,
                        RestrKind::Min(k) if k >= 2
                    ) || matches!(
                        kind,
                        RestrKind::Max(k) | RestrKind::Exact(k) if k >= 1
                    ) {
                        ok = false;
                        break;
                    }
                }
                (true, FillerRel::StrictSub) if matches!(kind, RestrKind::AllValues) => {
                    ok = false;
                    break;
                }
                (true, FillerRel::StrictSub) | (false, FillerRel::FullRange) => match kind {
                    RestrKind::SomeValues | RestrKind::AllValues | RestrKind::Min(0) | RestrKind::Exact(0) => {}
                    RestrKind::Min(k) => {
                        splits.insert(k);
                    }
                    RestrKind::Max(k) => {
                        let Some(kp1) = k.checked_add(1) else {
                            ok = false;
                            break;
                        };
                        splits.insert(kp1);
                    }
                    RestrKind::Exact(k) => {
                        let Some(kp1) = k.checked_add(1) else {
                            ok = false;
                            break;
                        };
                        splits.insert(k);
                        splits.insert(kp1);
                    }
                },
                (false, FillerRel::StrictSub) => unreachable!(),
            }
        }
        if !ok {
            continue;
        }

        let splits_vec: Vec<u64> = splits.into_iter().collect();
        let max_s = *splits_vec.last().unwrap_or(&1);
        if (max_s as u128) > a_size {
            continue;
        }

        // Validate assertions on `prop`.
        let mut in_a_keys: BTreeSet<String> = BTreeSet::new();
        let mut assertion_in_a: Vec<bool> = Vec::new();
        if let Some(a_recs) = assertions.get(prop) {
            for rec in a_recs {
                if super::datatypes::literal_in_range(&rec.canon_lit, &r_name) != Some(true) {
                    ok = false;
                    break;
                }
                let Some(in_a) = super::datatypes::literal_in_range(&rec.canon_lit, &a_name) else {
                    ok = false;
                    break;
                };
                let Some(key) = super::datatypes::literal_identity_key(&rec.canon_lit) else {
                    ok = false;
                    break;
                };
                if in_a {
                    in_a_keys.insert(key);
                }
                assertion_in_a.push(in_a);
            }
        }
        if !ok {
            continue;
        }
        let k_assert = in_a_keys.len() as u64;
        if k_assert >= 2 && splits_vec.len() >= 2 && splits_vec[1] <= k_assert {
            continue;
        }

        let p_idx = plans.len();
        let mut ge_cls: BTreeMap<u64, String> = BTreeMap::new();
        for &s in &splits_vec {
            let iri = format!("{ns}p_{p_idx}_ge_{s}");
            let tok = format!("<{iri}>");
            fresh_iris.insert(iri);
            decl_lines.push(format!("Declaration(Class({tok}))"));
            ge_cls.insert(s, tok);
        }
        for w in splits_vec.windows(2) {
            sub_lines.push(format!("SubClassOf({} {})", ge_cls[&w[1]], ge_cls[&w[0]]));
        }
        let has_any_cls = if strict_sub {
            let iri = format!("{ns}p_{p_idx}_any");
            let tok = format!("<{iri}>");
            fresh_iris.insert(iri);
            decl_lines.push(format!("Declaration(Class({tok}))"));
            sub_lines.push(format!("SubClassOf({} {tok})", ge_cls[&1]));
            tok
        } else {
            ge_cls[&1].clone()
        };

        plans.insert(
            prop.clone(),
            PropPlan {
                strict_sub,
                has_any_cls,
                ge_cls,
                splits: splits_vec,
                restr_rels,
                assertion_in_a,
            },
        );
    }

    if plans.is_empty() {
        return None;
    }

    let mut applied: Vec<(usize, usize, String)> = Vec::new();
    for edit in remove_edits {
        if plans.contains_key(&edit.prop) {
            applied.push((edit.start, edit.end, String::new()));
        }
    }
    for edit in domain_edits {
        if let Some(plan) = plans.get(&edit.prop) {
            applied.push((
                edit.start,
                edit.c_start,
                format!("SubClassOf({} ", plan.has_any_cls),
            ));
        }
    }
    for (prop, plan) in &plans {
        if let Some(a_recs) = assertions.get(prop) {
            for (rec, &in_a) in a_recs.iter().zip(plan.assertion_in_a.iter()) {
                let cls = if in_a {
                    &plan.ge_cls[&1]
                } else {
                    &plan.has_any_cls
                };
                applied.push((
                    rec.start,
                    rec.end,
                    format!("ClassAssertion({cls} {})", rec.ind_tok),
                ));
            }
        }
        for &(idx, rel) in &plan.restr_rels {
            let edit = &restr_edits[idx];
            let replacement = match (plan.strict_sub, rel, edit.kind) {
                (_, FillerRel::Disjoint, RestrKind::SomeValues)
                | (_, FillerRel::Disjoint, RestrKind::Min(1..))
                | (_, FillerRel::Disjoint, RestrKind::Exact(1..)) => format!("<{NOTHING}>"),
                (_, FillerRel::Disjoint, RestrKind::Min(0))
                | (_, FillerRel::Disjoint, RestrKind::Max(_))
                | (_, FillerRel::Disjoint, RestrKind::Exact(0)) => format!("<{THING}>"),
                (_, FillerRel::Disjoint, RestrKind::AllValues) => {
                    format!("ObjectComplementOf({})", plan.has_any_cls)
                }
                (true, FillerRel::FullRange, RestrKind::SomeValues)
                | (true, FillerRel::FullRange, RestrKind::Min(1)) => plan.has_any_cls.clone(),
                (true, FillerRel::FullRange, RestrKind::Min(0))
                | (true, FillerRel::FullRange, RestrKind::AllValues) => format!("<{THING}>"),
                (true, FillerRel::FullRange, RestrKind::Max(0))
                | (true, FillerRel::FullRange, RestrKind::Exact(0)) => {
                    format!("ObjectComplementOf({})", plan.has_any_cls)
                }
                (true, FillerRel::FullRange, _) => unreachable!(),
                (_, _, RestrKind::SomeValues) => plan.ge_cls[&1].clone(),
                (_, _, RestrKind::AllValues) | (_, _, RestrKind::Min(0)) => format!("<{THING}>"),
                (_, _, RestrKind::Min(k)) => plan.ge_cls[&k].clone(),
                (_, _, RestrKind::Max(k)) => {
                    format!("ObjectComplementOf({})", plan.ge_cls[&(k + 1)])
                }
                (_, _, RestrKind::Exact(0)) => {
                    format!("ObjectComplementOf({})", plan.ge_cls[&1])
                }
                (_, _, RestrKind::Exact(k)) => format!(
                    "ObjectIntersectionOf({} ObjectComplementOf({}))",
                    plan.ge_cls[&k],
                    plan.ge_cls[&(k + 1)]
                ),
            };
            applied.push((edit.start, edit.end, replacement));
        }
        let _ = &plan.splits;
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

    let mut out = String::with_capacity(text.len() + decl_lines.len() * 64 + sub_lines.len() * 96);
    let mut copied = 0usize;
    for (start, end, replacement) in &applied {
        out.push_str(&text[copied..*start]);
        out.push_str(replacement);
        copied = *end;
    }
    out.push_str(&text[copied..end_of_ontology]);
    out.push('\n');
    for line in &decl_lines {
        out.push_str(line);
        out.push('\n');
    }
    for line in &sub_lines {
        out.push_str(line);
        out.push('\n');
    }
    out.push_str(&text[end_of_ontology..]);
    if std::env::var_os("KM_TIMING").is_some() {
        eprintln!(
            "KM_TIMING isolated-cardinality data properties: {} property(ies) rewritten to {} threshold class(es) ({} edit(s))",
            plans.len(),
            fresh_iris.len(),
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
            DataPropertyAssertion(:p :c \"7\"^^xsd:integer) DataPropertyAssertion(:p :d \"4.9\"^^xsd:decimal) \
            DataPropertyAssertion(:p :e \"90.0\"^^xsd:float) DataPropertyAssertion(:p :bad \"4.9 \"^^xsd:decimal) \
            DataPropertyAssertion(:p :unk \"v\"^^:customDt) DataPropertyAssertion(:p :lit \"x\"^^rdfs:Literal) \
            DataPropertyDomain(:p :A) SubDataPropertyOf(:p :q) \
            SubClassOf(DataSomeValuesFrom(:q rdfs:Literal) :B) DataPropertyAssertion(:u :a \"u\"^^xsd:anyURI)").unwrap();
        assert!(out.contains("ClassAssertion(DataSomeValuesFrom(:p <http://www.w3.org/2000/01/rdf-schema#Literal>) :a)"), "{out}");
        assert!(out.contains("ClassAssertion(DataSomeValuesFrom(:p <http://www.w3.org/2000/01/rdf-schema#Literal>) :b)"), "{out}");
        assert!(out.contains("ClassAssertion(DataSomeValuesFrom(:p <http://www.w3.org/2000/01/rdf-schema#Literal>) :c)"), "{out}");
        assert!(out.contains("ClassAssertion(DataSomeValuesFrom(:p <http://www.w3.org/2000/01/rdf-schema#Literal>) :d)"), "{out}");
        assert!(out.contains("ClassAssertion(DataSomeValuesFrom(:p <http://www.w3.org/2000/01/rdf-schema#Literal>) :e)"), "{out}");
        assert!(out.contains("ClassAssertion(DataSomeValuesFrom(:u <http://www.w3.org/2000/01/rdf-schema#Literal>) :a)"), "{out}");
        // Ill-typed, unknown-datatype, and rdfs:Literal-typed assertions stay untouched.
        assert!(out.contains("DataPropertyAssertion(:p :bad \"4.9 \"^^xsd:decimal)"), "{out}");
        assert!(out.contains("DataPropertyAssertion(:p :unk \"v\"^^:customDt)"), "{out}");
        assert!(out.contains("DataPropertyAssertion(:p :lit \"x\"^^rdfs:Literal)"), "{out}");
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

    #[test]
    fn encode_vacuous_removes_idle_data_min_cardinality_zero_and_keeps_min_one() {
        let src = "Prefix(:=<urn:t#>) Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>) Ontology(<urn:t> \
            DataPropertyDomain(:p :UndeclaredDom) \
            DataPropertyRange(:p xsd:date) \
            SubClassOf(:UndeclaredLhs DataMinCardinality(0 :p xsd:date)) \
            DataPropertyRange(:q xsd:date) \
            SubClassOf(:B DataMinCardinality(1 :q xsd:date)))";
        let out = encode_vacuous(src).expect("vacuous Min(0) must be removed");
        assert!(!out.contains("DataMinCardinality(0"), "{out}");
        assert!(!out.contains("DataPropertyRange(:p"), "{out}");
        assert!(out.contains("Declaration(Class(:UndeclaredDom))"), "{out}");
        assert!(out.contains("Declaration(Class(:UndeclaredLhs))"), "{out}");
        assert!(out.contains("DataMinCardinality(1 :q xsd:date)"), "{out}");
        assert!(out.contains("DataPropertyRange(:q xsd:date)"), "{out}");
    }
}
