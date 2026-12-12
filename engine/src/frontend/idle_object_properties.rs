//! Exact source rewrite: axioms of unconstrained positive-only object properties.
//!
//! # Proof obligation
//!
//! Any source elimination must preserve:
//! 1. the exact set of named individuals `N_I(O)` (the grounding domain of
//!    DL-safe SWRL rules),
//! 2. the exact set of named classes `N_C(O)` queried by classification,
//! 3. all facts between named individuals on every property outside the
//!    eliminated component `P`, and
//! 4. equisatisfiability — in particular, every inconsistent ontology `O` must
//!    remain inconsistent after rewriting — and the exact class hierarchy,
//!    unsatisfiable class set, and individual class realizations.
//!
//! Suppose a closed component `P` of named object properties (excluding
//! `owl:topObjectProperty` and `owl:bottomObjectProperty`, closed
//! bidirectionally under `SubObjectPropertyOf`, `EquivalentObjectProperties`,
//! and `InverseObjectProperties`, except tautological inclusions into
//! `owl:topObjectProperty`) occurs, outside annotations and declarations, only
//! in monotone positive axioms:
//!
//! * positive `ObjectPropertyAssertion(r a b)` (not `ObjectInverseOf`),
//! * positive top-level `SubClassOf(LHS ObjectHasValue(r a))` (not
//!   `ObjectInverseOf`, and `LHS` is a validated OWL 2 class expression
//!   mentioning no property in `P`),
//! * positive top-level `SubClassOf(LHS ObjectHasSelf(r))` or
//!   `SubClassOf(LHS ObjectHasSelf(ObjectInverseOf(r)))` (`LHS` is a validated
//!   OWL 2 class expression mentioning no property in `P`),
//! * `SubObjectPropertyOf(r s)` (`s` in `P` or `owl:topObjectProperty`),
//! * `EquivalentObjectProperties(r1 ... rk)` (all in `P`),
//! * `InverseObjectProperties(r1 r2)` (both in `P`),
//! * `TransitiveObjectProperty(r)`, `SymmetricObjectProperty(r)`,
//!   `ReflexiveObjectProperty(r)`.
//!
//! Whenever a candidate axiom is removed, we emit `Declaration(NamedIndividual(a))`
//! for every named individual `a` occurring anywhere in that axiom (including
//! inside `ObjectOneOf` and `ObjectHasValue` anywhere in `LHS`, not only in the
//! RHS) and `Declaration(Class(C))` for every non-built-in class name `C`
//! occurring in `LHS` that is not already declared. If an axiom's `LHS` or
//! individual token cannot be completely analyzed (unknown syntax or unresolved
//! IRI), the candidate is rejected and the property component is kept intact.
//!
//! Correctness:
//! * Every model `I` of `O` is a model of `O'` because `O'` deletes axioms and
//!   adds only declarations of entities already present in `O`.
//! * Conversely, any model `I` of `O'` extends to a model `J` of `O` on the
//!   same non-empty domain `Delta^I`, leaving every class, named individual,
//!   anonymous individual assignment, data property, and object property
//!   `q notin P` unchanged, by setting `r^J = Delta^I x Delta^I` for all
//!   `r in P` (and picking any witness `d_0 in Delta^I` for any anonymous
//!   individual that appeared only in removed axioms). Under `r^J = Delta^I x
//!   Delta^I`:
//!   - every removed `ObjectPropertyAssertion(r s t)` holds trivially;
//!   - `(ObjectHasValue(r b))^J = Delta^I` and `(ObjectHasSelf(r))^J = Delta^I`
//!     (likewise for `ObjectInverseOf(r)`), so every removed `SubClassOf(LHS RHS)`
//!     holds tautologically regardless of `LHS`;
//!   - every removed `SubObjectPropertyOf`, `EquivalentObjectProperties`,
//!     `InverseObjectProperties`, `TransitiveObjectProperty`,
//!     `SymmetricObjectProperty`, and `ReflexiveObjectProperty` holds trivially;
//!   - no remaining axiom or `DLSafeRule` mentions any `r in P`, and preserving
//!     declarations keeps `N_I(O') = N_I(O)` and `N_C(O') = N_C(O)` identical,
//!     so every DL-safe rule has the exact same set of groundings and truth
//!     values in `J` as in `I`.
//! * Therefore `O` is consistent iff `O'` is consistent (inconsistent inputs
//!   stay inconsistent), and all class subsumptions, unsatisfiable classes,
//!   individual realizations, and non-`P` facts between named individuals are
//!   identical.
//!
//! `KM_NO_IDLE_OBJECT_PROPERTIES` disables the rewrite. Callers that export
//! concrete models (`KM_EXPORT_MODEL_ACTIVE`) or classify object properties
//! must skip it (property classification injects existential probes that kill
//! every object property automatically).

use std::collections::BTreeMap;

use crate::fxhash::FxHashSet;

use super::closed_enumerations::{atoms, axiom_end};
use super::free_datatypes::Names;
use super::parse::strip_annotations;
use super::sexpr::{Node, Parser};

const TOP: &str = "http://www.w3.org/2002/07/owl#topObjectProperty";
const BOTTOM: &str = "http://www.w3.org/2002/07/owl#bottomObjectProperty";
const THING: &str = "http://www.w3.org/2002/07/owl#Thing";
const NOTHING: &str = "http://www.w3.org/2002/07/owl#Nothing";

fn record_individual_tok(
    tok: &str,
    names: &Names,
    individuals: &mut Vec<(String, String)>,
    killed: Option<&mut FxHashSet<String>>,
) -> bool {
    if tok.starts_with("_:") {
        return true;
    }
    if tok.starts_with('"') {
        return false;
    }
    let Some(iri) = names.full(tok) else {
        return false;
    };
    if let Some(killed) = killed {
        killed.insert(iri.clone());
    }
    if !super::lenient::is_tracked_skolem_anon_iri(&iri) {
        individuals.push((iri, tok.to_string()));
    }
    true
}

fn kill_obj_prop_expr(node: &Node<'_>, names: &Names, killed: &mut FxHashSet<String>) -> bool {
    match node {
        Node::Atom(tok) => {
            let Some(iri) = names.full(tok) else { return false };
            killed.insert(iri);
            true
        }
        Node::List("ObjectInverseOf", inner) if inner.len() == 1 => {
            let Some(tok) = inner[0].as_atom() else { return false };
            let Some(iri) = names.full(tok) else { return false };
            killed.insert(iri);
            true
        }
        _ => false,
    }
}

/// Strictly walk an OWL 2 class expression, recording:
/// * every named individual occurring in `ObjectOneOf` or `ObjectHasValue`,
/// * every non-built-in named class occurring in class position, and
/// * every IRI referenced anywhere inside the expression into `killed` (so any
///   property referenced inside the expression cannot be treated as idle, and
///   punned names are handled conservatively).
///
/// Returns `false` (fail closed) on any unrecognized constructor or unresolved
/// token so callers keep the enclosing axiom intact rather than risking losing
/// a named individual, class, or property reference.
pub(super) fn collect_class_expr_entities(
    node: &Node<'_>,
    names: &Names,
    individuals: &mut Vec<(String, String)>,
    classes: &mut Vec<(String, String)>,
    killed: &mut FxHashSet<String>,
) -> bool {
    match node {
        Node::Atom(tok) => {
            let Some(iri) = names.full(tok) else { return false };
            killed.insert(iri.clone());
            if iri != THING && iri != NOTHING {
                classes.push((iri, (*tok).to_string()));
            }
            true
        }
        Node::List("Annotation", _) => true,
        Node::List(kind, args) => match *kind {
            "ObjectIntersectionOf" | "ObjectUnionOf" => {
                !args.is_empty()
                    && args
                        .iter()
                        .all(|arg| collect_class_expr_entities(arg, names, individuals, classes, killed))
            }
            "ObjectComplementOf" => {
                args.len() == 1
                    && collect_class_expr_entities(&args[0], names, individuals, classes, killed)
            }
            "ObjectOneOf" => !args.is_empty()
                && args.iter().all(|arg| {
                    arg.as_atom().is_some_and(|tok| {
                        !tok.starts_with("_:")
                            && record_individual_tok(tok, names, individuals, Some(&mut *killed))
                    })
                }),
            "ObjectHasValue" if args.len() == 2 => {
                kill_obj_prop_expr(&args[0], names, killed)
                    && args[1].as_atom().is_some_and(|tok| {
                        !tok.starts_with("_:")
                            && record_individual_tok(tok, names, individuals, Some(&mut *killed))
                    })
            }
            "ObjectSomeValuesFrom" | "ObjectAllValuesFrom" if args.len() == 2 => {
                kill_obj_prop_expr(&args[0], names, killed)
                    && collect_class_expr_entities(&args[1], names, individuals, classes, killed)
            }
            "ObjectHasSelf" if args.len() == 1 => kill_obj_prop_expr(&args[0], names, killed),
            "ObjectMinCardinality" | "ObjectMaxCardinality" | "ObjectExactCardinality"
                if args.len() == 2 || args.len() == 3 =>
            {
                args[0].as_atom().is_some()
                    && kill_obj_prop_expr(&args[1], names, killed)
                    && (args.len() == 2
                        || collect_class_expr_entities(
                            &args[2],
                            names,
                            individuals,
                            classes,
                            killed,
                        ))
            }
            "DataSomeValuesFrom"
            | "DataAllValuesFrom"
            | "DataHasValue"
            | "DataMinCardinality"
            | "DataMaxCardinality"
            | "DataExactCardinality" => {
                // OWL 2 data restrictions contain data properties, datatypes,
                // and literals only (never classes or named individuals). Kill
                // all referenced IRIs so no property inside is treated as idle.
                let mut used = Vec::new();
                atoms(node, &mut used);
                killed.extend(used.into_iter().filter_map(|t| names.full(t)));
                true
            }
            _ => false,
        },
    }
}

struct Candidate {
    start: usize,
    end: usize,
    props: Vec<String>,
    individuals: Vec<(String, String)>,
    classes: Vec<(String, String)>,
    /// True for assertions, `ObjectHasValue`, and `ObjectHasSelf` (so we only
    /// rewrite when at least one non-structural axiom is actually removed).
    material: bool,
    /// True for `SubClassOf(LHS ObjectHasValue/ObjectHasSelf)`, whose removal
    /// drops an arbitrary `LHS` class expression that might have referenced
    /// another object or data property.
    class_axiom: bool,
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

/// Remove axioms of unconstrained positive-only object-property components,
/// preserving named-individual and class declarations. Returns `None` when no
/// material axiom (`ObjectPropertyAssertion`, `ObjectHasValue`,
/// `ObjectHasSelf`) can be removed.
pub fn encode(text: &str) -> Option<String> {
    encode_report(text).map(|(out, _)| out)
}

/// [`encode`], also reporting whether any `SubClassOf` axiom was removed (if
/// `false`, only `ObjectPropertyAssertion` and idle-component RBox axioms were
/// removed, so neither `idle_object_properties` nor `existence_only` can fire
/// again on the rewritten output).
pub fn encode_report(text: &str) -> Option<(String, bool)> {
    if std::env::var_os("KM_NO_IDLE_OBJECT_PROPERTIES").is_some()
        || (!text.contains("ObjectPropertyAssertion")
            && !text.contains("ObjectHasValue")
            && !text.contains("ObjectHasSelf"))
    {
        return None;
    }
    let mut parser = Parser::new(text);
    let mut names = Names { prefixes: Vec::new() };
    while parser.peek() == Some("Prefix") {
        let Ok(Node::List(_, args)) = parser.parse() else { return None };
        let parts: Option<Vec<&str>> = args.iter().map(Node::as_atom).collect();
        let declaration = parts?.concat();
        if let Some((prefix, value)) = declaration.split_once(":=") {
            if let Some(iri) = value.strip_prefix('<').and_then(|v| v.strip_suffix('>')) {
                names.prefixes.push((prefix.to_string(), iri.to_string()));
            }
        }
    }
    if parser.next_tok() != Some("Ontology") || parser.next_tok() != Some("(") {
        return None;
    }
    let base = text.as_ptr() as usize;
    let mut killed: FxHashSet<String> = FxHashSet::default();
    killed.insert(TOP.to_string());
    killed.insert(BOTTOM.to_string());
    let mut killed_tokens: FxHashSet<&str> = FxHashSet::default();
    let mut declared_individuals: FxHashSet<String> = FxHashSet::default();
    let mut declared_classes: FxHashSet<String> = FxHashSet::default();
    let mut linked: Vec<Vec<String>> = Vec::new();
    let mut candidates: Vec<Candidate> = Vec::new();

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
        let start = kind.as_ptr() as usize - base;
        match *kind {
            "Import" => return None,
            "AnnotationAssertion"
            | "SubAnnotationPropertyOf"
            | "AnnotationPropertyDomain"
            | "AnnotationPropertyRange"
            | "Annotation" => continue,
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
            "ObjectPropertyAssertion" => {
                if args.len() == 3 {
                    if let (Some(p_tok), Some(s_tok), Some(t_tok)) =
                        (args[0].as_atom(), args[1].as_atom(), args[2].as_atom())
                    {
                        if let Some(prop) = names.full(p_tok) {
                            let end = axiom_end(text, start)?;
                            let mut inds = Vec::new();
                            if record_individual_tok(s_tok, &names, &mut inds, None)
                                && record_individual_tok(t_tok, &names, &mut inds, None)
                            {
                                candidates.push(Candidate {
                                    start,
                                    end,
                                    props: vec![prop],
                                    individuals: inds,
                                    classes: Vec::new(),
                                    material: true,
                                    class_axiom: false,
                                });
                                continue;
                            }
                        }
                    }
                }
            }
            "SubClassOf" => {
                if args.len() == 2 {
                    match args[1] {
                        Node::List("ObjectHasValue", hv_args) if hv_args.len() == 2 => {
                            if let (Some(p_tok), Some(i_tok)) =
                                (hv_args[0].as_atom(), hv_args[1].as_atom())
                            {
                                if let Some(prop) = names.full(p_tok) {
                                    let end = axiom_end(text, start)?;
                                    let mut inds = Vec::new();
                                    let mut classes = Vec::new();
                                    if record_individual_tok(i_tok, &names, &mut inds, None)
                                        && collect_class_expr_entities(
                                            args[0],
                                            &names,
                                            &mut inds,
                                            &mut classes,
                                            &mut killed,
                                        )
                                    {
                                        collect_atom_tokens(args[0], &mut killed_tokens);
                                        candidates.push(Candidate {
                                            start,
                                            end,
                                            props: vec![prop],
                                            individuals: inds,
                                            classes,
                                            material: true,
                                            class_axiom: true,
                                        });
                                        continue;
                                    }
                                }
                            }
                        }
                        Node::List("ObjectHasSelf", self_args) if self_args.len() == 1 => {
                            let prop = match self_args.first() {
                                Some(Node::Atom(tok)) => names.full(tok),
                                Some(Node::List("ObjectInverseOf", inner)) if inner.len() == 1 => {
                                    inner[0].as_atom().and_then(|t| names.full(t))
                                }
                                _ => None,
                            };
                            if let Some(prop) = prop {
                                let end = axiom_end(text, start)?;
                                let mut inds = Vec::new();
                                let mut classes = Vec::new();
                                if collect_class_expr_entities(
                                    args[0],
                                    &names,
                                    &mut inds,
                                    &mut classes,
                                    &mut killed,
                                ) {
                                    collect_atom_tokens(args[0], &mut killed_tokens);
                                    candidates.push(Candidate {
                                        start,
                                        end,
                                        props: vec![prop],
                                        individuals: inds,
                                        classes,
                                        material: true,
                                        class_axiom: true,
                                    });
                                    continue;
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
            "SubObjectPropertyOf" => {
                if args.len() == 2 {
                    if let (Some(sub), Some(sup)) = (
                        args[0].as_atom().and_then(|t| names.full(t)),
                        args[1].as_atom().and_then(|t| names.full(t)),
                    ) {
                        let end = axiom_end(text, start)?;
                        if sup == TOP {
                            candidates.push(Candidate {
                                start,
                                end,
                                props: vec![sub],
                                individuals: Vec::new(),
                                classes: Vec::new(),
                                material: false,
                                class_axiom: false,
                            });
                        } else {
                            linked.push(vec![sub.clone(), sup.clone()]);
                            candidates.push(Candidate {
                                start,
                                end,
                                props: vec![sub, sup],
                                individuals: Vec::new(),
                                classes: Vec::new(),
                                material: false,
                                class_axiom: false,
                            });
                        }
                        continue;
                    }
                }
            }
            "EquivalentObjectProperties" | "InverseObjectProperties" => {
                let members: Option<Vec<String>> = args
                    .iter()
                    .map(|n| n.as_atom().and_then(|t| names.full(t)))
                    .collect();
                if let Some(members) = members {
                    let valid_arity = if *kind == "InverseObjectProperties" {
                        members.len() == 2
                    } else {
                        members.len() >= 2
                    };
                    if valid_arity {
                        let end = axiom_end(text, start)?;
                        linked.push(members.clone());
                        candidates.push(Candidate {
                            start,
                            end,
                            props: members,
                            individuals: Vec::new(),
                            classes: Vec::new(),
                            material: false,
                            class_axiom: false,
                        });
                        continue;
                    }
                }
            }
            "TransitiveObjectProperty"
            | "SymmetricObjectProperty"
            | "ReflexiveObjectProperty" => {
                if args.len() == 1 {
                    if let Some(prop) = args[0].as_atom().and_then(|t| names.full(t)) {
                        let end = axiom_end(text, start)?;
                        candidates.push(Candidate {
                            start,
                            end,
                            props: vec![prop],
                            individuals: Vec::new(),
                            classes: Vec::new(),
                            material: false,
                            class_axiom: false,
                        });
                        continue;
                    }
                }
            }
            _ => {}
        }
        collect_atom_tokens(&node, &mut killed_tokens);
    };

    if !candidates.iter().any(|c| c.material) {
        return None;
    }
    for tok in killed_tokens {
        if let Some(iri) = names.full(tok) {
            killed.insert(iri);
        }
    }

    // Close killed bidirectionally across SubObjectPropertyOf,
    // EquivalentObjectProperties, and InverseObjectProperties so every removed
    // component is self-contained.
    loop {
        let before = killed.len();
        for group in &linked {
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

    let mut spans: BTreeMap<usize, usize> = BTreeMap::new();
    let mut keep_individuals: BTreeMap<String, String> = BTreeMap::new();
    let mut keep_classes: BTreeMap<String, String> = BTreeMap::new();
    let mut any_material = false;
    let mut any_class_axiom = false;
    for cand in candidates {
        if cand.props.iter().any(|p| killed.contains(p)) {
            continue;
        }
        if cand.material {
            any_material = true;
        }
        if cand.class_axiom {
            any_class_axiom = true;
        }
        spans.insert(cand.start, cand.end);
        for (iri, tok) in cand.individuals {
            if !declared_individuals.contains(&iri) {
                keep_individuals.entry(iri).or_insert(tok);
            }
        }
        for (iri, tok) in cand.classes {
            if !declared_classes.contains(&iri) {
                keep_classes.entry(iri).or_insert(tok);
            }
        }
    }
    if !any_material || spans.is_empty() {
        return None;
    }

    let mut out = String::with_capacity(text.len());
    let mut copied = 0usize;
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
        eprintln!(
            "KM_TIMING idle object properties: {} axiom(s) removed",
            spans.len()
        );
    }
    Some((out, any_class_axiom))
}

#[cfg(test)]
mod tests {
    use super::encode;

    fn ontology(body: &str) -> String {
        format!("Prefix(:=<urn:t#>)\nOntology(<urn:t>\n{body}\n)\n")
    }

    #[test]
    fn unconstrained_assertions_has_value_and_has_self_are_removed_keeping_individuals() {
        let out = encode(&ontology(
            "Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:hv)) \
             Declaration(ObjectProperty(:hs)) Declaration(ObjectProperty(:hs_sup)) \
             AnnotationAssertion(:lbl :r \"r\") \
             ObjectPropertyAssertion(:r :a :b) \
             ObjectPropertyAssertion(:r :r :b) \
             ObjectPropertyAssertion(:r _:gen1 :c) \
             SubClassOf(:C ObjectHasValue(:hv :d)) \
             SubObjectPropertyOf(:hs :hs_sup) \
             SubClassOf(:C ObjectHasSelf(:hs)) \
             SubClassOf(:C :D)",
        ))
        .unwrap();
        assert!(!out.contains("ObjectPropertyAssertion"), "{out}");
        assert!(!out.contains("ObjectHasValue"), "{out}");
        assert!(!out.contains("ObjectHasSelf"), "{out}");
        assert!(!out.contains("SubObjectPropertyOf(:hs :hs_sup)"), "{out}");
        assert!(out.contains("SubClassOf(:C :D)"), "{out}");
        for ind in [":a", ":b", ":c", ":d", ":r"] {
            assert!(out.contains(&format!("Declaration(NamedIndividual({ind}))")), "{ind}: {out}");
        }
        assert!(!out.contains("Declaration(NamedIndividual(_:gen1))"), "{out}");
    }

    #[test]
    fn constrained_object_properties_stay() {
        for extra in [
            "ObjectPropertyDomain(:r :A)",
            "ObjectPropertyRange(:r :A)",
            "SubObjectPropertyOf(:r :s)\nObjectPropertyDomain(:s :A)",
            "SubObjectPropertyOf(:s :r)\nObjectPropertyDomain(:s :A)",
            "InverseObjectProperties(:r :s)\nObjectPropertyRange(:s :A)",
            "FunctionalObjectProperty(:r)",
            "IrreflexiveObjectProperty(:r)",
            "DisjointObjectProperties(:r :s)",
            "NegativeObjectPropertyAssertion(:r :x :y)",
            "SubClassOf(ObjectHasValue(:r :a) :D)",
            "SubClassOf(ObjectHasSelf(:r) :D)",
            "EquivalentClasses(:C ObjectHasValue(:r :a))",
            "EquivalentClasses(:C ObjectHasSelf(:r))",
            "HasKey(:C (:r) ())",
            "DLSafeRule(Body(ObjectPropertyAtom(:r Variable(:x) Variable(:y))) Head(ClassAtom(:D Variable(:x))))",
            "SubClassOf(ObjectSomeValuesFrom(:r :A) :D)",
        ] {
            let src = ontology(&format!(
                "ObjectPropertyAssertion(:r :a :b)\nSubClassOf(:C ObjectHasValue(:r :a))\nSubClassOf(:C ObjectHasSelf(:r))\n{extra}"
            ));
            assert!(encode(&src).is_none(), "should not remove :r when {extra} is present");
        }
    }

    #[test]
    fn lhs_named_individuals_and_undeclared_classes_are_preserved() {
        let out = encode(&ontology(
            "Declaration(Class(:A)) Declaration(Class(:B)) Declaration(ObjectProperty(:r)) \
             SubClassOf(ObjectOneOf(:a) ObjectHasSelf(:r)) \
             SubClassOf(ObjectHasValue(:q :b) ObjectHasSelf(ObjectInverseOf(:r))) \
             SubClassOf(ObjectIntersectionOf(:UndeclaredC ObjectOneOf(:c)) ObjectHasValue(:r _:anon)) \
             SubClassOf(owl:Thing :A) SubClassOf(:B owl:Nothing) \
             DLSafeRule(Body(ClassAtom(:A Variable(:x))) Head(ClassAtom(:B Variable(:x))))",
        ))
        .unwrap();
        assert!(!out.contains("ObjectHasSelf"), "{out}");
        assert!(!out.contains("ObjectHasValue(:r"), "{out}");
        for ind in [":a", ":b", ":c"] {
            assert!(
                out.contains(&format!("Declaration(NamedIndividual({ind}))")),
                "{ind} missing from {out}"
            );
        }
        assert!(
            out.contains("Declaration(Class(:UndeclaredC))"),
            ":UndeclaredC missing from {out}"
        );
        assert!(
            !out.contains("Declaration(NamedIndividual(_:anon))"),
            "anonymous individual must not be declared: {out}"
        );
    }
}
