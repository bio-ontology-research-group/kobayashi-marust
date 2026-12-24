//! Exact source rewrite: DL-safe rules that cannot fire.
//!
//! # Proof obligation
//!
//! Let `O` be an ontology, `R` its `DLSafeRule` axioms, and `N_I(O)` the exact
//! set of all named individuals occurring anywhere in `O` (declarations,
//! assertions, `SameIndividual`, `DifferentIndividuals`, `ObjectOneOf`,
//! `ObjectHasValue`, and rule atoms; excluding anonymous `_:...` and lenient
//! Skolem anonymous IRIs). Every rule in `R` must have a body
//! `ObjectPropertyAtom(p s t)` (with `p` not `owl:topObjectProperty`) or
//! `ClassAtom(C t)` (with named `C` other than `owl:Thing`), and no anonymous
//! individual constant in its rule atoms.
//!
//! Construct `O \ R` by removing only `R`, and `S` from `O \ R` by adding
//! (when `N_I(O)` is non-empty) a fresh class `N`, `ClassAssertion(N a)` for
//! every `a in N_I(O)`, and per rule one of
//! `SubClassOf(N ObjectAllValuesFrom(p ObjectComplementOf(N)))` or
//! `SubClassOf(N ObjectComplementOf(C))`.
//!
//! 1. **Unconditional inclusion `Mod(S) <= Mod(O) <= Mod(O \ R)`**:
//!    * `O \ R` is a subset of `O`, so `Mod(O) <= Mod(O \ R)`. In particular, if
//!      `O \ R` is inconsistent, `O` is inconsistent.
//!    * If `N_I(O)` is empty, every accepted rule has a body `ObjectPropertyAtom`
//!      or `ClassAtom` whose individual term(s) must be variables (any named
//!      constant would make `N_I(O)` non-empty, and anonymous constants fail
//!      closed), so no rule has any DL-safe grounding and `Mod(O \ R) = Mod(O)`.
//!    * If `N_I(O)` is non-empty, every model `I` of `S` puts every `a^I`
//!      (`a in N_I(O)`) into `N^I`, falsifying the chosen body atom for every
//!      DL-safe grounding (whether variable or constant), while still permitting
//!      anonymous `p`-successors outside `N^I`. Thus `I |= R`, so `Mod(S) <= Mod(O)`.
//!    * Consequently, if `O` is inconsistent then `S` is ALWAYS inconsistent
//!      (an inconsistent ontology can never become consistent in `S`!).
//! 2. **Single-run exactness (`encode_with`, no nominals/keys/`SameIndividual`/
//!    `owl:topObjectProperty`)**: when `S` is consistent, `O` is consistent, and
//!    `O \ R`'s non-ABox axioms are closed under disjoint unions: placing any
//!    model of `O` witnessing `d in C \ D` beside a model of `S` (with `N`
//!    empty on the added copy and all individuals interpreted in the `S` copy)
//!    yields a model of `S` witnessing `d in C \ D`. Hence a consistent exact
//!    `S` gives the exact class hierarchy and unsatisfiable classes of `O` once
//!    `N` is removed. If `S` is inconsistent, the rewrite fails closed (never
//!    publishes).
//! 3. **Sandwich exactness (`encode_sandwich`, with nominals / `SameIndividual` /
//!    `owl:topObjectProperty`)**: `Mod(S) <= Mod(O) <= Mod(O \ R)` holds
//!    unconditionally. If `O \ R` is inconsistent, `O` is inconsistent. If both
//!    `O \ R` and `S` are consistent and exact and agree on every unsatisfiable
//!    class and subsumption closure (after dropping `N`), then every class
//!    entailment of `O` is sandwiched between identical bounds and `O \ R`'s
//!    taxonomy is exact. Otherwise the rewrite fails closed.
//!
//! `KM_NO_IDLE_RULES` disables both rewrites.

use std::collections::{BTreeMap, BTreeSet};

use super::closed_enumerations::{atoms, axiom_end};
use super::free_datatypes::Names;
use super::parse::strip_annotations;
use super::sexpr::{Node, Parser};

/// Base stem of the fresh class. On collision with the source,
/// `fresh_iri::fresh_namespace` selects a non-colliding sibling namespace.
const NAMESPACE_STEM: &str = "urn:km:internal:idle-rules";

/// Default namespace of the fresh class. Live runs track the exact generated
/// class IRI via [`encode_with_tracked`] / [`encode_sandwich_tracked`].
pub const NAMESPACE: &str = "urn:km:internal:idle-rules#";

const TOP: &str = "http://www.w3.org/2002/07/owl#topObjectProperty";
const BOTTOM_OBJ: &str = "http://www.w3.org/2002/07/owl#bottomObjectProperty";
const THING: &str = "http://www.w3.org/2002/07/owl#Thing";

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
enum RuleIndTerm {
    Var(String),
    Ind(String),
}

fn parse_rule_ind_term(
    node: &Node<'_>,
    key: &impl Fn(&str) -> String,
    individuals: &mut BTreeMap<String, String>,
) -> Option<RuleIndTerm> {
    match node {
        Node::List("Variable", inner) if inner.len() == 1 => {
            inner[0].as_atom().map(|tok| RuleIndTerm::Var(key(tok)))
        }
        Node::Atom(tok) => {
            if tok.starts_with("_:")
                || tok.starts_with('"')
                || super::lenient::is_tracked_skolem_anon_iri(&key(tok))
            {
                return None;
            }
            record_named_individual(tok, key, individuals);
            Some(RuleIndTerm::Ind(key(tok)))
        }
        _ => None,
    }
}

fn ope_key(node: &Node<'_>, key: &impl Fn(&str) -> String) -> Option<String> {
    match node {
        Node::Atom(tok) => Some(key(tok)),
        Node::List("ObjectInverseOf", inner) if inner.len() == 1 => {
            inner[0].as_atom().map(key)
        }
        _ => None,
    }
}

/// A body atom that S can make false for every named individual.
struct Candidate {
    property: bool,
    /// The property expression or class name as written.
    text: String,
    /// The full name of the property (of its inverse) or of the class.
    key: String,
}

fn written(node: &Node<'_>) -> String {
    match node {
        Node::Atom(token) => token.to_string(),
        Node::List(head, args) => format!("{head}({})", args.iter().map(written).collect::<Vec<_>>().join(" ")),
    }
}

fn record_named_individual(
    token: &str,
    key: &impl Fn(&str) -> String,
    individuals: &mut BTreeMap<String, String>,
) {
    if token.starts_with("_:") || token.starts_with('"') {
        return;
    }
    let full = key(token);
    if super::lenient::is_tracked_skolem_anon_iri(&full) {
        return;
    }
    individuals.entry(full).or_insert_with(|| token.to_string());
}

fn is_valid_rule_ind_term(
    node: &Node<'_>,
    key: &impl Fn(&str) -> String,
    individuals: &mut BTreeMap<String, String>,
) -> bool {
    match node {
        Node::List("Variable", inner) => inner.len() == 1 && inner[0].as_atom().is_some(),
        Node::Atom(tok) => {
            if tok.starts_with("_:")
                || tok.starts_with('"')
                || super::lenient::is_tracked_skolem_anon_iri(&key(tok))
            {
                return false;
            }
            record_named_individual(tok, key, individuals);
            true
        }
        _ => false,
    }
}

fn check_obj_prop_expr(node: &Node<'_>, allow_top: bool, names: &Names) -> bool {
    match node {
        Node::Atom(tok) => allow_top || names.full(tok).as_deref() != Some(TOP),
        Node::List("ObjectInverseOf", inner) => {
            inner.len() == 1
                && inner[0]
                    .as_atom()
                    .is_some_and(|tok| allow_top || names.full(tok).as_deref() != Some(TOP))
        }
        _ => false,
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum NominalMode {
    /// Reject `ObjectOneOf`, `ObjectHasValue`, `SameIndividual`, and `owl:topObjectProperty`.
    None,
    /// Allow `ObjectOneOf` and `ObjectHasValue` (collecting every named
    /// individual + closed-enum `SubClassOf(X N)` hints for `strong`) for
    /// caller-verified single-run `closed_enumerations` / `leaf_nominal_subclasses`
    /// exactness, while still rejecting `SameIndividual` and `owl:topObjectProperty`.
    ClosedEnumsOnly,
    /// Allow all nominal / universal-role constructs for the two-run sandwich.
    All,
}

/// Strict allow-list walker over OWL 2 class expressions:
/// * rejects any unrecognized constructor or malformed arity (fail closed),
/// * rejects `owl:topObjectProperty` unless `mode == NominalMode::All`,
/// * rejects `ObjectOneOf` and `ObjectHasValue` when `mode == NominalMode::None`,
///   and otherwise collects every named individual from them, and
/// * always records `ObjectHasSelf` properties in `self_loop_properties`.
fn walk_class_expr(
    node: &Node<'_>,
    mode: NominalMode,
    names: &Names,
    key: &impl Fn(&str) -> String,
    individuals: &mut BTreeMap<String, String>,
    self_loop_properties: &mut BTreeSet<String>,
    mentioned_roles: &mut BTreeSet<String>,
) -> bool {
    let allow_top = mode == NominalMode::All;
    match node {
        Node::Atom(_) => true,
        Node::List("Annotation", _) => true,
        Node::List(kind, raw) => {
            let args = strip_annotations(raw);
            match *kind {
                "ObjectIntersectionOf" | "ObjectUnionOf" => {
                    !args.is_empty()
                        && args.iter().all(|a| {
                            walk_class_expr(
                                a,
                                mode,
                                names,
                                key,
                                individuals,
                                self_loop_properties,
                                mentioned_roles,
                            )
                        })
                }
                "ObjectComplementOf" => {
                    args.len() == 1
                        && walk_class_expr(
                            args[0],
                            mode,
                            names,
                            key,
                            individuals,
                            self_loop_properties,
                            mentioned_roles,
                        )
                }
                "ObjectSomeValuesFrom" | "ObjectAllValuesFrom" => {
                    if args.len() != 2 || !check_obj_prop_expr(args[0], allow_top, names) {
                        return false;
                    }
                    if let Some(prop) = ope_key(args[0], key) {
                        mentioned_roles.insert(prop);
                    }
                    walk_class_expr(
                        args[1],
                        mode,
                        names,
                        key,
                        individuals,
                        self_loop_properties,
                        mentioned_roles,
                    )
                }
                "ObjectHasSelf" => {
                    if args.len() != 1 || !check_obj_prop_expr(args[0], allow_top, names) {
                        return false;
                    }
                    let prop = match args[0] {
                        Node::Atom(tok) => key(tok),
                        Node::List("ObjectInverseOf", inner) => key(inner[0].as_atom().unwrap()),
                        _ => unreachable!(),
                    };
                    mentioned_roles.insert(prop.clone());
                    self_loop_properties.insert(prop);
                    true
                }
                "ObjectMinCardinality" | "ObjectMaxCardinality" | "ObjectExactCardinality" => {
                    if (args.len() != 2 && args.len() != 3)
                        || args[0].as_atom().is_none()
                        || !check_obj_prop_expr(args[1], allow_top, names)
                    {
                        return false;
                    }
                    if let Some(prop) = ope_key(args[1], key) {
                        mentioned_roles.insert(prop);
                    }
                    args.len() == 2
                        || walk_class_expr(
                            args[2],
                            mode,
                            names,
                            key,
                            individuals,
                            self_loop_properties,
                            mentioned_roles,
                        )
                }
                "ObjectOneOf" => {
                    if mode == NominalMode::None || args.is_empty() {
                        return false;
                    }
                    for arg in args {
                        let Some(tok) = arg.as_atom() else { return false };
                        if tok.starts_with("_:") || tok.starts_with('"') {
                            return false;
                        }
                        record_named_individual(tok, key, individuals);
                    }
                    true
                }
                "ObjectHasValue" => {
                    if mode == NominalMode::None
                        || args.len() != 2
                        || !check_obj_prop_expr(args[0], allow_top, names)
                    {
                        return false;
                    }
                    if let Some(prop) = ope_key(args[0], key) {
                        mentioned_roles.insert(prop);
                    }
                    let Some(tok) = args[1].as_atom() else { return false };
                    if tok.starts_with("_:") || tok.starts_with('"') {
                        return false;
                    }
                    record_named_individual(tok, key, individuals);
                    true
                }
                "DataSomeValuesFrom" | "DataAllValuesFrom" => {
                    args.len() == 2 && args[0].as_atom().is_some()
                }
                "DataHasValue" => args.len() >= 2 && args[0].as_atom().is_some(),
                "DataMinCardinality" | "DataMaxCardinality" | "DataExactCardinality" => {
                    (args.len() == 2 || args.len() == 3)
                        && args[0].as_atom().is_some()
                        && args[1].as_atom().is_some()
                }
                _ => false,
            }
        }
    }
}

/// The source without its rules and with every named individual in the fresh
/// class, or `None`.
pub fn encode(text: &str) -> Option<String> {
    encode_with(text, false)
}

/// [`encode`], taking per rule a class atom before a property atom when
/// `prefer_classes` is set.
pub fn encode_with(text: &str, prefer_classes: bool) -> Option<String> {
    encode_with_tracked(text, prefer_classes).map(|(strong, _)| strong)
}

/// [`encode_with`], also returning the exact fresh class full IRI (without
/// `<...>`) introduced in this run when `N_I(O)` is non-empty.
pub fn encode_with_tracked(text: &str, prefer_classes: bool) -> Option<(String, Option<String>)> {
    encode_impl(text, prefer_classes, NominalMode::None).map(|(_, strong, fresh)| (strong, fresh))
}

/// [`encode_with_tracked`] allowing `ObjectOneOf` and `ObjectHasValue` axioms
/// (for caller-verified single-run `closed_enumerations` / `leaf_nominal_subclasses`
/// elimination) while still forbidding `SameIndividual` and `owl:topObjectProperty`.
pub fn encode_with_closed_enums_tracked(
    text: &str,
    prefer_classes: bool,
) -> Option<(String, Option<String>)> {
    encode_impl(text, prefer_classes, NominalMode::ClosedEnumsOnly)
        .map(|(_, strong, fresh)| (strong, fresh))
}

/// Exactness check for residual nominals in a rule-free ontology `text`:
/// returns `Some(told_supers)` iff:
/// - `text` contains no `Import`, `DLSafeRule`, `HasKey`, `SameIndividual`,
///   `owl:topObjectProperty`, or unrecognized axiom kind;
/// - every `ObjectOneOf` and `ObjectHasValue` in `text` occurs exclusively on
///   the right-hand side `E` of `SubClassOf(Y, E)` where `Y` is a non-builtin
///   named class; and
/// - every such class `Y` is a pure leaf class: outside declarations, `Y`
///   occurs nowhere in `text` except as the whole subclass of `SubClassOf(Y, _)`
///   and as the whole class atom of `ClassAssertion(Y, ind)` (never on any RHS,
///   never in `EquivalentClasses`/`DisjointClasses`/`DisjointUnion`/domain/range,
///   and never punned with an individual or property).
///
/// The returned map associates each such leaf nominal class full IRI `Y` with
/// its direct told named superclass full IRIs `P` (`SubClassOf(Y, P)`,
/// excluding `owl:Thing` and `owl:Nothing`).
///
/// Combined with `closed_enumerations_exact_in_strong`, any model `I |= O`
/// witnessing `d in C^I \ D^I` for `C` outside the guarded classes merges with
/// any model `J |= S` into the disjoint union `U = J uplus I'` (setting every
/// guarded class and `N` to empty on `Delta^I` and interpreting all individuals
/// in `J`), which satisfies every axiom of `S` and witnesses `d in C^U \ D^U`.
pub fn leaf_nominal_subclasses(text: &str) -> Option<BTreeMap<String, Vec<String>>> {
    const BUILTIN: &str = "http://www.w3.org/2002/07/owl#";
    const NOTHING: &str = "http://www.w3.org/2002/07/owl#Nothing";

    fn has_nominal(node: &Node<'_>) -> bool {
        match node {
            Node::Atom(_) | Node::List("Annotation", _) => false,
            Node::List("ObjectOneOf" | "ObjectHasValue", _) => true,
            Node::List(_, args) => args.iter().any(has_nominal),
        }
    }

    let mut parser = Parser::new(text);
    let names = Names::parse(&mut parser)?;
    if parser.next_tok() != Some("Ontology") || parser.next_tok() != Some("(") {
        return None;
    }
    let mut nominal_leaves: BTreeSet<String> = BTreeSet::new();
    let mut told_pairs: Vec<(String, String)> = Vec::new();
    let mut read: Vec<&str> = Vec::new();
    loop {
        let token = parser.peek()?;
        if token == ")" {
            break;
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
        match *kind {
            "AnnotationAssertion"
            | "SubAnnotationPropertyOf"
            | "AnnotationPropertyDomain"
            | "AnnotationPropertyRange"
            | "Annotation" => continue,
            "Declaration" => match args.first() {
                Some(Node::List(
                    "Class"
                    | "ObjectProperty"
                    | "DataProperty"
                    | "Datatype"
                    | "AnnotationProperty"
                    | "NamedIndividual",
                    inner,
                )) if inner.len() == 1 && inner[0].as_atom().is_some() => continue,
                _ => return None,
            },
            "Import" | "DLSafeRule" | "HasKey" | "SameIndividual" => return None,
            "SubClassOf" if args.len() == 2 => {
                if let Some(lhs_tok) = args[0].as_atom() {
                    if !lhs_tok.starts_with("_:") {
                        let Some(lhs_full) = names.full(lhs_tok) else { return None };
                        if !lhs_full.starts_with(BUILTIN) {
                            atoms(args[1], &mut read);
                            if has_nominal(args[1]) {
                                nominal_leaves.insert(lhs_full);
                            } else if let Some(sup_tok) = args[1].as_atom() {
                                if !sup_tok.starts_with("_:") {
                                    if let Some(sup_full) = names.full(sup_tok) {
                                        if sup_full != THING && sup_full != NOTHING {
                                            told_pairs.push((lhs_full, sup_full));
                                        }
                                    }
                                }
                            }
                            continue;
                        }
                    }
                }
                if has_nominal(&node) {
                    return None;
                }
                atoms(&node, &mut read);
            }
            "ClassAssertion" if args.len() == 2 => {
                if args[0].as_atom().is_some() {
                    atoms(args[1], &mut read);
                    continue;
                }
                if has_nominal(&node) {
                    return None;
                }
                atoms(&node, &mut read);
            }
            "EquivalentClasses"
            | "DisjointClasses"
            | "DisjointUnion"
            | "SubObjectPropertyOf"
            | "EquivalentObjectProperties"
            | "InverseObjectProperties"
            | "DisjointObjectProperties"
            | "FunctionalObjectProperty"
            | "InverseFunctionalObjectProperty"
            | "ReflexiveObjectProperty"
            | "IrreflexiveObjectProperty"
            | "SymmetricObjectProperty"
            | "AsymmetricObjectProperty"
            | "TransitiveObjectProperty"
            | "ObjectPropertyDomain"
            | "ObjectPropertyRange"
            | "SubDataPropertyOf"
            | "EquivalentDataProperties"
            | "DisjointDataProperties"
            | "DataPropertyDomain"
            | "DataPropertyRange"
            | "FunctionalDataProperty"
            | "DatatypeDefinition"
            | "ObjectPropertyAssertion"
            | "NegativeObjectPropertyAssertion"
            | "DataPropertyAssertion"
            | "NegativeDataPropertyAssertion"
            | "DifferentIndividuals" => {
                if has_nominal(&node) {
                    return None;
                }
                atoms(&node, &mut read);
            }
            _ => return None,
        }
    }
    read.sort_unstable();
    read.dedup();
    let mut used: BTreeSet<String> = BTreeSet::new();
    for tok in read {
        if let Some(full) = names.full(tok) {
            used.insert(full);
        }
    }
    if used.contains(TOP) {
        return None;
    }
    if nominal_leaves.iter().any(|leaf| used.contains(leaf)) {
        return None;
    }
    let mut out: BTreeMap<String, Vec<String>> = nominal_leaves
        .into_iter()
        .map(|leaf| (leaf, Vec::new()))
        .collect();
    for (sub, sup) in told_pairs {
        if let Some(supers) = out.get_mut(&sub) {
            if !supers.contains(&sup) {
                supers.push(sup);
            }
        }
    }
    Some(out)
}

/// Sandwich pair `(O \ R, S)` for sources with nominals, `SameIndividual`, or
/// `owl:topObjectProperty` where single-run [`encode_with`] declines.
/// Every model of `S` is a model of `O`, and every model of `O` is a model of
/// `O \ R`; the caller must verify exact taxonomy equivalence between both
/// sides before publishing.
pub fn encode_sandwich(text: &str, prefer_classes: bool) -> Option<(String, String)> {
    encode_sandwich_tracked(text, prefer_classes).map(|(weak, strong, _)| (weak, strong))
}

/// [`encode_sandwich`], also returning the exact fresh class full IRI (without
/// `<...>`) introduced into `S` when `N_I(O)` is non-empty.
pub fn encode_sandwich_tracked(
    text: &str,
    prefer_classes: bool,
) -> Option<(String, String, Option<String>)> {
    encode_impl(text, prefer_classes, NominalMode::All)
}

fn encode_impl(
    text: &str,
    prefer_classes: bool,
    mode: NominalMode,
) -> Option<(String, String, Option<String>)> {
    if std::env::var_os("KM_NO_IDLE_RULES").is_some() || !text.contains("DLSafeRule") {
        return None;
    }
    if text.contains("HasKey") {
        return None;
    }
    let allow_general_nominals = mode == NominalMode::All;
    let allow_one_of = mode != NominalMode::None;
    if !allow_one_of && (text.contains("ObjectHasValue") || text.contains("ObjectOneOf")) {
        return None;
    }
    let mut parser = Parser::new(text);
    let names = Names::parse(&mut parser)?;
    if parser.next_tok() != Some("Ontology") || parser.next_tok() != Some("(") {
        return None;
    }
    let base = text.as_ptr() as usize;
    let top = |node: &Node<'_>| {
        let mut read = Vec::new();
        atoms(node, &mut read);
        read.into_iter().any(|t| names.full(t).as_deref() == Some(TOP))
    };
    let key = |token: &str| names.full(token).unwrap_or_else(|| token.to_string());
    let property_key = |node: &Node<'_>| match node {
        Node::Atom(token) => Some(key(token)),
        Node::List("ObjectInverseOf", inner) if inner.len() == 1 => {
            inner.first().and_then(Node::as_atom).map(key)
        }
        Node::List(..) => None,
    };
    let oriented_property = |node: &Node<'_>| match node {
        Node::Atom(token) => Some((key(token), false)),
        Node::List("ObjectInverseOf", inner) if inner.len() == 1 => {
            inner.first().and_then(Node::as_atom).map(|t| (key(t), true))
        }
        Node::List(..) => None,
    };
    struct RuleInfo {
        candidates: Vec<Candidate>,
        body_mentioned_roles: BTreeSet<String>,
        body_obj_atoms: Vec<((String, bool), RuleIndTerm, RuleIndTerm)>,
        body_class_atoms: Vec<(String, RuleIndTerm)>,
        head_obj_atoms: Option<Vec<((String, bool), RuleIndTerm, RuleIndTerm)>>,
        head_mentioned_roles: BTreeSet<String>,
    }
    let mut rules: Vec<(usize, usize)> = Vec::new();
    let mut rule_infos: Vec<RuleInfo> = Vec::new();
    let mut asserted_properties: BTreeSet<String> = BTreeSet::new();
    let mut inclusions: Vec<(Vec<String>, String)> = Vec::new();
    let mut self_loop_properties: BTreeSet<String> = BTreeSet::new();
    let mut symmetric_properties: BTreeSet<String> = BTreeSet::new();
    let mut transitive_properties: BTreeSet<String> = BTreeSet::new();
    let mut inverse_pairs: BTreeSet<(String, String)> = BTreeSet::new();
    let mut unary_inclusions: Vec<(String, String)> = Vec::new();
    let mut oriented_chains: Vec<(Vec<(String, bool)>, String)> = Vec::new();
    let mut asserted_classes: BTreeSet<String> = BTreeSet::new();
    let mut individuals: BTreeMap<String, String> = BTreeMap::new();
    let mut enumerated_classes: Vec<(String, Vec<String>)> = Vec::new();
    // Tracking for exact conservative head-role rule elimination.
    let mut tainted_roles: BTreeSet<String> = BTreeSet::new();
    let mut named_inverse_edges: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut oriented_sub_axioms: Vec<((String, bool), (String, bool))> = Vec::new();
    let mut rbox_oriented_edges: Vec<((String, bool), (String, bool))> = Vec::new();
    let mut prop_domains: Vec<((String, bool), String)> = Vec::new();
    let mut prop_ranges: Vec<((String, bool), String)> = Vec::new();
    let mut singleton_nominal_classes: BTreeSet<String> = BTreeSet::new();
    let mut class_existential_edges: Vec<(String, String, String)> = Vec::new();
    fn record_existentials<'src, K, P>(
        lhs: &str,
        node: &Node<'src>,
        key: &K,
        property_key: &P,
        out: &mut Vec<(String, String, String)>,
    ) where
        K: Fn(&str) -> String,
        P: Fn(&Node<'src>) -> Option<String>,
    {
        match node {
            Node::List("ObjectIntersectionOf", items) => {
                for item in items {
                    record_existentials(lhs, item, key, property_key, out);
                }
            }
            Node::List("ObjectSomeValuesFrom", items) if items.len() == 2 => {
                if let (Some(p), Some(target)) =
                    (property_key(&items[0]), items[1].as_atom().map(key))
                {
                    out.push((lhs.to_string(), p, target));
                }
            }
            Node::List("ObjectMinCardinality" | "ObjectExactCardinality", items)
                if items.len() == 3 =>
            {
                let n = items[0]
                    .as_atom()
                    .and_then(|s| s.parse::<u64>().ok())
                    .unwrap_or(0);
                if n >= 1 {
                    if let (Some(p), Some(target)) =
                        (property_key(&items[1]), items[2].as_atom().map(key))
                    {
                        out.push((lhs.to_string(), p, target));
                    }
                }
            }
            _ => {}
        }
    }
    let end = loop {
        let token = parser.peek()?;
        if token == ")" { break token.as_ptr() as usize - base; }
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
        match *kind {
            "Import" => return None,
            "AnnotationAssertion"
            | "SubAnnotationPropertyOf"
            | "AnnotationPropertyDomain"
            | "AnnotationPropertyRange"
            | "Annotation" => continue,
            "Declaration" => {
                match args.first() {
                    Some(Node::List("NamedIndividual", name)) if name.len() == 1 => {
                        let tok = name[0].as_atom()?;
                        record_named_individual(tok, &key, &mut individuals);
                    }
                    Some(Node::List(
                        "Class"
                        | "ObjectProperty"
                        | "DataProperty"
                        | "Datatype"
                        | "AnnotationProperty",
                        inner,
                    )) if inner.len() == 1 && inner[0].as_atom().is_some() => {}
                    _ => return None,
                }
            }
            "DLSafeRule" => {
                let start = kind.as_ptr() as usize - base;
                rules.push((start, axiom_end(text, start)?));
                let mut of_rule = Vec::new();
                let mut body_mentioned_roles: BTreeSet<String> = BTreeSet::new();
                let mut body_obj_atoms: Vec<((String, bool), RuleIndTerm, RuleIndTerm)> = Vec::new();
                let mut body_class_atoms: Vec<(String, RuleIndTerm)> = Vec::new();
                let mut head_obj_atoms_vec: Vec<((String, bool), RuleIndTerm, RuleIndTerm)> = Vec::new();
                let mut head_only_obj = true;
                let mut head_mentioned_roles: BTreeSet<String> = BTreeSet::new();
                let mut has_body = false;
                let mut has_head = false;
                for part in &args {
                    let Node::List(side, rule_atoms) = part else { return None };
                    match *side {
                        "Body" => has_body = true,
                        "Head" => has_head = true,
                        _ => return None,
                    }
                    for atom in rule_atoms {
                        let Node::List(atom_kind, terms) = atom else { return None };
                        let terms = strip_annotations(terms);
                        match *atom_kind {
                            "ClassAtom" => {
                                if terms.len() != 2 { return None; }
                                let role_sink = if *side == "Body" {
                                    &mut body_mentioned_roles
                                } else {
                                    head_only_obj = false;
                                    &mut head_mentioned_roles
                                };
                                if !walk_class_expr(
                                    terms[0],
                                    mode,
                                    &names,
                                    &key,
                                    &mut individuals,
                                    &mut self_loop_properties,
                                    role_sink,
                                ) {
                                    return None;
                                }
                                let Some(term) = parse_rule_ind_term(terms[1], &key, &mut individuals) else {
                                    return None;
                                };
                                if *side == "Body" {
                                    if let Some(token) = terms[0].as_atom() {
                                        let cls_key = key(token);
                                        if cls_key != THING {
                                            body_class_atoms.push((cls_key.clone(), term));
                                            of_rule.push(Candidate {
                                                property: false,
                                                text: token.to_string(),
                                                key: cls_key,
                                            });
                                        }
                                    }
                                }
                            }
                            "ObjectPropertyAtom" => {
                                if terms.len() != 3 { return None; }
                                if !check_obj_prop_expr(terms[0], true, &names) {
                                    return None;
                                }
                                let Some(t1) = parse_rule_ind_term(terms[1], &key, &mut individuals) else {
                                    return None;
                                };
                                let Some(t2) = parse_rule_ind_term(terms[2], &key, &mut individuals) else {
                                    return None;
                                };
                                let oriented = oriented_property(terms[0])?;
                                if *side == "Body" {
                                    body_mentioned_roles.insert(oriented.0.clone());
                                    body_obj_atoms.push((oriented, t1, t2));
                                    if let Some(pk) = property_key(terms[0]).filter(|_| !top(terms[0])) {
                                        of_rule.push(Candidate {
                                            property: true,
                                            text: written(terms[0]),
                                            key: pk,
                                        });
                                    }
                                } else {
                                    head_mentioned_roles.insert(oriented.0.clone());
                                    head_obj_atoms_vec.push((oriented, t1, t2));
                                }
                            }
                            "DataPropertyAtom" => {
                                if terms.len() < 3 || terms[0].as_atom().is_none() {
                                    return None;
                                }
                                if !is_valid_rule_ind_term(terms[1], &key, &mut individuals) {
                                    return None;
                                }
                                if *side == "Head" {
                                    head_only_obj = false;
                                }
                            }
                            "SameIndividualAtom" | "DifferentIndividualsAtom" => {
                                if terms.len() != 2 { return None; }
                                if !is_valid_rule_ind_term(terms[0], &key, &mut individuals)
                                    || !is_valid_rule_ind_term(terms[1], &key, &mut individuals)
                                {
                                    return None;
                                }
                                if *side == "Head" {
                                    head_only_obj = false;
                                }
                            }
                            "DataRangeAtom" => {
                                if terms.len() != 2 { return None; }
                                if *side == "Head" {
                                    head_only_obj = false;
                                }
                            }
                            "BuiltInAtom" => {
                                if terms.len() < 2 || terms[0].as_atom().is_none() {
                                    return None;
                                }
                                if *side == "Head" {
                                    head_only_obj = false;
                                }
                                let mut i = 1;
                                while i < terms.len() {
                                    if let Some((_, used)) = super::parse::glue_literal(&terms, i) {
                                        i += used;
                                        continue;
                                    }
                                    if matches!(terms[i], Node::List("Variable", inner) if inner.len() == 1 && inner[0].as_atom().is_some()) {
                                        i += 1;
                                        continue;
                                    }
                                    if let Some(tok) = terms[i].as_atom() {
                                        if !tok.starts_with(['"', '@'])
                                            && !tok.starts_with("^^")
                                            && (tok.starts_with('<') || tok.contains(':'))
                                        {
                                            if tok.starts_with("_:")
                                                || super::lenient::is_tracked_skolem_anon_iri(&key(tok))
                                            {
                                                return None;
                                            }
                                            record_named_individual(tok, &key, &mut individuals);
                                            i += 1;
                                            continue;
                                        }
                                    }
                                    return None;
                                }
                            }
                            _ => return None,
                        }
                    }
                }
                if !has_body || !has_head {
                    return None;
                }
                let head_obj_atoms = (head_only_obj && !head_obj_atoms_vec.is_empty())
                    .then_some(head_obj_atoms_vec);
                rule_infos.push(RuleInfo {
                    candidates: of_rule,
                    body_mentioned_roles,
                    body_obj_atoms,
                    body_class_atoms,
                    head_obj_atoms,
                    head_mentioned_roles,
                });
            }
            "SubClassOf" => {
                if args.len() != 2 { return None; }
                for a in &args {
                    if !walk_class_expr(
                        a,
                        mode,
                        &names,
                        &key,
                        &mut individuals,
                        &mut self_loop_properties,
                        &mut tainted_roles,
                    ) {
                        return None;
                    }
                }
                if allow_general_nominals {
                    if let Some(lhs) = args[0].as_atom().map(&key) {
                        record_existentials(&lhs, args[1], &key, &property_key, &mut class_existential_edges);
                    }
                }
            }
            "EquivalentClasses" | "DisjointClasses" => {
                if args.len() < 2 { return None; }
                for a in &args {
                    if !walk_class_expr(
                        a,
                        mode,
                        &names,
                        &key,
                        &mut individuals,
                        &mut self_loop_properties,
                        &mut tainted_roles,
                    ) {
                        return None;
                    }
                }
                if allow_general_nominals && *kind == "EquivalentClasses" && args.len() == 2 {
                    if let Some(lhs) = args[0].as_atom().map(&key) {
                        record_existentials(&lhs, args[1], &key, &property_key, &mut class_existential_edges);
                    }
                    if let Some(rhs) = args[1].as_atom().map(&key) {
                        record_existentials(&rhs, args[0], &key, &property_key, &mut class_existential_edges);
                    }
                }
                if allow_one_of && *kind == "EquivalentClasses" && args.len() == 2 {
                    let pair = match (args[0], args[1]) {
                        (Node::Atom(c), Node::List("ObjectOneOf", raw_members))
                        | (Node::List("ObjectOneOf", raw_members), Node::Atom(c)) => {
                            let c_iri = key(c);
                            if !c_iri.starts_with("http://www.w3.org/2002/07/owl#") {
                                let m_keys: Option<Vec<String>> = strip_annotations(raw_members)
                                    .into_iter()
                                    .map(|m| m.as_atom().map(&key))
                                    .collect();
                                if m_keys.as_ref().is_some_and(|ks| ks.len() == 1) {
                                    singleton_nominal_classes.insert(c_iri);
                                }
                                m_keys.map(|ks| (c.to_string(), ks))
                            } else {
                                None
                            }
                        }
                        _ => None,
                    };
                    if let Some(item) = pair {
                        enumerated_classes.push(item);
                    }
                }
            }
            "DisjointUnion" => {
                if args.len() < 3 { return None; }
                for a in &args {
                    if !walk_class_expr(
                        a,
                        mode,
                        &names,
                        &key,
                        &mut individuals,
                        &mut self_loop_properties,
                        &mut tainted_roles,
                    ) {
                        return None;
                    }
                }
            }
            "SubObjectPropertyOf" => {
                if args.len() != 2 { return None; }
                let sup = property_key(args[1])?;
                let sup_oriented = oriented_property(args[1])?;
                match args[0] {
                    Node::List("ObjectPropertyChain", members) => {
                        if members.is_empty() { return None; }
                        let mut sub = Vec::with_capacity(members.len());
                        let mut oriented = Vec::with_capacity(members.len());
                        let mut has_top = false;
                        for m in members {
                            if !check_obj_prop_expr(m, allow_general_nominals, &names) {
                                return None;
                            }
                            let pk = property_key(m)?;
                            if pk == TOP {
                                has_top = true;
                            }
                            tainted_roles.insert(pk.clone());
                            sub.push(pk);
                            oriented.push(oriented_property(m)?);
                        }
                        if has_top {
                            asserted_properties.insert(sup.clone());
                            self_loop_properties.insert(sup.clone());
                        }
                        inclusions.push((sub, sup.clone()));
                        oriented_chains.push((oriented, sup));
                    }
                    single => {
                        if !check_obj_prop_expr(single, allow_general_nominals, &names) {
                            return None;
                        }
                        let sub = property_key(single)?;
                        let sub_oriented = oriented_property(single)?;
                        if sub == TOP {
                            tainted_roles.insert(sup.clone());
                            asserted_properties.insert(sup.clone());
                            self_loop_properties.insert(sup.clone());
                        } else {
                            inclusions.push((vec![sub.clone()], sup.clone()));
                            unary_inclusions.push((sub, sup));
                            oriented_sub_axioms.push((sub_oriented.clone(), sup_oriented.clone()));
                            rbox_oriented_edges.push((sub_oriented.clone(), sup_oriented.clone()));
                            rbox_oriented_edges.push((
                                (sub_oriented.0, !sub_oriented.1),
                                (sup_oriented.0, !sup_oriented.1),
                            ));
                        }
                    }
                }
            }
            "EquivalentObjectProperties" | "InverseObjectProperties" => {
                if !allow_general_nominals && top(&node) { return None; }
                let min_arity = if *kind == "InverseObjectProperties" { 2 } else { 2 };
                if args.len() < min_arity || (*kind == "InverseObjectProperties" && args.len() != 2) {
                    return None;
                }
                let keys: Option<Vec<String>> = args.iter().map(|n| property_key(n)).collect();
                let keys = keys?;
                let oriented_args: Option<Vec<(String, bool)>> =
                    args.iter().map(|n| oriented_property(n)).collect();
                let oriented_args = oriented_args?;
                let has_top = keys.iter().any(|k| k == TOP);
                for sup in &keys {
                    if has_top && sup != TOP {
                        asserted_properties.insert(sup.clone());
                        self_loop_properties.insert(sup.clone());
                    }
                    inclusions.push((keys.clone(), sup.clone()));
                    for sub in &keys {
                        if sub != sup {
                            unary_inclusions.push((sub.clone(), sup.clone()));
                        }
                    }
                }
                if *kind == "InverseObjectProperties" {
                    inverse_pairs.insert((keys[0].clone(), keys[1].clone()));
                    inverse_pairs.insert((keys[1].clone(), keys[0].clone()));
                    let a = &oriented_args[0];
                    let b = &oriented_args[1];
                    rbox_oriented_edges.push((a.clone(), (b.0.clone(), !b.1)));
                    rbox_oriented_edges.push(((b.0.clone(), !b.1), a.clone()));
                    rbox_oriented_edges.push(((a.0.clone(), !a.1), b.clone()));
                    rbox_oriented_edges.push((b.clone(), (a.0.clone(), !a.1)));
                    if !a.1 && !b.1 && a.0 != b.0 && a.0 != TOP && a.0 != BOTTOM_OBJ && b.0 != TOP && b.0 != BOTTOM_OBJ {
                        named_inverse_edges.entry(a.0.clone()).or_default().insert(b.0.clone());
                        named_inverse_edges.entry(b.0.clone()).or_default().insert(a.0.clone());
                    } else {
                        tainted_roles.insert(a.0.clone());
                        tainted_roles.insert(b.0.clone());
                    }
                } else {
                    for k in &keys {
                        tainted_roles.insert(k.clone());
                    }
                    for left in &oriented_args {
                        for right in &oriented_args {
                            if left != right {
                                rbox_oriented_edges.push((left.clone(), right.clone()));
                                rbox_oriented_edges.push((
                                    (left.0.clone(), !left.1),
                                    (right.0.clone(), !right.1),
                                ));
                            }
                        }
                    }
                }
            }
            "ReflexiveObjectProperty" => {
                if args.len() != 1 || (!allow_general_nominals && top(&node)) { return None; }
                let p = property_key(args[0])?;
                tainted_roles.insert(p.clone());
                asserted_properties.insert(p.clone());
                self_loop_properties.insert(p);
            }
            "SymmetricObjectProperty" => {
                if args.len() != 1 || (!allow_general_nominals && top(&node)) { return None; }
                let p = property_key(args[0])?;
                let o = oriented_property(args[0])?;
                tainted_roles.insert(p.clone());
                symmetric_properties.insert(p);
                rbox_oriented_edges.push((o.clone(), (o.0.clone(), !o.1)));
                rbox_oriented_edges.push(((o.0.clone(), !o.1), o));
            }
            "TransitiveObjectProperty" => {
                if args.len() != 1 || (!allow_general_nominals && top(&node)) { return None; }
                let p = property_key(args[0])?;
                tainted_roles.insert(p.clone());
                transitive_properties.insert(p);
            }
            "DisjointObjectProperties" => {
                if args.len() < 2 || (!allow_general_nominals && top(&node)) {
                    return None;
                }
                for a in &args {
                    tainted_roles.insert(property_key(a)?);
                }
            }
            "FunctionalObjectProperty"
            | "InverseFunctionalObjectProperty"
            | "IrreflexiveObjectProperty"
            | "AsymmetricObjectProperty" => {
                if args.len() != 1 || (!allow_general_nominals && top(&node)) {
                    return None;
                }
                tainted_roles.insert(property_key(args[0])?);
            }
            "ObjectPropertyDomain" | "ObjectPropertyRange" => {
                if args.len() != 2 || !check_obj_prop_expr(args[0], allow_general_nominals, &names) {
                    return None;
                }
                if !walk_class_expr(
                    args[1],
                    mode,
                    &names,
                    &key,
                    &mut individuals,
                    &mut self_loop_properties,
                    &mut tainted_roles,
                ) {
                    return None;
                }
                let o = oriented_property(args[0])?;
                if let Some(cls_iri) = args[1].as_atom().and_then(|cls_tok| names.full(cls_tok)) {
                    if cls_iri != THING {
                        if *kind == "ObjectPropertyDomain" {
                            prop_domains.push((o, cls_iri));
                        } else {
                            prop_ranges.push((o, cls_iri));
                        }
                    }
                } else {
                    tainted_roles.insert(o.0);
                }
            }
            "DataPropertyDomain" => {
                if args.len() != 2 || args[0].as_atom().is_none() { return None; }
                if !walk_class_expr(
                    args[1],
                    mode,
                    &names,
                    &key,
                    &mut individuals,
                    &mut self_loop_properties,
                    &mut tainted_roles,
                ) {
                    return None;
                }
            }
            "SubDataPropertyOf"
            | "EquivalentDataProperties"
            | "DisjointDataProperties"
            | "DataPropertyRange"
            | "FunctionalDataProperty"
            | "DatatypeDefinition" => {}
            "ClassAssertion" => {
                if args.len() != 2 { return None; }
                if !walk_class_expr(
                    args[0],
                    mode,
                    &names,
                    &key,
                    &mut individuals,
                    &mut self_loop_properties,
                    &mut tainted_roles,
                ) {
                    return None;
                }
                let tok = args[1].as_atom()?;
                record_named_individual(tok, &key, &mut individuals);
                asserted_classes.extend(args[0].as_atom().map(key));
            }
            "ObjectPropertyAssertion" | "NegativeObjectPropertyAssertion" => {
                if args.len() != 3 || !check_obj_prop_expr(args[0], allow_general_nominals, &names) {
                    return None;
                }
                for a in &args[1..] {
                    let tok = a.as_atom()?;
                    record_named_individual(tok, &key, &mut individuals);
                }
                let pk = property_key(args[0])?;
                if *kind == "ObjectPropertyAssertion" {
                    asserted_properties.insert(pk);
                } else {
                    tainted_roles.insert(pk);
                }
            }
            "DataPropertyAssertion" | "NegativeDataPropertyAssertion" => {
                if args.len() < 3 { return None; }
                let tok = args[1].as_atom()?;
                record_named_individual(tok, &key, &mut individuals);
            }
            "DifferentIndividuals" => {
                if args.len() < 2 { return None; }
                for a in &args {
                    let tok = a.as_atom()?;
                    record_named_individual(tok, &key, &mut individuals);
                }
            }
            "SameIndividual" => {
                if !allow_general_nominals || args.len() < 2 { return None; }
                for a in &args {
                    let tok = a.as_atom()?;
                    record_named_individual(tok, &key, &mut individuals);
                }
            }
            _ => return None,
        }
    };
    if rules.is_empty() { return None; }
    // Exact conservative head-role rule elimination (iterated to fixed point):
    // a group `G` of 1 property (or 2 mutually unique declared inverses) that
    // occurs only in its own `InverseObjectProperties`, positive assertions,
    // incoming `SubObjectPropertyOf`, outgoing `SubObjectPropertyOf` entailed
    // by each rule's body via non-`G` RBox axioms, `Domain`/`Range` named
    // classes present in each rule's body, and pure `G`-headed rule heads can
    // have its rules removed without changing satisfiability or any named
    // class extension (every model of `O \ R_G` extends to `O` by adding the
    // rule head pairs to `G`).
    let closed_group = |p: &str| -> Option<(String, Option<String>)> {
        if p == TOP || p == BOTTOM_OBJ || tainted_roles.contains(p) {
            return None;
        }
        match named_inverse_edges.get(p) {
            None => Some((p.to_string(), None)),
            Some(invs) if invs.len() == 1 => {
                let q = invs.iter().next().unwrap();
                if q == p
                    || q == TOP
                    || q == BOTTOM_OBJ
                    || tainted_roles.contains(q)
                    || named_inverse_edges
                        .get(q)
                        .is_none_or(|back| back.len() != 1 || !back.contains(p))
                {
                    return None;
                }
                if p < q.as_str() {
                    Some((p.to_string(), Some(q.clone())))
                } else {
                    Some((q.clone(), Some(p.to_string())))
                }
            }
            Some(_) => None,
        }
    };
    let mut eliminated_rule = vec![false; rule_infos.len()];
    let mut conservative_count = 0usize;
    loop {
        let mut candidate_groups: BTreeSet<(String, Option<String>)> = BTreeSet::new();
        for (idx, info) in rule_infos.iter().enumerate() {
            if eliminated_rule[idx] {
                continue;
            }
            if let Some(head_atoms) = &info.head_obj_atoms {
                for ((r, _), _, _) in head_atoms {
                    if let Some(group) = closed_group(r) {
                        candidate_groups.insert(group);
                    }
                }
            }
        }
        let mut changed = false;
        for (p_fwd, p_inv_opt) in candidate_groups {
            let in_g = |r: &str| r == p_fwd.as_str() || p_inv_opt.as_deref() == Some(r);
            let rel_dir = |r: &str, inv: bool| if r == p_fwd.as_str() { inv } else { !inv };
            // Check every remaining rule's interaction with `G`.
            let mut group_rule_indices: Vec<usize> = Vec::new();
            let mut group_ok = true;
            for (idx, info) in rule_infos.iter().enumerate() {
                if eliminated_rule[idx] {
                    continue;
                }
                if info.body_mentioned_roles.iter().any(|r| in_g(r)) {
                    group_ok = false;
                    break;
                }
                match &info.head_obj_atoms {
                    Some(head_atoms) => {
                        let any_in = head_atoms.iter().any(|((r, _), _, _)| in_g(r));
                        if any_in {
                            let all_in = head_atoms.iter().all(|((r, _), _, _)| in_g(r));
                            if !all_in {
                                group_ok = false;
                                break;
                            }
                            group_rule_indices.push(idx);
                        }
                    }
                    None => {
                        if info.head_mentioned_roles.iter().any(|r| in_g(r)) {
                            group_ok = false;
                            break;
                        }
                    }
                }
            }
            if !group_ok || group_rule_indices.is_empty() {
                continue;
            }
            // Collect super-property, domain, and range requirements on `p_fwd`.
            let mut required_supers: Vec<(String, bool)> = Vec::new();
            for ((sub_r, sub_inv), (sup_r, sup_inv)) in &oriented_sub_axioms {
                if !in_g(sub_r) {
                    continue;
                }
                if in_g(sup_r) {
                    if rel_dir(sub_r, *sub_inv) != rel_dir(sup_r, *sup_inv) {
                        group_ok = false;
                        break;
                    }
                    continue;
                }
                if sup_r == TOP {
                    continue;
                }
                if sup_r == BOTTOM_OBJ {
                    group_ok = false;
                    break;
                }
                required_supers.push((sup_r.clone(), *sup_inv ^ rel_dir(sub_r, *sub_inv)));
            }
            if !group_ok {
                continue;
            }
            let mut required_dom_classes: Vec<&str> = Vec::new();
            let mut required_ran_classes: Vec<&str> = Vec::new();
            for ((r, is_inv), cls_iri) in &prop_domains {
                if in_g(r) {
                    if !rel_dir(r, *is_inv) {
                        required_dom_classes.push(cls_iri.as_str());
                    } else {
                        required_ran_classes.push(cls_iri.as_str());
                    }
                }
            }
            for ((r, is_inv), cls_iri) in &prop_ranges {
                if in_g(r) {
                    if !rel_dir(r, *is_inv) {
                        required_ran_classes.push(cls_iri.as_str());
                    } else {
                        required_dom_classes.push(cls_iri.as_str());
                    }
                }
            }
            // Verify every head atom of every rule in `group_rule_indices`.
            for &idx in &group_rule_indices {
                let info = &rule_infos[idx];
                let head_atoms = info.head_obj_atoms.as_ref().unwrap();
                for ((hr, hinv), t1, t2) in head_atoms {
                    let (u, v) = if !rel_dir(hr, *hinv) { (t1, t2) } else { (t2, t1) };
                    if !required_dom_classes
                        .iter()
                        .all(|&c| info.body_class_atoms.iter().any(|(bc, bt)| bc == c && bt == u))
                    {
                        group_ok = false;
                        break;
                    }
                    if !required_ran_classes
                        .iter()
                        .all(|&c| info.body_class_atoms.iter().any(|(bc, bt)| bc == c && bt == v))
                    {
                        group_ok = false;
                        break;
                    }
                    if !required_supers.is_empty() {
                        let mut entailed: BTreeSet<(String, bool)> = BTreeSet::new();
                        let mut stack: Vec<(String, bool)> = Vec::new();
                        for ((br, binv), s1, s2) in &info.body_obj_atoms {
                            if s1 == u && s2 == v {
                                let key_pair = (br.clone(), *binv);
                                if entailed.insert(key_pair.clone()) {
                                    stack.push(key_pair);
                                }
                            }
                            if s1 == v && s2 == u {
                                let key_pair = (br.clone(), !*binv);
                                if entailed.insert(key_pair.clone()) {
                                    stack.push(key_pair);
                                }
                            }
                        }
                        while let Some(cur) = stack.pop() {
                            for (src, dst) in &rbox_oriented_edges {
                                if !in_g(&src.0) && !in_g(&dst.0) && *src == cur {
                                    if entailed.insert(dst.clone()) {
                                        stack.push(dst.clone());
                                    }
                                }
                            }
                        }
                        if !required_supers.iter().all(|req| entailed.contains(req)) {
                            group_ok = false;
                            break;
                        }
                    }
                }
                if !group_ok {
                    break;
                }
            }
            if group_ok {
                for idx in group_rule_indices {
                    eliminated_rule[idx] = true;
                    conservative_count += 1;
                }
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    let mut candidates: Vec<Vec<Candidate>> = Vec::new();
    for (idx, info) in rule_infos.into_iter().enumerate() {
        if eliminated_rule[idx] {
            continue;
        }
        if info.candidates.is_empty() {
            return None;
        }
        candidates.push(info.candidates);
    }
    for p in symmetric_properties.intersection(&transitive_properties) {
        self_loop_properties.insert(p.clone());
    }
    for (members, sup) in &oriented_chains {
        let has_inverse_pair = members.windows(2).any(|pair| {
            let ((a, inv_a), (b, inv_b)) = (&pair[0], &pair[1]);
            (a == b && (*inv_a != *inv_b || symmetric_properties.contains(a)))
                || (*inv_a == *inv_b && inverse_pairs.contains(&(a.clone(), b.clone())))
        });
        if has_inverse_pair {
            self_loop_properties.insert(sup.clone());
        }
    }
    loop {
        let before = self_loop_properties.len();
        for (sub, sup) in &unary_inclusions {
            if self_loop_properties.contains(sub) {
                self_loop_properties.insert(sup.clone());
            }
        }
        for (members, sup) in &oriented_chains {
            if !members.is_empty()
                && members.iter().all(|(m, _)| self_loop_properties.contains(m))
            {
                self_loop_properties.insert(sup.clone());
            }
        }
        if self_loop_properties.len() == before {
            break;
        }
    }
    let mut forced_nominal_edge_properties: BTreeSet<String> = BTreeSet::new();
    if allow_general_nominals && !singleton_nominal_classes.is_empty() {
        for (lhs, prop, target) in &class_existential_edges {
            if singleton_nominal_classes.contains(lhs)
                && singleton_nominal_classes.contains(target)
            {
                forced_nominal_edge_properties.insert(prop.clone());
                asserted_properties.insert(prop.clone());
            }
        }
        loop {
            let before = forced_nominal_edge_properties.len();
            for (sub, sup) in &inclusions {
                if sub.iter().any(|m| forced_nominal_edge_properties.contains(m)) {
                    forced_nominal_edge_properties.insert(sup.clone());
                }
            }
            if forced_nominal_edge_properties.len() == before {
                break;
            }
        }
        if !forced_nominal_edge_properties.is_empty()
            && candidates.iter().any(|of_rule| {
                of_rule
                    .iter()
                    .all(|c| c.property && forced_nominal_edge_properties.contains(&c.key))
            })
        {
            // Every blocking choice for at least one rule forbids a property
            // forced between two singleton nominal classes, so `strong` is
            // unconditionally inconsistent; decline the sandwich immediately.
            return None;
        }
    }
    loop {
        let before = asserted_properties.len();
        for (sub, sup) in &inclusions {
            if sub.iter().any(|member| asserted_properties.contains(member)) {
                asserted_properties.insert(sup.clone());
            }
        }
        if asserted_properties.len() == before { break; }
    }
    let mut properties: BTreeSet<String> = BTreeSet::new();
    let mut classes: BTreeSet<String> = BTreeSet::new();
    for of_rule in &candidates {
        let clean_property = || {
            of_rule.iter().find(|c| {
                c.property
                    && !asserted_properties.contains(&c.key)
                    && !self_loop_properties.contains(&c.key)
            })
        };
        let free_property = || of_rule.iter().find(|c| c.property && !asserted_properties.contains(&c.key));
        let free_class = || of_rule.iter().find(|c| !c.property && !asserted_classes.contains(&c.key));
        let chosen = if prefer_classes {
            free_class().or_else(clean_property).or_else(free_property)
        } else {
            clean_property().or_else(free_class).or_else(free_property)
        }
        .unwrap_or(&of_rule[0]);
        if chosen.property { properties.insert(chosen.text.clone()); } else { classes.insert(chosen.text.clone()); }
    }
    let mut strong = String::with_capacity(text.len());
    let mut copied = 0;
    for (start, stop) in &rules {
        strong.push_str(&text[copied..*start]);
        copied = *stop;
    }
    strong.push_str(&text[copied..end]);
    let weak = if mode == NominalMode::All {
        let mut w = strong.clone();
        w.push_str(&text[end..]);
        w
    } else {
        String::new()
    };
    let tracked_fresh = if !individuals.is_empty() && !candidates.is_empty() {
        let ns = super::fresh_iri::fresh_namespace(text, NAMESPACE_STEM, "#");
        let class_iri = format!("{ns}Unrelated");
        let class = format!("<{class_iri}>");
        strong.push_str(&format!("\nDeclaration(Class({class}))\n"));
        for property in &properties {
            strong.push_str(&format!(
                "SubClassOf({class} ObjectAllValuesFrom({property} ObjectComplementOf({class})))\n"
            ));
        }
        for named in &classes {
            strong.push_str(&format!("SubClassOf({class} ObjectComplementOf({named}))\n"));
        }
        for individual in individuals.values() {
            strong.push_str(&format!("ClassAssertion({class} {individual})\n"));
        }
        // In `strong`, every named member `ai` of `EquivalentClasses(X ObjectOneOf(a1..an))`
        // has `ClassAssertion(N ai)`, so `SubClassOf(X N)` is already logically entailed
        // (`Mod(strong)` is unchanged) and lets rule-free `closed_enumerations` eliminate
        // closed annotation-value enumerations from `strong` without losing exactness.
        for (cls_tok, member_keys) in &enumerated_classes {
            if !member_keys.is_empty() && member_keys.iter().all(|k| individuals.contains_key(k)) {
                strong.push_str(&format!("SubClassOf({cls_tok} {class})\n"));
            }
        }
        Some(class_iri)
    } else {
        None
    };
    strong.push_str(&text[end..]);
    if std::env::var_os("KM_TIMING").is_some() {
        eprintln!(
            "KM_TIMING idle rules{}: {} rule(s) removed ({} conservative), {} individual(s) unrelated",
            match mode {
                NominalMode::None => "",
                NominalMode::ClosedEnumsOnly => " (closed-enums)",
                NominalMode::All => " (sandwich)",
            },
            rules.len(),
            conservative_count,
            if tracked_fresh.is_some() { individuals.len() } else { 0 }
        );
    }
    Some((weak, strong, tracked_fresh))
}

#[cfg(test)]
mod tests {
    use super::{encode, encode_sandwich};

    fn ontology(axioms: &str) -> String {
        format!("Prefix(:=<http://e/>)\nOntology(<http://e/o>\n{axioms}\n)\n")
    }

    const RULE: &str = "DLSafeRule(Body(ClassAtom(:C Variable(:x)) ObjectPropertyAtom(ObjectInverseOf(:r) Variable(:x) :b)) \
                        Head(ClassAtom(:D Variable(:x))))";

    #[test]
    fn conservative_head_role_rules_are_eliminated_and_non_conservative_stay_blocked() {
        let class = "<urn:km:internal:idle-rules#Unrelated>";
        // BFO/RO-style pattern (like GEO's R2): head role `:hq` and its unique
        // declared inverse `:qof` appear only in their own inverse axiom,
        // super-properties entailed by the rule body via non-group RBox axioms,
        // and a range class present in the rule body.
        let geo_like = ontology(
            "InverseObjectProperties(:char_of :has_char)\n\
             InverseObjectProperties(:qof :hq)\n\
             SubObjectPropertyOf(:hq :has_char)\n\
             SubObjectPropertyOf(:qof :char_of)\n\
             ObjectPropertyRange(:hq :Quality)\n\
             ObjectPropertyAssertion(:has_char :e0 :d0)\n\
             ClassAssertion(:Quality :d0)\n\
             DLSafeRule(Body(ObjectPropertyAtom(:has_char Variable(:e) Variable(:d)) ClassAtom(:Quality Variable(:d))) \
                        Head(ObjectPropertyAtom(:hq Variable(:e) Variable(:d))))\n\
             DLSafeRule(Body(ObjectPropertyAtom(:has_char Variable(:e) Variable(:d)) ClassAtom(:Role Variable(:d))) \
                        Head(ObjectPropertyAtom(:hr Variable(:e) Variable(:d))))\n\
             ObjectPropertyDomain(:hr :Bearer)\n\
             SubObjectPropertyOf(:hr :has_char)\n\
             ObjectPropertyRange(:hr :Role)",
        );
        let out = encode(&geo_like).unwrap();
        assert!(!out.contains("DLSafeRule"));
        // R_hq is conservative so :Quality is NOT forbidden on :d0;
        // R_hr is non-conservative (domain :Bearer not in body) so :Role IS blocked.
        assert!(!out.contains("ObjectComplementOf(:Quality)"), "{out}");
        assert!(out.contains(&format!("SubClassOf({class} ObjectComplementOf(:Role))")), "{out}");

        // When ALL rules are conservative, no `Unrelated` class is needed at all
        // and sandwich `weak == strong`.
        let all_cons = ontology(
            "InverseObjectProperties(:char_of :has_char)\n\
             InverseObjectProperties(:qof :hq)\n\
             SubObjectPropertyOf(:hq :has_char)\n\
             SubObjectPropertyOf(:qof :char_of)\n\
             ObjectPropertyRange(:hq :Quality)\n\
             ObjectPropertyAssertion(:has_char :e0 :d0)\n\
             ClassAssertion(:Quality :d0)\n\
             SubClassOf(:A ObjectHasValue(:u :e0))\n\
             DLSafeRule(Body(ObjectPropertyAtom(:has_char Variable(:e) Variable(:d)) ClassAtom(:Quality Variable(:d))) \
                        Head(ObjectPropertyAtom(:hq Variable(:e) Variable(:d))))",
        );
        let (weak, strong) = encode_sandwich(&all_cons, false).unwrap();
        assert_eq!(weak, strong);
        assert!(!strong.contains("DLSafeRule"));
        assert!(!strong.contains(class));

        // Chained conservative rules (fixed point): removing R_p2 makes R_p1 conservative too.
        let chained = ontology(
            "ObjectPropertyAssertion(:base :a :b)\n\
             DLSafeRule(Body(ObjectPropertyAtom(:base Variable(:x) Variable(:y))) \
                        Head(ObjectPropertyAtom(:p1 Variable(:x) Variable(:y))))\n\
             DLSafeRule(Body(ObjectPropertyAtom(:p1 Variable(:x) Variable(:y))) \
                        Head(ObjectPropertyAtom(:p2 Variable(:x) Variable(:y))))",
        );
        let out = encode(&chained).unwrap();
        assert!(!out.contains(class), "fixed point must eliminate both chained conservative rules: {out}");

        // Every non-conservative constraint on `:hq` or `:qof` MUST prevent
        // conservative elimination and force `Unrelated` blocking.
        for trap in [
            "SubClassOf(:X ObjectSomeValuesFrom(:hq :Y))",
            "SubClassOf(:X ObjectSomeValuesFrom(:qof :Y))",
            "SubClassOf(:X ObjectAllValuesFrom(:hq :Y))",
            "ObjectPropertyDomain(:hq :Bearer)",
            "ObjectPropertyRange(:qof :Bearer)",
            "ObjectPropertyRange(:hq ObjectIntersectionOf(:Quality :Other))",
            "SubObjectPropertyOf(:hq :other_super)",
            "SubObjectPropertyOf(:qof :other_super)",
            "SubObjectPropertyOf(:hq :qof)",
            "SubObjectPropertyOf(ObjectPropertyChain(:hq :has_char) :other_super)",
            "SubObjectPropertyOf(ObjectPropertyChain(:hq owl:bottomObjectProperty) :other_super)",
            "SubObjectPropertyOf(:hq owl:bottomObjectProperty)",
            "SubClassOf(:X ObjectHasSelf(:hq))",
            "SubClassOf(:X ObjectHasSelf(:qof))",
            "SubClassOf(:X ObjectMinCardinality(1 :hq :Quality))",
            "SubClassOf(:X ObjectMaxCardinality(1 :hq))",
            "SubClassOf(:X ObjectExactCardinality(1 :hq))",
            "EquivalentObjectProperties(:hq :other_super)",
            "DisjointObjectProperties(:hq :other_super)",
            "FunctionalObjectProperty(:hq)",
            "InverseFunctionalObjectProperty(:hq)",
            "ReflexiveObjectProperty(:hq)",
            "IrreflexiveObjectProperty(:hq)",
            "AsymmetricObjectProperty(:hq)",
            "SymmetricObjectProperty(:hq)",
            "TransitiveObjectProperty(:hq)",
            "NegativeObjectPropertyAssertion(:hq :e0 :d0)",
            "InverseObjectProperties(:hq :qof2)",
            "DLSafeRule(Body(ObjectPropertyAtom(:hq Variable(:x) Variable(:y))) Head(ClassAtom(:Bad Variable(:x))))",
        ] {
            let src = ontology(&format!(
                "InverseObjectProperties(:char_of :has_char)\n\
                 InverseObjectProperties(:qof :hq)\n\
                 SubObjectPropertyOf(:hq :has_char)\n\
                 SubObjectPropertyOf(:qof :char_of)\n\
                 ObjectPropertyRange(:hq :Quality)\n\
                 ObjectPropertyAssertion(:has_char :e0 :d0)\n\
                 ClassAssertion(:Quality :d0)\n\
                 {trap}\n\
                 DLSafeRule(Body(ObjectPropertyAtom(:has_char Variable(:e) Variable(:d)) ClassAtom(:Quality Variable(:d))) \
                            Head(ObjectPropertyAtom(:hq Variable(:e) Variable(:d))))"
            ));
            let out = encode(&src).unwrap();
            assert!(
                out.contains(class),
                "trap `{trap}` must block conservative elimination and emit Unrelated:\n{out}"
            );
        }

        // Sandwich-only traps (involving owl:topObjectProperty or ObjectHasValue):
        // every chain containing owl:topObjectProperty MUST taint all chain members
        // (regression test for a99 Defect #1).
        for sandwich_trap in [
            "SubObjectPropertyOf(ObjectPropertyChain(:hq owl:topObjectProperty) :other_super)",
            "SubObjectPropertyOf(ObjectPropertyChain(owl:topObjectProperty :hq) :other_super)",
            "SubObjectPropertyOf(ObjectPropertyChain(ObjectInverseOf(:hq) owl:topObjectProperty) :other_super)",
            "SubObjectPropertyOf(ObjectPropertyChain(:qof owl:topObjectProperty) :other_super)",
            "SubObjectPropertyOf(owl:topObjectProperty :hq)",
            "SubClassOf(:X ObjectHasValue(:hq :d0))",
            "SubClassOf(:X ObjectHasValue(:qof :e0))",
        ] {
            let src = ontology(&format!(
                "InverseObjectProperties(:char_of :has_char)\n\
                 InverseObjectProperties(:qof :hq)\n\
                 SubObjectPropertyOf(:hq :has_char)\n\
                 SubObjectPropertyOf(:qof :char_of)\n\
                 ObjectPropertyRange(:hq :Quality)\n\
                 ObjectPropertyAssertion(:has_char :e0 :d0)\n\
                 ClassAssertion(:Quality :d0)\n\
                 {sandwich_trap}\n\
                 DLSafeRule(Body(ObjectPropertyAtom(:has_char Variable(:e) Variable(:d)) ClassAtom(:Quality Variable(:d))) \
                            Head(ObjectPropertyAtom(:hq Variable(:e) Variable(:d))))"
            ));
            let (weak, strong) = encode_sandwich(&src, false).unwrap();
            assert_ne!(
                weak, strong,
                "sandwich trap `{sandwich_trap}` must NOT eliminate :hq rule as conservative:\n{strong}"
            );
            assert!(
                strong.contains(class),
                "sandwich trap `{sandwich_trap}` must emit Unrelated:\n{strong}"
            );
        }
    }

    #[test]
    fn rules_are_removed_and_individuals_unrelated() {
        let out = encode(&ontology(&format!(
            "Declaration(NamedIndividual(:a))\nDeclaration(ObjectProperty(owl:topObjectProperty))\nSubObjectPropertyOf(:r owl:topObjectProperty)\n{RULE}\nClassAssertion(:C :c)\nObjectPropertyAssertion(:q _:anon :a)"
        )))
        .unwrap();
        assert!(!out.contains("DLSafeRule"));
        let class = "<urn:km:internal:idle-rules#Unrelated>";
        assert!(out.contains(&format!(
            "SubClassOf({class} ObjectAllValuesFrom(ObjectInverseOf(:r) ObjectComplementOf({class})))"
        )));
        for individual in [":a", ":b", ":c"] {
            assert!(out.contains(&format!("ClassAssertion({class} {individual})")), "{individual}");
        }
        assert!(!out.contains("_:anon\n") && !out.contains(&format!("ClassAssertion({class} _:anon)")));
        assert!(out.trim_end().ends_with(')'));
    }

    #[test]
    fn other_sources_are_left_alone() {
        for other in [
            "SameIndividual(:a :b)",
            "SubClassOf(:C ObjectHasValue(:r :a))",
            "SubClassOf(:C ObjectSomeValuesFrom(owl:topObjectProperty :D))",
            "SubObjectPropertyOf(owl:topObjectProperty :r)",
            "DLSafeRule(Body(ClassAtom(owl:Thing Variable(:x))) Head(ClassAtom(:D Variable(:x))))",
            "DLSafeRule(Body(ObjectPropertyAtom(owl:topObjectProperty Variable(:x) Variable(:y))) Head(ClassAtom(:D Variable(:x))))",
        ] {
            assert!(encode(&ontology(&format!("{RULE}\n{other}"))).is_none(), "{other}");
        }
        assert!(encode(&ontology("SubClassOf(:C :D)")).is_none());
    }

    #[test]
    fn an_asserted_or_reflexive_property_is_not_the_one_made_empty() {
        let class = "<urn:km:internal:idle-rules#Unrelated>";
        // `r` is asserted, and `t` is a told super property of it: the class
        // atom of the rule is taken.
        let out = encode(&ontology(&format!(
            "ObjectPropertyAssertion(:r :a :b)\nSubObjectPropertyOf(:r :t)\n{RULE}\n\
             DLSafeRule(Body(ObjectPropertyAtom(:t Variable(:x) Variable(:y)) ObjectPropertyAtom(:u Variable(:y) Variable(:x))) \
             Head(ClassAtom(:D Variable(:x))))"
        )))
        .unwrap();
        assert!(out.contains("ObjectPropertyAssertion(:r :a :b)"));
        assert!(out.contains(&format!("SubClassOf({class} ObjectComplementOf(:C))")));
        assert!(out.contains(&format!(
            "SubClassOf({class} ObjectAllValuesFrom(:u ObjectComplementOf({class})))"
        )));
        assert!(!out.contains("ObjectAllValuesFrom(:t "));
        assert!(!out.contains("ObjectAllValuesFrom(ObjectInverseOf(:r) "));
        // Reflexive property is avoided in favor of another candidate property.
        let refl = encode(&ontology(
            "ReflexiveObjectProperty(:p)\nClassAssertion(:E :a)\n\
             DLSafeRule(Body(ObjectPropertyAtom(:p Variable(:x) Variable(:y)) ObjectPropertyAtom(:q Variable(:y) Variable(:x))) \
             Head(ClassAtom(:D Variable(:x))))",
        ))
        .unwrap();
        assert!(refl.contains(&format!(
            "SubClassOf({class} ObjectAllValuesFrom(:q ObjectComplementOf({class})))"
        )));
        assert!(!refl.contains("ObjectAllValuesFrom(:p "));
        // An inverse-pair chain `p1 o p2 <= loop_r` (with `p2 = inv(p1)`) can
        // force self-loops from anonymous existentials, so it is avoided too.
        let inv_chain = encode(&ontology(
            "InverseObjectProperties(:p1 :p2)\n\
             SubObjectPropertyOf(ObjectPropertyChain(:p1 :p2) :loop_r)\n\
             ClassAssertion(:E :a)\n\
             DLSafeRule(Body(ObjectPropertyAtom(:loop_r Variable(:x) Variable(:y)) ObjectPropertyAtom(:q Variable(:x) Variable(:y))) \
             Head(ClassAtom(:D Variable(:x))))",
        ))
        .unwrap();
        assert!(inv_chain.contains(&format!(
            "SubClassOf({class} ObjectAllValuesFrom(:q ObjectComplementOf({class})))"
        )));
        assert!(!inv_chain.contains("ObjectAllValuesFrom(:loop_r "));
        // Symmetric+transitive role is also avoided.
        let sym_trans = encode(&ontology(
            "SymmetricObjectProperty(:st)\nTransitiveObjectProperty(:st)\n\
             ClassAssertion(:E :a)\n\
             DLSafeRule(Body(ObjectPropertyAtom(:st Variable(:x) Variable(:y)) ObjectPropertyAtom(:q Variable(:x) Variable(:y))) \
             Head(ClassAtom(:D Variable(:x))))",
        ))
        .unwrap();
        assert!(sym_trans.contains(&format!(
            "SubClassOf({class} ObjectAllValuesFrom(:q ObjectComplementOf({class})))"
        )));
        assert!(!sym_trans.contains("ObjectAllValuesFrom(:st "));
        // A rule with class atoms only.
        let out = encode(&ontology(
            "ClassAssertion(:E :a)\nDLSafeRule(Body(ClassAtom(:C Variable(:x))) Head(ClassAtom(:D Variable(:x))))",
        ))
        .unwrap();
        assert!(out.contains(&format!("SubClassOf({class} ObjectComplementOf(:C))")));
    }

    #[test]
    fn sandwich_collects_nominal_and_same_individuals() {
        let class = "<urn:km:internal:idle-rules#Unrelated>";
        let src = ontology(&format!(
            "EquivalentClasses(:E ObjectOneOf(:n1 :n2))\n\
             SubClassOf(:F ObjectHasValue(:h :n3))\n\
             SameIndividual(:n4 :n5)\n\
             {RULE}"
        ));
        assert!(encode(&src).is_none());
        let (weak, strong) = encode_sandwich(&src, false).unwrap();
        assert!(!weak.contains("DLSafeRule"));
        assert!(!weak.contains(class));
        assert!(!strong.contains("DLSafeRule"));
        for ind in [":b", ":n1", ":n2", ":n3", ":n4", ":n5"] {
            assert!(
                strong.contains(&format!("ClassAssertion({class} {ind})")),
                "{ind} missing from strong:\n{strong}"
            );
        }
    }

    #[test]
    fn imports_and_unknown_axioms_fail_closed_and_collisions_rename() {
        assert!(encode(&ontology(&format!("Import(<http://e/other>)\n{RULE}"))).is_none());
        assert!(encode_sandwich(&ontology(&format!("Import(<http://e/other>)\n{RULE}")), false).is_none());
        assert!(encode(&ontology(&format!("UnknownAxiom(:A :B)\n{RULE}"))).is_none());
        assert!(encode_sandwich(&ontology(&format!("SubClassOf(:A UnknownClassExpr(:B))\n{RULE}")), false).is_none());
        let (strong, fresh) = super::encode_with_tracked(
            &ontology(&format!(
                "Declaration(Class(<urn:km:internal:idle-rules#Unrelated>))\n\
                 Declaration(NamedIndividual(:a))\n{RULE}"
            )),
            false,
        )
        .unwrap();
        assert_eq!(fresh.as_deref(), Some("urn:km:internal:idle-rules-1#Unrelated"));
        assert!(strong.contains("Declaration(Class(<urn:km:internal:idle-rules#Unrelated>))"));
        assert!(strong.contains("Declaration(Class(<urn:km:internal:idle-rules-1#Unrelated>))"));
    }

    #[test]
    fn leaf_nominal_subclasses_admits_pure_leaves_and_rejects_non_leaves() {
        let ok = ontology(
            "SubClassOf(:Y :P)\n\
             SubClassOf(:Y ObjectSomeValuesFrom(:r ObjectOneOf(:a :b)))\n\
             SubClassOf(:Z :Q)\n\
             SubClassOf(:Z ObjectHasValue(:r :c))\n\
             ClassAssertion(:Y :a)\n\
             SubClassOf(:P :R)",
        );
        let leaves = super::leaf_nominal_subclasses(&ok).expect("pure leaf nominal classes admitted");
        assert_eq!(
            leaves.get("http://e/Y").map(Vec::as_slice),
            Some(&["http://e/P".to_string()][..])
        );
        assert_eq!(
            leaves.get("http://e/Z").map(Vec::as_slice),
            Some(&["http://e/Q".to_string()][..])
        );
        // Any non-leaf use of :Y, nominal outside SubClassOf(Y, E), or forbidden
        // construct must fail closed.
        for bad in [
            "SubClassOf(:Y ObjectSomeValuesFrom(:r ObjectOneOf(:a)))\nSubClassOf(:C :Y)",
            "SubClassOf(:Y ObjectSomeValuesFrom(:r ObjectOneOf(:a)))\nSubClassOf(:C ObjectSomeValuesFrom(:s :Y))",
            "SubClassOf(:Y ObjectSomeValuesFrom(:r ObjectOneOf(:a)))\nDisjointClasses(:Y :C)",
            "SubClassOf(:Y ObjectSomeValuesFrom(:r ObjectOneOf(:a)))\nEquivalentClasses(:Y :P)",
            "SubClassOf(:Y ObjectSomeValuesFrom(:r ObjectOneOf(:a)))\nObjectPropertyRange(:s :Y)",
            "SubClassOf(:Y ObjectSomeValuesFrom(:r ObjectOneOf(:a)))\nSubClassOf(:Y ObjectAllValuesFrom(:s :Y))",
            "SubClassOf(owl:Thing ObjectOneOf(:a))",
            "SubClassOf(ObjectIntersectionOf(:Y :P) ObjectHasValue(:r :a))",
            "EquivalentClasses(:Y ObjectHasValue(:r :a))",
            "ClassAssertion(ObjectHasValue(:r :a) :b)",
            "SubClassOf(:Y ObjectHasValue(:r :a))\nSameIndividual(:a :b)",
            "SubClassOf(:Y ObjectHasValue(:r :a))\nSubClassOf(:A ObjectSomeValuesFrom(owl:topObjectProperty :B))",
            "SubClassOf(:Y ObjectHasValue(:r :a))\nHasKey(:P (:r) ())",
        ] {
            assert!(
                super::leaf_nominal_subclasses(&ontology(bad)).is_none(),
                "must fail closed on: {bad}"
            );
        }
    }
}
