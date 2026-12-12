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

/// Namespace of the fresh class. A source that mentions it is left as is.
pub const NAMESPACE: &str = "urn:km:internal:idle-rules#";

const TOP: &str = "http://www.w3.org/2002/07/owl#topObjectProperty";
const THING: &str = "http://www.w3.org/2002/07/owl#Thing";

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
    if super::lenient::is_skolem_anon_iri(&full) {
        return;
    }
    individuals.entry(full).or_insert_with(|| token.to_string());
}

fn collect_nominal_individuals(
    node: &Node<'_>,
    key: &impl Fn(&str) -> String,
    individuals: &mut BTreeMap<String, String>,
) {
    match node {
        Node::Atom(_) => {}
        Node::List("Annotation", _) => {}
        Node::List("ObjectOneOf", args) => {
            for arg in args {
                if let Some(token) = arg.as_atom() {
                    record_named_individual(token, key, individuals);
                }
            }
        }
        Node::List("ObjectHasValue", args) => {
            if let Some(token) = args.get(1).and_then(|n| n.as_atom()) {
                record_named_individual(token, key, individuals);
            }
        }
        Node::List(_, args) => {
            for arg in args {
                collect_nominal_individuals(arg, key, individuals);
            }
        }
    }
}

fn collect_has_self_properties(
    node: &Node<'_>,
    names: &Names,
    out: &mut BTreeSet<String>,
) {
    match node {
        Node::Atom(_) => {}
        Node::List("Annotation", _) => {}
        Node::List("ObjectHasSelf", args) => {
            let prop = match args.first() {
                Some(Node::Atom(tok)) => Some(names.full(tok).unwrap_or_else(|| (*tok).to_string())),
                Some(Node::List("ObjectInverseOf", inner)) => inner
                    .first()
                    .and_then(Node::as_atom)
                    .map(|tok| names.full(tok).unwrap_or_else(|| tok.to_string())),
                _ => None,
            };
            if let Some(p) = prop {
                out.insert(p);
            }
        }
        Node::List(_, args) => {
            for arg in args {
                collect_has_self_properties(arg, names, out);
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
    encode_impl(text, prefer_classes, false).map(|(_, strong)| strong)
}

/// Sandwich pair `(O \ R, S)` for sources with nominals, `SameIndividual`, or
/// `owl:topObjectProperty` where single-run [`encode_with`] declines.
/// Every model of `S` is a model of `O`, and every model of `O` is a model of
/// `O \ R`; the caller must verify exact taxonomy equivalence between both
/// sides before publishing.
pub fn encode_sandwich(text: &str, prefer_classes: bool) -> Option<(String, String)> {
    encode_impl(text, prefer_classes, true)
}

fn encode_impl(text: &str, prefer_classes: bool, allow_nominals: bool) -> Option<(String, String)> {
    if std::env::var_os("KM_NO_IDLE_RULES").is_some() || !text.contains("DLSafeRule") {
        return None;
    }
    if text.contains("HasKey") || text.contains(NAMESPACE) {
        return None;
    }
    if !allow_nominals && (text.contains("ObjectOneOf") || text.contains("ObjectHasValue")) {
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
    let top = |node: &Node<'_>| {
        let mut read = Vec::new();
        atoms(node, &mut read);
        read.into_iter().any(|t| names.full(t).as_deref() == Some(TOP))
    };
    let key = |token: &str| names.full(token).unwrap_or_else(|| token.to_string());
    let property_key = |node: &Node<'_>| match node {
        Node::Atom(token) => Some(key(token)),
        Node::List("ObjectInverseOf", inner) => inner.first().and_then(Node::as_atom).map(key),
        Node::List(..) => None,
    };
    let oriented_property = |node: &Node<'_>| match node {
        Node::Atom(token) => Some((key(token), false)),
        Node::List("ObjectInverseOf", inner) => {
            inner.first().and_then(Node::as_atom).map(|t| (key(t), true))
        }
        Node::List(..) => None,
    };
    let mut rules: Vec<(usize, usize)> = Vec::new();
    let mut candidates: Vec<Vec<Candidate>> = Vec::new();
    // Properties asserted between individuals, and told inclusions
    // (members of the sub side, super property) to close them under.
    let mut asserted_properties: BTreeSet<String> = BTreeSet::new();
    let mut inclusions: Vec<(Vec<String>, String)> = Vec::new();
    // Role-hierarchy metadata for avoiding properties that can force a
    // self-loop `(a, a) in r` on an individual with an anonymous existential
    // successor (reflexive, symmetric+transitive, `ObjectHasSelf`, or a chain
    // containing an inverse/symmetric pair such as `p o p^- <= r`).
    let mut self_loop_properties: BTreeSet<String> = BTreeSet::new();
    let mut symmetric_properties: BTreeSet<String> = BTreeSet::new();
    let mut transitive_properties: BTreeSet<String> = BTreeSet::new();
    let mut inverse_pairs: BTreeSet<(String, String)> = BTreeSet::new();
    let mut unary_inclusions: Vec<(String, String)> = Vec::new();
    let mut oriented_chains: Vec<(Vec<(String, bool)>, String)> = Vec::new();
    let mut asserted_classes: BTreeSet<String> = BTreeSet::new();
    let mut individuals: BTreeMap<String, String> = BTreeMap::new();
    let end = loop {
        let token = parser.peek()?;
        if token == ")" { break token.as_ptr() as usize - base; }
        let Ok(node) = parser.parse() else { return None };
        let Node::List(kind, raw) = &node else { continue };
        let args = strip_annotations(raw);
        match *kind {
            "AnnotationAssertion" | "SubAnnotationPropertyOf" | "AnnotationPropertyDomain"
            | "AnnotationPropertyRange" | "Import" | "Annotation" => continue,
            "DLSafeRule" => {
                let start = kind.as_ptr() as usize - base;
                rules.push((start, axiom_end(text, start)?));
                let mut of_rule = Vec::new();
                for part in &args {
                    let Node::List(side, rule_atoms) = part else { return None };
                    for atom in rule_atoms {
                        let Node::List(atom_kind, terms) = atom else { return None };
                        let terms = strip_annotations(terms);
                        if *atom_kind == "ClassAtom" {
                            if let Some(cls_expr) = terms.first() {
                                collect_nominal_individuals(cls_expr, &key, &mut individuals);
                            }
                        }
                        if *atom_kind == "BuiltInAtom" {
                            // `terms[0]` is the built-in predicate IRI; skip
                            // glued literals (`"..."`, `^^dt`, `@lang`) and
                            // `Variable(...)`, collecting any bare IRI constant.
                            let mut i = 1;
                            while i < terms.len() {
                                if let Some((_, used)) = super::parse::glue_literal(&terms, i) {
                                    i += used;
                                    continue;
                                }
                                if let Some(tok) = terms[i].as_atom() {
                                    if !tok.starts_with(['"', '@'])
                                        && !tok.starts_with("^^")
                                        && (tok.starts_with('<') || tok.contains(':'))
                                    {
                                        if tok.starts_with("_:")
                                            || super::lenient::is_skolem_anon_iri(&key(tok))
                                        {
                                            return None;
                                        }
                                        record_named_individual(tok, &key, &mut individuals);
                                    }
                                }
                                i += 1;
                            }
                        } else {
                            let named = match *atom_kind {
                                "ClassAtom" | "DataPropertyAtom" => terms.get(1..2),
                                "ObjectPropertyAtom" => terms.get(1..),
                                "SameIndividualAtom" | "DifferentIndividualsAtom" => terms.get(..),
                                "DataRangeAtom" => None,
                                _ => return None,
                            };
                            for tok in named.into_iter().flatten().filter_map(|t| t.as_atom()) {
                                if tok.starts_with("_:")
                                    || super::lenient::is_skolem_anon_iri(&key(tok))
                                {
                                    return None;
                                }
                                record_named_individual(tok, &key, &mut individuals);
                            }
                        }
                        if *side != "Body" { continue; }
                        if *atom_kind == "ObjectPropertyAtom" {
                            let expression = *terms.first()?;
                            if let Some(key) = property_key(expression).filter(|_| !top(expression)) {
                                of_rule.push(Candidate { property: true, text: written(expression), key });
                            }
                        } else if *atom_kind == "ClassAtom" {
                            if let Some(token) = terms.first()?.as_atom() {
                                let key = key(token);
                                if key != THING {
                                    of_rule.push(Candidate { property: false, text: token.to_string(), key });
                                }
                            }
                        }
                    }
                }
                if of_rule.is_empty() { return None; }
                candidates.push(of_rule);
                continue;
            }
            "SubObjectPropertyOf" if args.len() == 2 && !top(args[0]) => {
                match args[0] {
                    Node::List("ObjectPropertyChain", members) => {
                        let sub: Vec<String> =
                            members.iter().filter_map(|m| property_key(m)).collect();
                        let oriented: Option<Vec<(String, bool)>> =
                            members.iter().map(|m| oriented_property(m)).collect();
                        if let Some(sup) = property_key(args[1]) {
                            inclusions.push((sub, sup.clone()));
                            if let Some(oriented) = oriented {
                                oriented_chains.push((oriented, sup));
                            }
                        }
                    }
                    single => {
                        if let (Some(sub), Some(sup)) = (property_key(single), property_key(args[1])) {
                            inclusions.push((vec![sub.clone()], sup.clone()));
                            unary_inclusions.push((sub, sup));
                        }
                    }
                }
                continue;
            }
            "SubObjectPropertyOf" if allow_nominals && args.len() == 2 && top(args[0]) => {
                if let Some(sup) = property_key(args[1]) {
                    asserted_properties.insert(sup.clone());
                    self_loop_properties.insert(sup);
                }
                continue;
            }
            "Declaration" => {}
            // The axiom; a `SameIndividualAtom` of a rule body is no obstacle.
            "SameIndividual" if !allow_nominals => return None,
            _ if !allow_nominals && top(&node) => return None,
            _ => {}
        }
        collect_has_self_properties(&node, &names, &mut self_loop_properties);
        if allow_nominals {
            collect_nominal_individuals(&node, &key, &mut individuals);
        }
        match *kind {
            "Declaration" => {
                if let Some(Node::List("NamedIndividual", name)) = args.first() {
                    if let Some(tok) = name.first().and_then(Node::as_atom) {
                        record_named_individual(tok, &key, &mut individuals);
                    }
                }
            }
            "ClassAssertion" => {
                if args.len() == 2 {
                    if let Some(tok) = args[1].as_atom() {
                        record_named_individual(tok, &key, &mut individuals);
                    }
                    asserted_classes.extend(args[0].as_atom().map(key));
                }
            }
            "ObjectPropertyAssertion" | "NegativeObjectPropertyAssertion" => {
                for tok in args.iter().skip(1).filter_map(|n| n.as_atom()) {
                    record_named_individual(tok, &key, &mut individuals);
                }
                if *kind == "ObjectPropertyAssertion" {
                    asserted_properties.extend(args.first().and_then(|n| property_key(n)));
                }
            }
            "ReflexiveObjectProperty" => {
                if let Some(p) = args.first().and_then(|n| property_key(n)) {
                    asserted_properties.insert(p.clone());
                    self_loop_properties.insert(p);
                }
            }
            "SymmetricObjectProperty" => {
                if let Some(p) = args.first().and_then(|n| property_key(n)) {
                    symmetric_properties.insert(p);
                }
            }
            "TransitiveObjectProperty" => {
                if let Some(p) = args.first().and_then(|n| property_key(n)) {
                    transitive_properties.insert(p);
                }
            }
            "EquivalentObjectProperties" | "InverseObjectProperties" => {
                let keys: Vec<String> = args.iter().filter_map(|n| property_key(n)).collect();
                for sup in &keys {
                    inclusions.push((keys.clone(), sup.clone()));
                    for sub in &keys {
                        if sub != sup {
                            unary_inclusions.push((sub.clone(), sup.clone()));
                        }
                    }
                }
                if *kind == "InverseObjectProperties" && keys.len() == 2 {
                    inverse_pairs.insert((keys[0].clone(), keys[1].clone()));
                    inverse_pairs.insert((keys[1].clone(), keys[0].clone()));
                }
            }
            "DataPropertyAssertion" | "NegativeDataPropertyAssertion" => {
                if let Some(tok) = args.get(1).and_then(|n| n.as_atom()) {
                    record_named_individual(tok, &key, &mut individuals);
                }
            }
            "DifferentIndividuals" | "SameIndividual" => {
                for tok in args.iter().filter_map(|n| n.as_atom()) {
                    record_named_individual(tok, &key, &mut individuals);
                }
            }
            _ => {}
        }
    };
    if rules.is_empty() { return None; }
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
    let class = format!("<{NAMESPACE}Unrelated>");
    let mut weak = String::with_capacity(text.len());
    let mut copied = 0;
    for (start, stop) in &rules {
        weak.push_str(&text[copied..*start]);
        copied = *stop;
    }
    weak.push_str(&text[copied..end]);
    let mut strong = weak.clone();
    weak.push_str(&text[end..]);
    if !individuals.is_empty() {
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
    }
    strong.push_str(&text[end..]);
    if std::env::var_os("KM_TIMING").is_some() {
        eprintln!(
            "KM_TIMING idle rules{}: {} rule(s) removed, {} individual(s) unrelated",
            if allow_nominals { " (sandwich)" } else { "" },
            rules.len(),
            individuals.len()
        );
    }
    Some((weak, strong))
}

#[cfg(test)]
mod tests {
    use super::{encode, encode_sandwich};

    fn ontology(axioms: &str) -> String {
        format!("Prefix(:=<http://e/>)\nOntology(<http://e/o>\n{axioms}\n)\n")
    }

    const RULE: &str = "DLSafeRule(Body(ClassAtom(:C Variable(:x)) ObjectPropertyAtom(ObjectInverseOf(:r) Variable(:x) :b)) \
                        Head(ObjectPropertyAtom(:s Variable(:x) Variable(:x))))";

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
}
