//! Exact source rewrite: an enumerated class that nothing else refers to.
//!
//! `EquivalentClasses(X ObjectOneOf(a1 ... an))` is closed when, outside
//! annotations and declarations, the class X occurs otherwise only as the
//! whole subclass of `SubClassOf(X E)` and in `ClassAssertion(X ai)`, and the
//! individuals a1 ... an occur otherwise only in such an assertion and in
//! `DifferentIndividuals` among themselves. The axiom is replaced by
//! `ClassAssertion(X a1) ... ClassAssertion(X an)`.
//!
//! An extra individual b may also be in X: one that a second enumeration of
//! X lists beside all of a1 ... an, or that `ClassAssertion(X b)` names. It
//! must occur nowhere else, and in no `DifferentIndividuals`. The source
//! makes b equal to one of a1 ... an; in the argument below b is given the
//! name of a1's element, which no axiom forbids.
//!
//! A member or an extra individual may also be asserted to be in a told
//! super class of X (`SubClassOf` axioms between class names) or in
//! `owl:Thing`: every element of X is in that class, so the assertion holds
//! for whichever element of X the individual names.
//!
//! The source entails the result. A model of the result becomes a model of
//! the source by shrinking X to the elements named a1 ... an: X is the
//! subclass wherever it occurs, so every axiom still holds, and no other
//! class expression reads X, so no other class changes its extension. An
//! element of X outside a class D can first be given the name a1: a1 has no
//! other axiom than the ones above, and if the element is one of the other ai
//! already, no renaming is needed. So the class hierarchy, the unsatisfiable
//! classes and consistency are the same.
//!
//! When the result has no nominal, no top object property, no key and no
//! rule left, a `DifferentIndividuals` among the members of one closed
//! enumeration is removed too: such an ontology is closed under disjoint
//! unions, and in two copies of a model two members that name one element
//! can name its two copies.
//!
//! Without this, three enumerated annotation value classes (IAO curation
//! status and the like) keep a large ontology away from the saturation
//! passes, which have no exact reading for nominals.
//! `KM_NO_CLOSED_ENUMERATIONS` disables it.

use std::collections::{BTreeMap, BTreeSet};

use super::free_datatypes::Names;
use super::parse::strip_annotations;
use super::sexpr::{tokens, Node, Parser};

const BUILTIN: &str = "http://www.w3.org/2002/07/owl#";
const THING: &str = "http://www.w3.org/2002/07/owl#Thing";

pub(super) fn atoms<'a>(node: &Node<'a>, out: &mut Vec<&'a str>) {
    match node {
        Node::Atom(token) => out.push(token),
        Node::List("Annotation", _) => {}
        Node::List(_, args) => for arg in args { atoms(arg, out); },
    }
}

fn count_one_of(node: &Node<'_>) -> usize {
    match node {
        Node::Atom(_) | Node::List("Annotation", _) => 0,
        Node::List(head, args) => {
            usize::from(*head == "ObjectOneOf") + args.iter().map(count_one_of).sum::<usize>()
        }
    }
}

/// The end of the axiom whose keyword starts at `start`.
pub(super) fn axiom_end(text: &str, start: usize) -> Option<usize> {
    let base = text.as_ptr() as usize;
    let mut depth = 0usize;
    for token in tokens(&text[start..]) {
        match token {
            "(" => depth += 1,
            ")" => {
                depth = depth.checked_sub(1)?;
                if depth == 0 { return Some(token.as_ptr() as usize - base + 1); }
            }
            _ => {}
        }
    }
    None
}

/// An enumeration axiom: where it starts, the class, the individuals (full
/// IRIs), and its replacement.
struct Enumeration {
    start: usize,
    class: String,
    members: Vec<String>,
    assertions: String,
}

/// Result of [`encode_tracked`]: the rewritten source together with metadata
/// about the replaced closed enumerations.
pub struct ClosedEnumerationsEncoded {
    pub text: String,
    /// For each closed-enumeration class full IRI replaced by `encode_tracked`,
    /// its direct told named superclass full IRIs (`SubClassOf(X P)` where `P`
    /// is a named class atom other than `owl:Thing`).
    pub closed_told_supers: BTreeMap<String, Vec<String>>,
    /// `true` iff no `ObjectOneOf` remains anywhere in `text`.
    pub all_enumerations_closed: bool,
}

/// The source with each closed enumeration replaced by its class assertions,
/// or `None`.
pub fn encode(text: &str) -> Option<String> {
    encode_tracked(text).map(|encoded| encoded.text)
}

/// [`encode`], also returning the replaced closed-enumeration classes with
/// their direct told named superclasses and whether any `ObjectOneOf` remains.
pub fn encode_tracked(text: &str) -> Option<ClosedEnumerationsEncoded> {
    if std::env::var_os("KM_NO_CLOSED_ENUMERATIONS").is_some() || !text.contains("ObjectOneOf") {
        return None;
    }
    let mut parser = Parser::new(text);
    let names = Names::parse(&mut parser)?;
    if parser.next_tok() != Some("Ontology") || parser.next_tok() != Some("(") {
        return None;
    }
    let base = text.as_ptr() as usize;
    let mut enumerations: Vec<Enumeration> = Vec::new();
    // (class, individual) of each `ClassAssertion` of a named class.
    let mut assertions: Vec<(String, String)> = Vec::new();
    let mut asserted: Vec<(&str, &str)> = Vec::new();
    let mut different: Vec<(usize, Vec<String>)> = Vec::new();
    // `SubClassOf(A B)` between class names: the told super classes.
    let mut told: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut told_pairs: Vec<(&str, &str)> = Vec::new();
    // Names some other axiom reads; a class or individual here is not closed.
    // The loop keeps the tokens as written; they are expanded once below.
    let mut used: BTreeSet<String> = BTreeSet::new();
    let mut read: Vec<&str> = Vec::new();
    let mut total_one_of = 0usize;
    loop {
        match parser.peek() {
            None => return None,
            Some(")") => break,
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
                let name = |n: &Node<'_>| {
                    n.as_atom()
                        .filter(|t| !t.starts_with("_:"))
                        .and_then(|t| names.full(t))
                };
                match *kind {
                    // DL-safe rules, keys, and unresolved imports can infer new
                    // assertions on enumerated members without mentioning them
                    // syntactically (e.g., an empty-body rule over all named
                    // individuals entails `X <= D` from `X == {a}`), so never
                    // relax enumerations when any of these is present.
                    "Import" | "DLSafeRule" | "HasKey" => return None,
                    "Declaration" | "AnnotationAssertion" | "SubAnnotationPropertyOf" | "AnnotationPropertyDomain"
                    | "AnnotationPropertyRange" | "Annotation" => continue,
                    _ => {
                        total_one_of += count_one_of(&node);
                    }
                }
                match *kind {
                    "EquivalentClasses" if args.len() == 2 => {
                        let (class, list) = match (args[0], args[1]) {
                            (class, Node::List("ObjectOneOf", list)) | (Node::List("ObjectOneOf", list), class) => {
                                (name(class), Some(list))
                            }
                            _ => (None, None),
                        };
                        let members: Option<Vec<String>> = list.and_then(|list| list.iter().map(name).collect());
                        if let (Some(class), Some(members), Some(list)) = (class, members, list) {
                            let written = args.iter().find_map(|n| n.as_atom())?;
                            let assertions = list
                                .iter()
                                .filter_map(Node::as_atom)
                                .map(|member| format!("ClassAssertion({written} {member})"))
                                .collect::<Vec<_>>()
                                .join("\n");
                            enumerations.push(Enumeration {
                                start: kind.as_ptr() as usize - base,
                                class,
                                members,
                                assertions,
                            });
                            continue;
                        }
                    }
                    "SubClassOf" if args.len() == 2 && args[0].as_atom().is_some() => {
                        if let (Some(sub), Some(sup)) = (args[0].as_atom(), args[1].as_atom()) {
                            told_pairs.push((sub, sup));
                        }
                        atoms(args[1], &mut read);
                        continue;
                    }
                    "ClassAssertion" if args.len() == 2 => {
                        if let (Some(class), Some(individual)) = (args[0].as_atom(), args[1].as_atom()) {
                            asserted.push((class, individual));
                            continue;
                        }
                    }
                    "DifferentIndividuals" => {
                        let members: Option<Vec<String>> = args.iter().map(|n| name(n)).collect();
                        if let Some(members) = members {
                            different.push((kind.as_ptr() as usize - base, members));
                            continue;
                        }
                    }
                    _ => {}
                }
                atoms(&node, &mut read);
            }
        }
    }
    if enumerations.is_empty() { return None; }
    for (class, individual) in asserted {
        match (names.full(class), names.full(individual)) {
            (Some(class), Some(individual)) => assertions.push((class, individual)),
            _ => read.extend([class, individual]),
        }
    }
    for (sub, sup) in told_pairs {
        if let (Some(sub), Some(sup)) = (names.full(sub), names.full(sup)) {
            told.entry(sub).or_default().push(sup);
        }
    }
    read.sort_unstable();
    read.dedup();
    used.extend(read.into_iter().filter_map(|t| names.full(t)));
    // Per class: its enumerations. The one with the fewest members is the
    // core; the others must contain it. An individual outside the core that
    // such a larger enumeration lists, or that is asserted to be in the
    // class, is an extra: the source makes it equal to a core member.
    let mut by_class: BTreeMap<&str, Vec<&Enumeration>> = BTreeMap::new();
    for e in &enumerations {
        by_class.entry(e.class.as_str()).or_default().push(e);
    }
    // The classes whose enumerations list an individual.
    let mut listed_by: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    for e in &enumerations {
        for m in &e.members {
            listed_by.entry(m.as_str()).or_default().insert(e.class.as_str());
        }
    }
    let mut assertions_by_ind: crate::fxhash::FxHashMap<&str, Vec<&str>> =
        crate::fxhash::FxHashMap::default();
    for (class, ind) in &assertions {
        assertions_by_ind
            .entry(ind.as_str())
            .or_default()
            .push(class.as_str());
    }
    let mut spans: BTreeMap<usize, (usize, &str)> = BTreeMap::new();
    let mut inequalities: Vec<usize> = Vec::new();
    let mut closed_told_supers: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (class, group_of_class) in &by_class {
        let Some(core) = group_of_class.iter().min_by_key(|e| e.members.len()) else { continue };
        let core_set: crate::fxhash::FxHashSet<&str> =
            core.members.iter().map(String::as_str).collect();
        let member = |individual: &String| core_set.contains(individual.as_str());
        let mut extras: BTreeSet<&String> = BTreeSet::new();
        for e in group_of_class {
            extras.extend(e.members.iter().filter(|m| !member(m)));
        }
        extras.extend(assertions.iter().filter(|(c, i)| c == class && !member(i)).map(|(_, i)| i));
        // The told super classes of the class, itself included.
        let mut supers: BTreeSet<&str> = BTreeSet::from([*class, THING]);
        let mut pending = vec![*class];
        while let Some(sub) = pending.pop() {
            for sup in told.get(sub).into_iter().flatten() {
                if supers.insert(sup.as_str()) { pending.push(sup.as_str()); }
            }
        }
        let own = |individual: &String| {
            !used.contains(individual)
                && listed_by.get(individual.as_str()).is_none_or(|classes| classes.len() == 1 && classes.contains(class))
                && assertions_by_ind
                    .get(individual.as_str())
                    .is_none_or(|cs| cs.iter().all(|c| supers.contains(c)))
        };
        let all_contain_core = group_of_class.iter().all(|e| {
            if std::ptr::eq(*e, *core) {
                return true;
            }
            let e_set: crate::fxhash::FxHashSet<&str> =
                e.members.iter().map(String::as_str).collect();
            core.members.iter().all(|m| e_set.contains(m.as_str()))
        });
        let closed = !class.starts_with(BUILTIN)
            && !used.contains(*class)
            && all_contain_core
            && core.members.iter().all(own)
            && extras.iter().all(|extra| own(extra))
            && different.iter().all(|(_, group)| {
                !group.iter().any(|i| extras.contains(i)) && (!group.iter().any(member) || group.iter().all(member))
            });
        if !closed { continue; }
        let direct_supers: Vec<String> = told
            .get(*class)
            .into_iter()
            .flatten()
            .filter(|sup| sup.as_str() != THING)
            .cloned()
            .collect();
        closed_told_supers.insert((*class).to_string(), direct_supers);
        for e in group_of_class {
            spans.insert(e.start, (axiom_end(text, e.start)?, e.assertions.as_str()));
        }
        for (start, group) in &different {
            let distinct = group.iter().collect::<BTreeSet<_>>().len() == group.len();
            if distinct && group.iter().all(member) {
                inequalities.push(*start);
            }
        }
    }
    if spans.is_empty() { return None; }
    let replaced = spans.len();
    let all_enumerations_closed = total_one_of == replaced;
    if all_enumerations_closed
        && !["ObjectHasValue", "topObjectProperty", "HasKey", "DLSafeRule"].iter().any(|word| text.contains(word))
    {
        for start in inequalities {
            spans.insert(start, (axiom_end(text, start)?, ""));
        }
    }
    let mut out = String::with_capacity(text.len());
    let mut copied = 0;
    for (start, (end, assertions)) in &spans {
        out.push_str(&text[copied..*start]);
        out.push_str(assertions);
        copied = *end;
    }
    out.push_str(&text[copied..]);
    if std::env::var_os("KM_TIMING").is_some() {
        eprintln!("KM_TIMING closed enumerations: {replaced} axiom(s) replaced by class assertions");
    }
    Some(ClosedEnumerationsEncoded {
        text: out,
        closed_told_supers,
        all_enumerations_closed,
    })
}

#[cfg(test)]
mod tests {
    use super::encode;

    fn ontology(axioms: &str) -> String {
        format!("Prefix(:=<http://e/>)\nOntology(<http://e/o>\n{axioms}\n)\n")
    }

    #[test]
    fn closed_enumeration_becomes_assertions() {
        let out = encode(&ontology(
            "SubClassOf(:X :P)\nEquivalentClasses(:X ObjectOneOf(:a :b))\nClassAssertion(:X :a)\n\
             DifferentIndividuals(:a :b)\nSubClassOf(:C ObjectSomeValuesFrom(:r :D))",
        ))
        .unwrap();
        assert!(!out.contains("ObjectOneOf"));
        assert!(out.contains("ClassAssertion(:X :a)\nClassAssertion(:X :b)"));
        assert!(!out.contains("DifferentIndividuals"));
        let kept = encode(&ontology(
            "EquivalentClasses(:X ObjectOneOf(:a :b))\nDifferentIndividuals(:a :b)\n\
             SubClassOf(:C ObjectHasValue(:r :c))",
        ))
        .unwrap();
        assert!(kept.contains("DifferentIndividuals(:a :b)") && !kept.contains("ObjectOneOf"));
    }

    #[test]
    fn extra_members_go_with_the_enumeration() {
        // A second, larger enumeration of the class and an asserted member
        // outside the first: both name an element the first one lists.
        let out = encode(&ontology(
            "EquivalentClasses(:X ObjectOneOf(:a :b))\nEquivalentClasses(:X ObjectOneOf(:a :b :c))\n\
             ClassAssertion(:X :d)\nDifferentIndividuals(:a :b)\nSubClassOf(:C ObjectHasValue(:r :e))",
        ))
        .unwrap();
        assert!(!out.contains("ObjectOneOf"));
        for member in [":a", ":b", ":c", ":d"] {
            assert!(out.contains(&format!("ClassAssertion(:X {member})")), "{member}");
        }
        assert!(out.contains("DifferentIndividuals(:a :b)"));
    }

    #[test]
    fn members_may_be_asserted_into_told_super_classes() {
        let out = encode(&ontology(
            "SubClassOf(:X :P)\nSubClassOf(:P :Q)\nEquivalentClasses(:X ObjectOneOf(:a :b))\n\
             ClassAssertion(:Q :a)\nClassAssertion(:P :b)\nClassAssertion(:X :c)\nClassAssertion(:Q :c)\n\
             ClassAssertion(<http://www.w3.org/2002/07/owl#Thing> :b)",
        ))
        .unwrap();
        assert!(!out.contains("ObjectOneOf") && out.contains("ClassAssertion(:Q :a)"));
        assert!(encode(&ontology(
            "SubClassOf(:X :P)\nSubClassOf(:R :P)\nEquivalentClasses(:X ObjectOneOf(:a :b))\nClassAssertion(:R :a)",
        ))
        .is_none());
    }

    #[test]
    fn enumeration_in_use_is_kept() {
        for other in [
            "SubClassOf(:C ObjectSomeValuesFrom(:r :X))",
            "SubClassOf(:C :X)",
            "ObjectPropertyAssertion(:r :a :c)",
            "ClassAssertion(:D :a)",
            "ClassAssertion(:X :c)\nDifferentIndividuals(:c :d)",
            "ClassAssertion(:X :c)\nClassAssertion(:D :c)",
            "DifferentIndividuals(:a :c)",
            "EquivalentClasses(:X ObjectOneOf(:c))",
            "EquivalentClasses(:Y ObjectOneOf(:a :c))",
            "SubClassOf(:X ObjectHasValue(:r :b))",
            "ObjectPropertyRange(:r :X)",
        ] {
            let text = ontology(&format!("EquivalentClasses(:X ObjectOneOf(:a :b))\n{other}"));
            assert!(encode(&text).is_none(), "{other}");
        }
        assert!(encode(&ontology("EquivalentClasses(owl:Thing ObjectOneOf(:a))")).is_none());
    }

    #[test]
    fn enumeration_is_kept_beside_rules_keys_or_imports() {
        for extra in [
            "DLSafeRule(Body() Head(ClassAtom(:D Variable(:x))))",
            "SubClassOf(:X :P)\nDLSafeRule(Body(ClassAtom(:P Variable(:x))) Head(ClassAtom(:D Variable(:x))))",
            "HasKey(:P (:r) ())",
            "Import(<http://e/other>)",
        ] {
            let text = ontology(&format!("EquivalentClasses(:X ObjectOneOf(:a))\n{extra}"));
            assert!(encode(&text).is_none(), "must keep enumeration beside {extra}");
        }
    }
}
