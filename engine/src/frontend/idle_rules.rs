//! Exact source rewrite: DL-safe rules that cannot fire.
//!
//! Let O be an ontology, R its `DLSafeRule` axioms, and let every rule have
//! an `ObjectPropertyAtom(p s t)` in its body, with `p` not the top property.
//! or a `ClassAtom(C t)` with a class name `C` other than `owl:Thing`.
//! The result S is O without R, plus, for a fresh class N, per rule one of
//! `SubClassOf(N ObjectAllValuesFrom(p owl:Nothing))` for such a `p` or
//! `SubClassOf(N ObjectComplementOf(C))` for such a `C`, and
//! `ClassAssertion(N a)` for every individual a of O.
//!
//! A rule binds its variables to individuals of O. In a model of S each of
//! them is in N, has no `p`-successor and is not in `C`, so every rule body
//! is false: a model of S is a model of O. So when S is consistent, O is
//! consistent. Which atom is taken per rule only decides how often S is
//! consistent: an atom is preferred whose property is not asserted between
//! individuals (nor a told super property of one that is), then one whose
//! class no individual is asserted to be in.
//!
//! O has neither a nominal nor a key, and the top property only as the super
//! property of an inclusion. Its axioms without an individual are then
//! closed under disjoint unions, and the class hierarchy of a consistent O
//! is theirs: a model of them with an element in C and not in D, next to a
//! model of S that interprets all individuals, is a model of O. The same
//! holds for S, whose axioms without an individual are those of O and the
//! ones for N, which hold when N is empty. So a consistent S has the class
//! hierarchy and the unsatisfiable classes of O, once N is left out.
//!
//! An inconsistent S says nothing about O: the caller then classifies O as
//! before. A source with `SameIndividual` is left alone for that reason.
//! `KM_NO_IDLE_RULES` disables the rewrite.

use std::collections::BTreeSet;

use super::closed_enumerations::{atoms, axiom_end};
use super::free_datatypes::Names;
use super::parse::strip_annotations;
use super::sexpr::{Node, Parser};

/// Namespace of the fresh class. A source that mentions it is left as is.
pub const NAMESPACE: &str = "urn:km:internal:idle-rules#";

const TOP: &str = "http://www.w3.org/2002/07/owl#topObjectProperty";
const THING: &str = "http://www.w3.org/2002/07/owl#Thing";

/// A body atom that S can make false for every individual.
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

/// The source without its rules and with every individual in the fresh
/// class, or `None`.
pub fn encode(text: &str) -> Option<String> {
    encode_with(text, false)
}

/// [`encode`], taking per rule a class atom before a property atom when
/// `prefer_classes` is set.
pub fn encode_with(text: &str, prefer_classes: bool) -> Option<String> {
    if std::env::var_os("KM_NO_IDLE_RULES").is_some() || !text.contains("DLSafeRule") {
        return None;
    }
    if ["ObjectOneOf", "ObjectHasValue", "HasKey", NAMESPACE]
        .iter()
        .any(|word| text.contains(word))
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
    let mut rules: Vec<(usize, usize)> = Vec::new();
    let mut candidates: Vec<Vec<Candidate>> = Vec::new();
    // Properties asserted between individuals, and told inclusions
    // (members of the sub side, super property) to close them under.
    let mut asserted_properties: BTreeSet<String> = BTreeSet::new();
    let mut inclusions: Vec<(Vec<String>, String)> = Vec::new();
    let mut asserted_classes: BTreeSet<String> = BTreeSet::new();
    let mut individuals: BTreeSet<&str> = BTreeSet::new();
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
                        let named = match *atom_kind {
                            "ClassAtom" | "DataPropertyAtom" => terms.get(1..2),
                            "ObjectPropertyAtom" => terms.get(1..),
                            "SameIndividualAtom" | "DifferentIndividualsAtom" => terms.get(..),
                            "DataRangeAtom" | "BuiltInAtom" => None,
                            _ => return None,
                        };
                        individuals.extend(named.into_iter().flatten().filter_map(|t| t.as_atom()));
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
                let sub: Vec<String> = match args[0] {
                    Node::List("ObjectPropertyChain", members) => members.iter().filter_map(|m| property_key(m)).collect(),
                    single => property_key(single).into_iter().collect(),
                };
                if let Some(sup) = property_key(args[1]) { inclusions.push((sub, sup)); }
                continue;
            }
            "Declaration" => {}
            // The axiom; a `SameIndividualAtom` of a rule body is no obstacle.
            "SameIndividual" => return None,
            _ if top(&node) => return None,
            _ => {}
        }
        match *kind {
            "Declaration" => {
                if let Some(Node::List("NamedIndividual", name)) = args.first() {
                    individuals.extend(name.first().and_then(Node::as_atom));
                }
            }
            "ClassAssertion" => {
                individuals.extend(args.last().and_then(|n| n.as_atom()));
                asserted_classes.extend(args.first().and_then(|n| n.as_atom()).map(key));
            }
            "ObjectPropertyAssertion" | "NegativeObjectPropertyAssertion" => {
                individuals.extend(args.iter().skip(1).filter_map(|n| n.as_atom()));
                if *kind == "ObjectPropertyAssertion" {
                    asserted_properties.extend(args.first().and_then(|n| property_key(n)));
                }
            }
            "EquivalentObjectProperties" | "InverseObjectProperties" => {
                let keys: Vec<String> = args.iter().filter_map(|n| property_key(n)).collect();
                for sup in &keys {
                    inclusions.push((keys.clone(), sup.clone()));
                }
            }
            "DataPropertyAssertion" | "NegativeDataPropertyAssertion" => {
                individuals.extend(args.get(1).and_then(|n| n.as_atom()));
            }
            "DifferentIndividuals" => individuals.extend(args.iter().filter_map(|n| n.as_atom())),
            _ => {}
        }
    };
    if rules.is_empty() { return None; }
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
        let free_property = || of_rule.iter().find(|c| c.property && !asserted_properties.contains(&c.key));
        let free_class = || of_rule.iter().find(|c| !c.property && !asserted_classes.contains(&c.key));
        let chosen = if prefer_classes { free_class().or_else(free_property) } else { free_property().or_else(free_class) }
            .unwrap_or(&of_rule[0]);
        if chosen.property { properties.insert(chosen.text.clone()); } else { classes.insert(chosen.text.clone()); }
    }
    let class = format!("<{NAMESPACE}Unrelated>");
    let mut out = String::with_capacity(text.len());
    let mut copied = 0;
    for (start, stop) in &rules {
        out.push_str(&text[copied..*start]);
        copied = *stop;
    }
    out.push_str(&text[copied..end]);
    if !individuals.is_empty() {
        out.push_str(&format!("\nDeclaration(Class({class}))\n"));
        for property in &properties {
            out.push_str(&format!("SubClassOf({class} ObjectAllValuesFrom({property} owl:Nothing))\n"));
        }
        for named in &classes {
            out.push_str(&format!("SubClassOf({class} ObjectComplementOf({named}))\n"));
        }
        for individual in &individuals {
            out.push_str(&format!("ClassAssertion({class} {individual})\n"));
        }
    }
    out.push_str(&text[end..]);
    if std::env::var_os("KM_TIMING").is_some() {
        eprintln!("KM_TIMING idle rules: {} rule(s) removed, {} individual(s) unrelated", rules.len(), individuals.len());
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::encode;

    fn ontology(axioms: &str) -> String {
        format!("Prefix(:=<http://e/>)\nOntology(<http://e/o>\n{axioms}\n)\n")
    }

    const RULE: &str = "DLSafeRule(Body(ClassAtom(:C Variable(:x)) ObjectPropertyAtom(ObjectInverseOf(:r) Variable(:x) :b)) \
                        Head(ObjectPropertyAtom(:s Variable(:x) Variable(:x))))";

    #[test]
    fn rules_are_removed_and_individuals_unrelated() {
        let out = encode(&ontology(&format!(
            "Declaration(NamedIndividual(:a))\nDeclaration(ObjectProperty(owl:topObjectProperty))\nSubObjectPropertyOf(:r owl:topObjectProperty)\n{RULE}\nClassAssertion(:C :c)"
        )))
        .unwrap();
        assert!(!out.contains("DLSafeRule"));
        let class = "<urn:km:internal:idle-rules#Unrelated>";
        assert!(out.contains(&format!("SubClassOf({class} ObjectAllValuesFrom(ObjectInverseOf(:r) owl:Nothing))")));
        for individual in [":a", ":b", ":c"] {
            assert!(out.contains(&format!("ClassAssertion({class} {individual})")), "{individual}");
        }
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
    fn an_asserted_property_is_not_the_one_made_empty() {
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
        assert!(out.contains(&format!("SubClassOf({class} ObjectAllValuesFrom(:u owl:Nothing))")));
        assert!(!out.contains("ObjectAllValuesFrom(:t owl:Nothing)"));
        assert!(!out.contains("ObjectAllValuesFrom(ObjectInverseOf(:r) owl:Nothing)"));
        // A rule with class atoms only.
        let out = encode(&ontology(
            "ClassAssertion(:E :a)\nDLSafeRule(Body(ClassAtom(:C Variable(:x))) Head(ClassAtom(:D Variable(:x))))",
        ))
        .unwrap();
        assert!(out.contains(&format!("SubClassOf({class} ObjectComplementOf(:C))")));
    }
}
