//! Exact source rewrite: DL-safe rules that cannot fire.
//!
//! Let O be an ontology, R its `DLSafeRule` axioms, and let every rule have
//! an `ObjectPropertyAtom(p s t)` in its body, with `p` not the top property.
//! The result S is O without R, plus, for a fresh class N,
//! `SubClassOf(N ObjectAllValuesFrom(p owl:Nothing))` for one such `p` per
//! rule and `ClassAssertion(N a)` for every individual a of O.
//!
//! A rule binds its variables to individuals of O. In a model of S each of
//! them is in N and has no `p`-successor, so every rule body is false: a
//! model of S is a model of O. So when S is consistent, O is consistent.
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
//! before. A source with an object property assertion or `SameIndividual`
//! is left alone for that reason. `KM_NO_IDLE_RULES` disables the rewrite.

use std::collections::BTreeSet;

use super::closed_enumerations::{atoms, axiom_end};
use super::free_datatypes::Names;
use super::parse::strip_annotations;
use super::sexpr::{Node, Parser};

/// Namespace of the fresh class. A source that mentions it is left as is.
pub const NAMESPACE: &str = "urn:km:internal:idle-rules#";

const TOP: &str = "http://www.w3.org/2002/07/owl#topObjectProperty";

fn written(node: &Node<'_>) -> String {
    match node {
        Node::Atom(token) => token.to_string(),
        Node::List(head, args) => format!("{head}({})", args.iter().map(written).collect::<Vec<_>>().join(" ")),
    }
}

/// The source without its rules and with every individual in the fresh
/// class, or `None`.
pub fn encode(text: &str) -> Option<String> {
    if std::env::var_os("KM_NO_IDLE_RULES").is_some() || !text.contains("DLSafeRule") {
        return None;
    }
    if ["ObjectOneOf", "ObjectHasValue", "HasKey", "ObjectPropertyAssertion", "SameIndividual", NAMESPACE]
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
    let mut rules: Vec<(usize, usize)> = Vec::new();
    let mut properties: BTreeSet<String> = BTreeSet::new();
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
                let mut property = None;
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
                        if *atom_kind == "ObjectPropertyAtom" && *side == "Body" && property.is_none() {
                            let expression = *terms.first()?;
                            if !top(expression) { property = Some(written(expression)); }
                        }
                    }
                }
                properties.insert(property?);
                continue;
            }
            "SubObjectPropertyOf" if args.len() == 2 && !top(args[0]) => continue,
            "Declaration" => {}
            _ if top(&node) => return None,
            _ => {}
        }
        match *kind {
            "Declaration" => {
                if let Some(Node::List("NamedIndividual", name)) = args.first() {
                    individuals.extend(name.first().and_then(Node::as_atom));
                }
            }
            "ClassAssertion" => individuals.extend(args.last().and_then(|n| n.as_atom())),
            "DataPropertyAssertion" | "NegativeDataPropertyAssertion" => {
                individuals.extend(args.get(1).and_then(|n| n.as_atom()));
            }
            "DifferentIndividuals" => individuals.extend(args.iter().filter_map(|n| n.as_atom())),
            _ => {}
        }
    };
    if rules.is_empty() { return None; }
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
            "ObjectPropertyAssertion(:r :a :b)",
            "SubClassOf(:C ObjectHasValue(:r :a))",
            "SubClassOf(:C ObjectSomeValuesFrom(owl:topObjectProperty :D))",
            "SubObjectPropertyOf(owl:topObjectProperty :r)",
            "DLSafeRule(Body(ClassAtom(:C Variable(:x))) Head(ClassAtom(:D Variable(:x))))",
            "DLSafeRule(Body(ObjectPropertyAtom(owl:topObjectProperty Variable(:x) Variable(:y))) Head(ClassAtom(:D Variable(:x))))",
        ] {
            assert!(encode(&ontology(&format!("{RULE}\n{other}"))).is_none(), "{other}");
        }
        assert!(encode(&ontology("SubClassOf(:C :D)")).is_none());
    }
}
