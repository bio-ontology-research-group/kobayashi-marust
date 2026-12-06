//! Exact source rewrite: axioms about data properties that no axiom uses.
//!
//! A data property is idle when, outside annotations and declarations, it
//! occurs only in `DataPropertyRange`, `DataPropertyDomain`,
//! `FunctionalDataProperty`, a binary `DisjointDataProperties`, as the
//! sub-property of a `SubDataPropertyOf`, as the super-property of one whose
//! sub-property is idle, or in an `EquivalentDataProperties` of idle
//! properties. These axioms are removed. The remaining ontology is a subset
//! of the source, and each of its models becomes a model of the source by
//! giving every idle property no value at all, which satisfies each removed
//! axiom and changes no class extension. So the class hierarchy, the
//! unsatisfiable classes and consistency are the same.
//!
//! Without this, a data range that the tableau has no exact reading for (a
//! union with an enumeration, say) keeps an ontology away from it although no
//! individual can ever have a value. `KM_NO_IDLE_DATA_PROPERTIES` disables it.

use std::collections::{BTreeMap, BTreeSet};

use super::free_datatypes::Names;
use super::parse::strip_annotations;
use super::sexpr::{tokens, Node, Parser};

const TOP: &str = "http://www.w3.org/2002/07/owl#topDataProperty";
const BOTTOM: &str = "http://www.w3.org/2002/07/owl#bottomDataProperty";

fn atoms<'a>(node: &Node<'a>, out: &mut Vec<&'a str>) {
    match node {
        Node::Atom(token) => out.push(token),
        Node::List("Annotation", _) => {}
        Node::List(_, args) => for arg in args { atoms(arg, out); },
    }
}

/// The source without the axioms of idle data properties, or `None`.
pub fn encode(text: &str) -> Option<String> {
    if std::env::var_os("KM_NO_IDLE_DATA_PROPERTIES").is_some() || !text.contains("DataProperty") {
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
    // Candidate axioms: (start, kind, properties).
    let mut axioms: Vec<(usize, &str, Vec<String>)> = Vec::new();
    let mut killed: BTreeSet<String> = BTreeSet::from([TOP.to_string(), BOTTOM.to_string()]);
    loop {
        match parser.peek() {
            None => return None,
            Some(")") => break,
            Some(_) => {
                let Ok(node) = parser.parse() else { return None };
                let Node::List(kind, raw) = &node else { continue };
                let args = strip_annotations(raw);
                let name = |i: usize| args.get(i).and_then(|n| n.as_atom()).and_then(|t| names.full(t));
                let start = kind.as_ptr() as usize - base;
                match *kind {
                    "Declaration" | "AnnotationAssertion" | "SubAnnotationPropertyOf" | "AnnotationPropertyDomain"
                    | "AnnotationPropertyRange" | "Import" | "Annotation" => continue,
                    "DataPropertyRange" | "DataPropertyDomain" | "FunctionalDataProperty" => {
                        if let Some(p) = name(0) {
                            axioms.push((start, kind, vec![p]));
                            // A domain mentions classes only; a range no property.
                            continue;
                        }
                    }
                    "SubDataPropertyOf" | "EquivalentDataProperties" | "DisjointDataProperties" => {
                        let members: Option<Vec<String>> = (0..args.len()).map(name).collect();
                        if let Some(members) = members {
                            if *kind != "DisjointDataProperties" || members.len() == 2 {
                                axioms.push((start, kind, members));
                                continue;
                            }
                        }
                    }
                    _ => {}
                }
                // Every name in any other axiom is in use.
                let mut used = Vec::new();
                atoms(&node, &mut used);
                killed.extend(used.into_iter().filter_map(|t| names.full(t)));
            }
        }
    }
    if axioms.is_empty() { return None; }
    loop {
        let mut changed = false;
        for (_, kind, members) in &axioms {
            match *kind {
                "SubDataPropertyOf" if members.len() == 2 => {
                    if killed.contains(&members[0]) && killed.insert(members[1].clone()) { changed = true; }
                }
                "SubDataPropertyOf" => for m in members { changed |= killed.insert(m.clone()); },
                "EquivalentDataProperties" => {
                    if members.iter().any(|m| killed.contains(m)) {
                        for m in members { changed |= killed.insert(m.clone()); }
                    }
                }
                _ => {}
            }
        }
        if !changed { break; }
    }
    let mut spans: BTreeMap<usize, usize> = BTreeMap::new();
    for (start, kind, members) in &axioms {
        let removable = match *kind {
            "DisjointDataProperties" => members.iter().any(|m| !killed.contains(m)),
            "SubDataPropertyOf" => !killed.contains(&members[0]),
            _ => members.iter().all(|m| !killed.contains(m)),
        };
        if !removable { continue; }
        let mut depth = 0usize;
        for token in tokens(&text[start + kind.len()..]) {
            match token {
                "(" => depth += 1,
                ")" => {
                    depth = depth.checked_sub(1)?;
                    if depth == 0 { spans.insert(*start, token.as_ptr() as usize - base + 1); break; }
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
    out.push_str(&text[copied..]);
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
    const LITERAL: &str = "http://www.w3.org/2000/01/rdf-schema#Literal";
    if std::env::var_os("KM_NO_IDLE_DATA_PROPERTIES").is_some() || !text.contains("DataPropertyAssertion") {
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
                    "Declaration" | "AnnotationAssertion" | "SubAnnotationPropertyOf" | "AnnotationPropertyDomain"
                    | "AnnotationPropertyRange" | "Import" | "Annotation" => continue,
                    "DataPropertyAssertion" => {
                        if let (Some(p), Some(property), Some(individual)) =
                            (name(0), args.first().and_then(|n| n.as_atom()), args.get(1).and_then(|n| n.as_atom()))
                        {
                            if let Some((literal, used)) = super::parse::glue_literal(&args, 2) {
                                let string = literal.rfind('"').is_some_and(|close| {
                                    let rest = &literal[close + 1..];
                                    rest.is_empty()
                                        || (rest.len() > 1 && rest.starts_with('@')
                                            && rest[1..].chars().all(|c| c.is_ascii_alphanumeric() || c == '-'))
                                        || rest.strip_prefix("^^").and_then(|d| names.full(d)).is_some_and(|d| matches!(d.as_str(),
                                            "http://www.w3.org/2001/XMLSchema#string" | "http://www.w3.org/2001/XMLSchema#anyURI"))
                                });
                                if string && args.len() == 2 + used && raw.len() == args.len() {
                                    assertions.push((kind.as_ptr() as usize - base, p,
                                        format!("ClassAssertion(DataSomeValuesFrom({property} <{LITERAL}>) {individual})")));
                                }
                                continue;
                            }
                        }
                    }
                    "DataPropertyDomain" => if name(0).is_some() {
                        for arg in &args[1..] { walk(arg, &names, &mut killed); }
                        continue;
                    },
                    "DataPropertyRange" => if name(0).is_some()
                        && args.len() == 2 && args[1].as_atom().and_then(|t| names.full(t)).as_deref() == Some(LITERAL) {
                        continue;
                    },
                    "SubDataPropertyOf" | "EquivalentDataProperties" => {
                        let members: Option<Vec<String>> = (0..args.len()).map(name).collect();
                        if let Some(mut members) = members {
                            if *kind == "SubDataPropertyOf" && members.len() == 2 && members[1] == TOP { members.pop(); }
                            linked.push(members);
                            continue;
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
        ] {
            assert!(rewritten(source).is_none(), "{source}");
        }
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
}
