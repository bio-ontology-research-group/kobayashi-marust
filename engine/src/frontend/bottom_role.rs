//! Exact source rewrite for `owl:bottomObjectProperty`, `owl:bottomDataProperty`,
//! and every user property entailed to be empty via sub-property, equivalence,
//! or inverse axioms.
//!
//! In every OWL 2 interpretation, `(owl:bottomObjectProperty)^I = ∅` and
//! `(owl:bottomDataProperty)^I = ∅` (OWL 2 Direct Semantics, Table 4). Any
//! object property `r` with `r ⊑* owl:bottomObjectProperty` (through
//! `SubObjectPropertyOf`, `EquivalentObjectProperties`, `InverseObjectProperties`,
//! and `ObjectInverseOf`) likewise satisfies `r^I = (r⁻)^I = ∅`, and any data
//! property `p` with `p ⊑* owl:bottomDataProperty` (through `SubDataPropertyOf`
//! and `EquivalentDataProperties`) satisfies `p^I = ∅`.
//!
//! This pass runs after conformance checks (`roles.rs` §11.1 simple-role check,
//! `datatypes.rs` §11.2 checks), builtin alias canonicalization, datatype
//! definition expansion, `HasKey` rule compilation, and `universal_role`.
//! It keeps property-hierarchy axioms targeting bottom properties intact (so
//! `--properties` / `--data-properties` and chain-to-bottom constraints continue
//! to see them) while folding every assertion, negative assertion, reflexivity
//! axiom, vacuous axiom, class expression, and DL-safe rule atom over an empty
//! property to its exact OWL 2 meaning.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

use super::iri::{OWL_BOTTOM_DATA_PROPERTY_IRI, OWL_BOTTOM_OBJECT_PROPERTY_IRI};
use super::sexpr::{tokens, Node, Parser};

const THING: &str = "<http://www.w3.org/2002/07/owl#Thing>";
const NOTHING: &str = "<http://www.w3.org/2002/07/owl#Nothing>";

fn is_annotation_node(head: &str) -> bool {
    matches!(
        head,
        "Annotation"
            | "AnnotationAssertion"
            | "SubAnnotationPropertyOf"
            | "AnnotationPropertyDomain"
            | "AnnotationPropertyRange"
    )
}

fn logical_args<'n, 'a>(args: &'n [Node<'a>]) -> Vec<&'n Node<'a>> {
    args.iter()
        .filter(|arg| arg.head() != Some("Annotation"))
        .collect()
}

fn obj_role_token<'a>(node: &Node<'a>) -> Option<&'a str> {
    match node {
        Node::Atom(tok) => Some(*tok),
        Node::List("ObjectInverseOf", inner) => match inner.as_slice() {
            [Node::Atom(tok)] => Some(*tok),
            _ => None,
        },
        _ => None,
    }
}

struct Rewriter<'a> {
    text: &'a str,
    prefixes: Vec<(String, String)>,
    empty_obj: BTreeSet<String>,
    empty_data: BTreeSet<String>,
    edits: Vec<(usize, usize, Cow<'static, str>)>,
    declared_individuals: BTreeSet<&'a str>,
    dropped_individuals: BTreeSet<&'a str>,
}

impl<'a> Rewriter<'a> {
    fn resolve(&self, token: &str) -> Option<String> {
        super::fresh_iri::expand_token(token, &self.prefixes)
    }

    fn is_direct_bottom_obj(&self, node: &Node<'_>) -> bool {
        obj_role_token(node)
            .and_then(|t| self.resolve(t))
            .is_some_and(|iri| iri == OWL_BOTTOM_OBJECT_PROPERTY_IRI)
    }

    fn is_empty_obj(&self, node: &Node<'_>) -> bool {
        obj_role_token(node)
            .and_then(|t| self.resolve(t))
            .is_some_and(|iri| self.empty_obj.contains(&iri))
    }

    fn is_direct_bottom_data(&self, node: &Node<'_>) -> bool {
        node.as_atom()
            .and_then(|t| self.resolve(t))
            .is_some_and(|iri| iri == OWL_BOTTOM_DATA_PROPERTY_IRI)
    }

    fn is_empty_data(&self, node: &Node<'_>) -> bool {
        node.as_atom()
            .and_then(|t| self.resolve(t))
            .is_some_and(|iri| self.empty_data.contains(&iri))
    }

    fn offset(&self, token: &str) -> Result<usize, String> {
        let start = (token.as_ptr() as usize)
            .checked_sub(self.text.as_ptr() as usize)
            .ok_or("bottom-role rewrite: foreign token")?;
        if self.text.get(start..start + token.len()) != Some(token) {
            return Err("bottom-role rewrite: invalid token range".into());
        }
        Ok(start)
    }

    fn start(&self, node: &Node<'a>) -> Result<usize, String> {
        match node {
            Node::Atom(token) | Node::List(token, _) if !token.is_empty() => self.offset(token),
            _ => Err("bottom-role rewrite: anonymous list".into()),
        }
    }

    fn end(&self, node: &Node<'a>) -> Result<usize, String> {
        match node {
            Node::Atom(token) => Ok(self.offset(token)? + token.len()),
            Node::List(_, _) => Ok(self.close(node)? + 1),
        }
    }

    fn close(&self, node: &Node<'a>) -> Result<usize, String> {
        let Node::List(_, args) = node else {
            return Err("bottom-role rewrite: atom has no closing parenthesis".into());
        };
        let last = args.last().ok_or("bottom-role rewrite: empty list")?;
        let after = self.end(last)?;
        match tokens(&self.text[after..]).next() {
            Some(token) if token == ")" => self.offset(token),
            _ => Err("bottom-role rewrite: unbalanced list".into()),
        }
    }

    fn slice(&self, node: &Node<'a>) -> Result<&'a str, String> {
        let s = self.start(node)?;
        let e = self.end(node)?;
        Ok(&self.text[s..e])
    }

    fn delete(&mut self, node: &Node<'a>) -> Result<(), String> {
        self.replace_owned(node, String::new())
    }

    fn replace(&mut self, node: &Node<'a>, with: &'static str) -> Result<(), String> {
        let Node::List(head, _) = node else {
            return Err("bottom-role rewrite: replace expects a list".into());
        };
        let start = self.offset(head)?;
        let end = self.close(node)? + 1;
        self.edits.push((start, end, Cow::Borrowed(with)));
        Ok(())
    }

    fn replace_owned(&mut self, node: &Node<'a>, with: String) -> Result<(), String> {
        let Node::List(head, _) = node else {
            return Err("bottom-role rewrite: replace expects a list".into());
        };
        let start = self.offset(head)?;
        let end = self.close(node)? + 1;
        self.edits.push((start, end, Cow::Owned(with)));
        Ok(())
    }

    fn note_individual_atom(&mut self, ind: &'a str) {
        if !ind.starts_with('"')
            && !ind.starts_with("_:")
            && !self
                .resolve(ind)
                .is_some_and(|iri| super::lenient::is_tracked_skolem_anon_iri(&iri))
        {
            self.dropped_individuals.insert(ind);
        }
    }

    /// Collect named individuals occurring inside a class expression or rule
    /// subtree that is being folded away so `N_I(O)` never shrinks.
    fn collect_individuals(&mut self, node: &Node<'a>) {
        let Node::List(head, args) = node else {
            return;
        };
        match *head {
            "ObjectOneOf" => {
                for m in args {
                    if let Node::Atom(ind) = m {
                        self.note_individual_atom(ind);
                    }
                }
            }
            "ObjectHasValue" => {
                if let Some(Node::Atom(ind)) = args.get(1) {
                    self.note_individual_atom(ind);
                }
            }
            "ClassAtom" => {
                if let Some(ce) = args.first() {
                    self.collect_individuals(ce);
                }
                if let Some(Node::Atom(ind)) = args.get(1) {
                    self.note_individual_atom(ind);
                }
            }
            "ObjectPropertyAtom" => {
                for idx in [1, 2] {
                    if let Some(Node::Atom(ind)) = args.get(idx) {
                        self.note_individual_atom(ind);
                    }
                }
            }
            "SameIndividualAtom" | "DifferentIndividualsAtom" => {
                for idx in [0, 1] {
                    if let Some(Node::Atom(ind)) = args.get(idx) {
                        self.note_individual_atom(ind);
                    }
                }
            }
            "DataPropertyAtom" => {
                if let Some(Node::Atom(ind)) = args.get(1) {
                    self.note_individual_atom(ind);
                }
            }
            "Annotation" => {}
            _ => {
                for arg in args {
                    self.collect_individuals(arg);
                }
            }
        }
    }

    fn visit_class_expr(&mut self, node: &Node<'a>) -> Result<(), String> {
        let Node::List(head, args) = node else {
            return Ok(());
        };
        match *head {
            "ObjectSomeValuesFrom" if matches!(args.as_slice(), [role, _] if self.is_empty_obj(role)) => {
                self.collect_individuals(&args[1]);
                self.replace(node, NOTHING)?;
            }
            "ObjectAllValuesFrom" if matches!(args.as_slice(), [role, _] if self.is_empty_obj(role)) => {
                self.collect_individuals(&args[1]);
                self.replace(node, THING)?;
            }
            "ObjectHasValue" if matches!(args.as_slice(), [role, _] if self.is_empty_obj(role)) => {
                if let Node::Atom(ind) = args[1] {
                    self.note_individual_atom(ind);
                }
                self.replace(node, NOTHING)?;
            }
            "ObjectHasSelf" if matches!(args.as_slice(), [role] if self.is_empty_obj(role)) => {
                self.replace(node, NOTHING)?;
            }
            "ObjectMinCardinality" | "ObjectMaxCardinality" | "ObjectExactCardinality"
                if args.len() >= 2 && self.is_empty_obj(&args[1]) =>
            {
                let Some(n_tok) = args[0].as_atom() else {
                    return Ok(());
                };
                if !n_tok.bytes().all(|b| b.is_ascii_digit()) || n_tok.is_empty() {
                    return Ok(());
                }
                if let Some(filler) = args.get(2) {
                    self.collect_individuals(filler);
                }
                let is_zero = n_tok.bytes().all(|b| b == b'0');
                let replacement = match *head {
                    "ObjectMaxCardinality" => THING,
                    "ObjectMinCardinality" | "ObjectExactCardinality" => {
                        if is_zero { THING } else { NOTHING }
                    }
                    _ => unreachable!(),
                };
                self.replace(node, replacement)?;
            }
            "DataSomeValuesFrom" | "DataHasValue"
                if !args.is_empty() && self.is_empty_data(&args[0]) =>
            {
                self.replace(node, NOTHING)?;
            }
            "DataAllValuesFrom" if !args.is_empty() && self.is_empty_data(&args[0]) => {
                self.replace(node, THING)?;
            }
            "DataMinCardinality" | "DataMaxCardinality" | "DataExactCardinality"
                if args.len() >= 2 && self.is_empty_data(&args[1]) =>
            {
                let Some(n_tok) = args[0].as_atom() else {
                    return Ok(());
                };
                if !n_tok.bytes().all(|b| b.is_ascii_digit()) || n_tok.is_empty() {
                    return Ok(());
                }
                let is_zero = n_tok.bytes().all(|b| b == b'0');
                let replacement = match *head {
                    "DataMaxCardinality" => THING,
                    "DataMinCardinality" | "DataExactCardinality" => {
                        if is_zero { THING } else { NOTHING }
                    }
                    _ => unreachable!(),
                };
                self.replace(node, replacement)?;
            }
            _ => {
                for arg in args {
                    self.visit_class_expr(arg)?;
                }
            }
        }
        Ok(())
    }

    fn visit_axiom(&mut self, node: &Node<'a>) -> Result<(), String> {
        let Node::List(head, args) = node else {
            return Ok(());
        };
        if *head == "Declaration" || is_annotation_node(head) {
            return Ok(());
        }
        let logical = logical_args(args);
        match *head {
            "ObjectPropertyAssertion" | "NegativeObjectPropertyAssertion"
                if matches!(logical.as_slice(), [role, Node::Atom(_), Node::Atom(_)] if self.is_empty_obj(role)) =>
            {
                let a = logical[1].as_atom().unwrap();
                let b = logical[2].as_atom().unwrap();
                let replacement = if *head == "ObjectPropertyAssertion" {
                    format!("ClassAssertion({NOTHING} {a}) ClassAssertion({THING} {b})")
                } else {
                    format!("ClassAssertion({THING} {a}) ClassAssertion({THING} {b})")
                };
                self.replace_owned(node, replacement)?;
            }
            "DataPropertyAssertion" | "NegativeDataPropertyAssertion"
                if logical.len() >= 3
                    && self.is_empty_data(logical[0])
                    && logical[1].as_atom().is_some() =>
            {
                let a = logical[1].as_atom().unwrap();
                let replacement = if *head == "DataPropertyAssertion" {
                    format!("ClassAssertion({NOTHING} {a})")
                } else {
                    format!("ClassAssertion({THING} {a})")
                };
                self.replace_owned(node, replacement)?;
            }
            "ReflexiveObjectProperty"
                if matches!(logical.as_slice(), [role] if self.is_empty_obj(role)) =>
            {
                self.replace_owned(node, format!("SubClassOf({THING} {NOTHING})"))?;
            }
            "IrreflexiveObjectProperty"
            | "SymmetricObjectProperty"
            | "AsymmetricObjectProperty"
            | "TransitiveObjectProperty"
            | "FunctionalObjectProperty"
            | "InverseFunctionalObjectProperty"
                if matches!(logical.as_slice(), [role] if self.is_direct_bottom_obj(role)) =>
            {
                self.delete(node)?;
            }
            "FunctionalDataProperty"
                if matches!(logical.as_slice(), [dp] if self.is_direct_bottom_data(dp)) =>
            {
                self.delete(node)?;
            }
            "ObjectPropertyDomain" | "ObjectPropertyRange" => {
                if let [role, ce] = logical.as_slice() {
                    if self.is_direct_bottom_obj(role) {
                        self.collect_individuals(ce);
                        self.delete(node)?;
                    } else {
                        self.visit_class_expr(ce)?;
                    }
                }
            }
            "DataPropertyDomain" => {
                if let [dp, ce] = logical.as_slice() {
                    if self.is_direct_bottom_data(dp) {
                        self.collect_individuals(ce);
                        self.delete(node)?;
                    } else {
                        self.visit_class_expr(ce)?;
                    }
                }
            }
            "DataPropertyRange" => {
                if let [dp, _dr] = logical.as_slice() {
                    if self.is_direct_bottom_data(dp) {
                        self.delete(node)?;
                    }
                }
            }
            "SubObjectPropertyOf" => {
                if let [sub, _sup] = logical.as_slice() {
                    if self.is_direct_bottom_obj(sub) {
                        self.delete(node)?;
                    } else if let Node::List("ObjectPropertyChain", ops) = sub {
                        if ops.iter().any(|op| self.is_empty_obj(op)) {
                            self.delete(node)?;
                        }
                    }
                }
            }
            "SubDataPropertyOf" => {
                if let [sub, _sup] = logical.as_slice() {
                    if self.is_direct_bottom_data(sub) {
                        self.delete(node)?;
                    }
                }
            }
            "DisjointObjectProperties"
                if logical.iter().any(|op| self.is_direct_bottom_obj(op)) =>
            {
                let kept: Vec<&str> = logical
                    .iter()
                    .filter(|op| !self.is_direct_bottom_obj(op))
                    .map(|op| self.slice(op))
                    .collect::<Result<Vec<_>, _>>()?;
                if kept.len() < 2 {
                    self.delete(node)?;
                } else {
                    self.replace_owned(
                        node,
                        format!("DisjointObjectProperties({})", kept.join(" ")),
                    )?;
                }
            }
            "DisjointDataProperties"
                if logical.iter().any(|op| self.is_direct_bottom_data(op)) =>
            {
                let kept: Vec<&str> = logical
                    .iter()
                    .filter(|op| !self.is_direct_bottom_data(op))
                    .map(|op| self.slice(op))
                    .collect::<Result<Vec<_>, _>>()?;
                if kept.len() < 2 {
                    self.delete(node)?;
                } else {
                    self.replace_owned(
                        node,
                        format!("DisjointDataProperties({})", kept.join(" ")),
                    )?;
                }
            }
            "DLSafeRule" => {
                let body = logical.iter().find(|n| n.head() == Some("Body")).copied();
                let head_node = logical.iter().find(|n| n.head() == Some("Head")).copied();
                let body_has_empty = body.is_some_and(|b| {
                    let Node::List(_, b_atoms) = b else { return false };
                    b_atoms.iter().any(|atom| match atom {
                        Node::List("ObjectPropertyAtom", aa) if aa.len() >= 3 => {
                            self.is_empty_obj(&aa[0])
                        }
                        Node::List("DataPropertyAtom", aa) if aa.len() >= 3 => {
                            self.is_empty_data(&aa[0])
                        }
                        _ => false,
                    })
                });
                if body_has_empty {
                    self.collect_individuals(node);
                    self.delete(node)?;
                    return Ok(());
                }
                if let Some(Node::List(_, b_atoms)) = body {
                    for atom in b_atoms {
                        if let Node::List("ClassAtom", aa) = atom {
                            if let Some(ce) = aa.first() {
                                self.visit_class_expr(ce)?;
                            }
                        }
                    }
                }
                if let Some(Node::List(_, h_atoms)) = head_node {
                    for atom in h_atoms {
                        match atom {
                            Node::List("ObjectPropertyAtom", aa)
                                if aa.len() >= 3 && self.is_empty_obj(&aa[0]) =>
                            {
                                let t1 = self.slice(&aa[1])?;
                                let t2 = self.slice(&aa[2])?;
                                self.replace_owned(
                                    atom,
                                    format!("ClassAtom({NOTHING} {t1}) ClassAtom({THING} {t2})"),
                                )?;
                            }
                            Node::List("DataPropertyAtom", aa)
                                if aa.len() >= 3 && self.is_empty_data(&aa[0]) =>
                            {
                                let t1 = self.slice(&aa[1])?;
                                self.replace_owned(atom, format!("ClassAtom({NOTHING} {t1})"))?;
                            }
                            Node::List("ClassAtom", aa) => {
                                if let Some(ce) = aa.first() {
                                    self.visit_class_expr(ce)?;
                                }
                            }
                            _ => {}
                        }
                    }
                }
            }
            "SubClassOf" | "EquivalentClasses" | "DisjointClasses" => {
                for ce in logical {
                    self.visit_class_expr(ce)?;
                }
            }
            "DisjointUnion" => {
                for ce in logical.iter().skip(1) {
                    self.visit_class_expr(ce)?;
                }
            }
            "ClassAssertion" => {
                if let Some(ce) = logical.first() {
                    self.visit_class_expr(ce)?;
                }
            }
            _ => {}
        }
        Ok(())
    }
}

fn close_backward(seed: &str, rev_edges: &BTreeMap<String, Vec<String>>) -> BTreeSet<String> {
    let mut empty = BTreeSet::new();
    empty.insert(seed.to_string());
    let mut work = vec![seed.to_string()];
    while let Some(cur) = work.pop() {
        if let Some(subs) = rev_edges.get(&cur) {
            for sub in subs {
                if empty.insert(sub.clone()) {
                    work.push(sub.clone());
                }
            }
        }
    }
    empty
}

/// Rewrite direct and sub/equiv/inverse empty-property constructs to their
/// exact OWL 2 meaning. Sources mentioning neither `bottomObjectProperty` nor
/// `bottomDataProperty` return `Cow::Borrowed(text)` with zero allocation.
pub fn encode(text: &str) -> Result<Cow<'_, str>, String> {
    if !text.contains("bottomObjectProperty") && !text.contains("bottomDataProperty") {
        return Ok(Cow::Borrowed(text));
    }
    let prefixes = super::fresh_iri::parse_prefixes(text);
    let resolve = |tok: &str| super::fresh_iri::expand_token(tok, &prefixes);

    let mut parser = Parser::new(text);
    while parser.peek() == Some("Prefix") {
        parser.parse()?;
    }
    if parser.next_tok() != Some("Ontology") || parser.next_tok() != Some("(") {
        return Ok(Cow::Borrowed(text));
    }

    let mut top_nodes: Vec<Node<'_>> = Vec::new();
    let mut declared_individuals: BTreeSet<&str> = BTreeSet::new();
    // Reverse edges: sup -> subs (so BFS backward from bottom finds all empty roles).
    let mut obj_rev: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut data_rev: BTreeMap<String, Vec<String>> = BTreeMap::new();

    let close_token = loop {
        match parser.peek() {
            None => return Err("bottom-role rewrite: unterminated Ontology".into()),
            Some(")") => break parser.next_tok().unwrap_or(")"),
            Some(_) => {
                let node = parser.parse()?;
                if let Node::List(head, args) = &node {
                    let logical = logical_args(args);
                    match *head {
                        "Declaration" => {
                            if let [Node::List("NamedIndividual", inner)] = logical.as_slice() {
                                if let [Node::Atom(tok)] = inner.as_slice() {
                                    declared_individuals.insert(tok);
                                }
                            }
                        }
                        "SubObjectPropertyOf" => {
                            if let [sub, sup] = logical.as_slice() {
                                if let (Some(sub_iri), Some(sup_iri)) = (
                                    obj_role_token(sub).and_then(&resolve),
                                    obj_role_token(sup).and_then(&resolve),
                                ) {
                                    obj_rev.entry(sup_iri).or_default().push(sub_iri);
                                }
                            }
                        }
                        "EquivalentObjectProperties" => {
                            let iris: Vec<String> = logical
                                .iter()
                                .filter_map(|n| obj_role_token(n).and_then(&resolve))
                                .collect();
                            for k in 0..iris.len().saturating_sub(1) {
                                if iris[k] != iris[k + 1] {
                                    obj_rev.entry(iris[k].clone()).or_default().push(iris[k + 1].clone());
                                    obj_rev.entry(iris[k + 1].clone()).or_default().push(iris[k].clone());
                                }
                            }
                        }
                        "InverseObjectProperties" => {
                            if let [l, r] = logical.as_slice() {
                                if let (Some(li), Some(ri)) = (
                                    obj_role_token(l).and_then(&resolve),
                                    obj_role_token(r).and_then(&resolve),
                                ) {
                                    obj_rev.entry(li.clone()).or_default().push(ri.clone());
                                    obj_rev.entry(ri).or_default().push(li);
                                }
                            }
                        }
                        "SubDataPropertyOf" => {
                            if let [sub, sup] = logical.as_slice() {
                                if let (Some(sub_iri), Some(sup_iri)) = (
                                    sub.as_atom().and_then(&resolve),
                                    sup.as_atom().and_then(&resolve),
                                ) {
                                    data_rev.entry(sup_iri).or_default().push(sub_iri);
                                }
                            }
                        }
                        "EquivalentDataProperties" => {
                            let iris: Vec<String> = logical
                                .iter()
                                .filter_map(|n| n.as_atom().and_then(&resolve))
                                .collect();
                            for k in 0..iris.len().saturating_sub(1) {
                                if iris[k] != iris[k + 1] {
                                    data_rev.entry(iris[k].clone()).or_default().push(iris[k + 1].clone());
                                    data_rev.entry(iris[k + 1].clone()).or_default().push(iris[k].clone());
                                }
                            }
                        }
                        _ => {}
                    }
                    top_nodes.push(node);
                }
            }
        }
    };

    let empty_obj = close_backward(OWL_BOTTOM_OBJECT_PROPERTY_IRI, &obj_rev);
    let empty_data = close_backward(OWL_BOTTOM_DATA_PROPERTY_IRI, &data_rev);

    let mut rewriter = Rewriter {
        text,
        prefixes,
        empty_obj,
        empty_data,
        edits: Vec::new(),
        declared_individuals,
        dropped_individuals: BTreeSet::new(),
    };
    let close = rewriter.offset(close_token)?;
    for node in &top_nodes {
        rewriter.visit_axiom(node)?;
    }
    if rewriter.edits.is_empty() {
        return Ok(Cow::Borrowed(text));
    }

    let mut tail = String::new();
    for ind in &rewriter.dropped_individuals {
        if !rewriter.declared_individuals.contains(ind) {
            tail.push_str(&format!(" Declaration(NamedIndividual({ind}))"));
        }
    }
    if !tail.is_empty() {
        tail.push('\n');
        rewriter.edits.push((close, close, Cow::Owned(tail)));
    }

    let mut edits = rewriter.edits;
    edits.sort_by_key(|(start, end, _)| (*start, *end));
    let mut out = String::with_capacity(text.len() + 64 * edits.len());
    let mut copied = 0usize;
    for (start, end, replacement) in edits {
        if start < copied {
            return Err("bottom-role rewrite: overlapping edits".into());
        }
        out.push_str(&text[copied..start]);
        out.push_str(&replacement);
        copied = end;
    }
    out.push_str(&text[copied..]);
    Ok(Cow::Owned(out))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rewrites_equivalent_bottom_data_assertion_and_negative_bottom_object_assertion() {
        let src = "\
Prefix(:=<http://ex.org/c#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://ex.org/c>
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  Declaration(DataProperty(:dp))
  EquivalentDataProperties(:dp owl:bottomDataProperty)
  DataPropertyAssertion(:dp :a \"1\")
  NegativeObjectPropertyAssertion(owl:bottomObjectProperty :a :b)
)";
        let out = encode(src).unwrap();
        assert!(out.contains("ClassAssertion(<http://www.w3.org/2002/07/owl#Nothing> :a)"), "{out}");
        assert!(out.contains("ClassAssertion(<http://www.w3.org/2002/07/owl#Thing> :a) ClassAssertion(<http://www.w3.org/2002/07/owl#Thing> :b)"), "{out}");
        assert!(out.contains("EquivalentDataProperties(:dp owl:bottomDataProperty)"), "{out}");
    }

    #[test]
    fn folds_bottom_cardinalities_reflexivity_and_rules() {
        let src = "\
Prefix(:=<http://ex.org/c#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://ex.org/c>
  Declaration(Class(:A))
  Declaration(Class(:B))
  Declaration(ObjectProperty(:r))
  SubObjectPropertyOf(:r owl:bottomObjectProperty)
  ReflexiveObjectProperty(:r)
  SubClassOf(:A ObjectMinCardinality(1 owl:bottomObjectProperty :B))
  SubClassOf(:A ObjectMinCardinality(0 owl:bottomObjectProperty :B))
  SubClassOf(:A ObjectMaxCardinality(0 :r :B))
  SubClassOf(:A ObjectHasSelf(:r))
  DLSafeRule(Body(ClassAtom(:A Variable(:x)) ObjectPropertyAtom(:r Variable(:x) Variable(:y))) Head(ClassAtom(:B Variable(:x))))
  DLSafeRule(Body(ClassAtom(:A Variable(:x))) Head(ObjectPropertyAtom(:r Variable(:x) Variable(:x))))
)";
        let out = encode(src).unwrap();
        assert!(out.contains("SubClassOf(<http://www.w3.org/2002/07/owl#Thing> <http://www.w3.org/2002/07/owl#Nothing>)"), "{out}");
        assert!(out.contains("SubClassOf(:A <http://www.w3.org/2002/07/owl#Nothing>)"), "{out}");
        assert!(out.contains("SubClassOf(:A <http://www.w3.org/2002/07/owl#Thing>)"), "{out}");
        assert!(out.contains("Head(ClassAtom(<http://www.w3.org/2002/07/owl#Nothing> Variable(:x)) ClassAtom(<http://www.w3.org/2002/07/owl#Thing> Variable(:x)))"), "{out}");
        assert_eq!(out.matches("DLSafeRule(").count(), 1, "{out}");
    }
}
