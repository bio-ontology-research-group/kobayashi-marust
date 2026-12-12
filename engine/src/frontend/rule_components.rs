//! Exact source rewrite of DL-safe rules whose body falls into independent
//! parts.
//!
//! Equalities. A body atom `SameIndividualAtom(?x ?y)` between two variables
//! is removed and `?y` replaced by `?x` in the whole rule: a binding of the
//! original rule gives `?x` and `?y` names of one element, so every atom
//! about `?y` holds for the name of `?x` as well, and the heads agree.
//!
//! Parts. Two variables are connected when a body atom has both. A connected
//! part without a head variable only has to be satisfied by some binding. For
//! each such part the rewrite adds the rule `part -> F(a0)`, with a fresh
//! class `F` and one fixed named individual `a0` of the source, and the
//! original rule keeps `F(a0)` in place of the part. A model of the original
//! rule extends to the new rules by putting `a0` into `F` exactly when the
//! part has a binding; a model of the new rules satisfies the original one.
//! The classes `F` are in [`NAMESPACE`] and are removed from the answer.
//!
//! A rule with five variables in three parts then has instances for each
//! part, not for each combination of bindings of all parts.
//! `KM_NO_RULE_COMPONENTS` disables the rewrite.

use std::borrow::Cow;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};

use super::sexpr::{tokens, Node, Parser};

/// Base stem of the fresh classes. On collision with the source,
/// `fresh_iri::fresh_namespace` selects a non-colliding sibling namespace.
const NAMESPACE_STEM: &str = "urn:km:internal:rule-part";

/// Default namespace of the fresh classes (used by tests and callers only as a
/// stem; live runs track the exact generated IRIs via [`EncodedRuleComponents`]).
pub const NAMESPACE: &str = "urn:km:internal:rule-part#";

thread_local! {
    static ACTIVE_PART_CLASSES: RefCell<Vec<BTreeSet<String>>> = const { RefCell::new(Vec::new()) };
}

/// RAII guard registering the exact fresh part-flag class IRIs introduced by
/// `rule_components` during the current classification run.
pub(crate) struct ActivePartClassesGuard;

impl Drop for ActivePartClassesGuard {
    fn drop(&mut self) {
        ACTIVE_PART_CLASSES.with(|stack| {
            stack.borrow_mut().pop();
        });
    }
}

pub(crate) fn enter_active_part_classes(classes: &BTreeSet<String>) -> ActivePartClassesGuard {
    ACTIVE_PART_CLASSES.with(|stack| {
        stack.borrow_mut().push(classes.clone());
    });
    ActivePartClassesGuard
}

/// Whether `full_iri` is one of the exact fresh part-flag classes introduced
/// by `rule_components` in the active run (never matches user classes by name).
pub(crate) fn is_active_part_class(full_iri: &str) -> bool {
    ACTIVE_PART_CLASSES.with(|stack| {
        stack
            .borrow()
            .iter()
            .any(|set| set.contains(full_iri))
    })
}

/// Result of [`encode_tracked`], carrying the exact fresh class IRIs (without
/// `<...>`) introduced in this run.
pub struct EncodedRuleComponents {
    pub text: String,
    pub fresh_classes: BTreeSet<String>,
}

fn variable<'a>(node: &Node<'a>) -> Option<&'a str> {
    match node {
        Node::List("Variable", inner) => match inner.as_slice() {
            [Node::Atom(v)] => Some(v),
            _ => None,
        },
        _ => None,
    }
}

fn variables_in<'a>(node: &Node<'a>, out: &mut BTreeSet<&'a str>) {
    if let Some(v) = variable(node) {
        out.insert(v);
        return;
    }
    if let Node::List(_, args) = node {
        for arg in args { variables_in(arg, out); }
    }
}

fn render(node: &Node<'_>, rename: &BTreeMap<&str, &str>, out: &mut String) {
    match node {
        Node::Atom(token) => out.push_str(token),
        Node::List("Variable", inner) if inner.len() == 1 => {
            let v = inner[0].as_atom().unwrap_or("");
            let mut target = v;
            while let Some(next) = rename.get(target) { target = next; }
            out.push_str("Variable(");
            out.push_str(target);
            out.push(')');
        }
        Node::List(kind, args) => {
            out.push_str(kind);
            out.push('(');
            for (i, arg) in args.iter().enumerate() {
                if i > 0 { out.push(' '); }
                render(arg, rename, out);
            }
            out.push(')');
        }
    }
}

/// The rewritten rule and its fresh class full IRIs (without `<...>`), or `None` when it stays.
fn rule(args: &[Node<'_>], anchor: &str, ns: &str, fresh: &mut usize) -> Option<(String, Vec<String>)> {
    let body = args.iter().find_map(|n| match n { Node::List("Body", atoms) => Some(atoms), _ => None })?;
    let head = args.iter().find_map(|n| match n { Node::List("Head", atoms) => Some(atoms), _ => None })?;
    let object_only = |atoms: &[Node<'_>]| atoms.iter().all(|atom| matches!(atom,
        Node::List("ClassAtom" | "ObjectPropertyAtom" | "SameIndividualAtom" | "DifferentIndividualsAtom", _)));
    if !object_only(body) || !object_only(head) { return None; }
    // Equalities between two variables.
    let mut rename: BTreeMap<&str, &str> = BTreeMap::new();
    fn root<'a>(rename: &BTreeMap<&'a str, &'a str>, v: &'a str) -> &'a str {
        let mut target = v;
        while let Some(next) = rename.get(target) { target = next; }
        target
    }
    let mut kept: Vec<&Node<'_>> = Vec::new();
    for atom in body {
        if let Node::List("SameIndividualAtom", a) = atom {
            if let [x, y] = a.as_slice() {
                if let (Some(x), Some(y)) = (variable(x), variable(y)) {
                    let (rx, ry) = (root(&rename, x), root(&rename, y));
                    if rx != ry { rename.insert(ry, rx); }
                    continue;
                }
            }
        }
        kept.push(atom);
    }
    let unified = !rename.is_empty();
    let text_of = |atom: &Node<'_>| { let mut out = String::new(); render(atom, &rename, &mut out); out };
    let body_text: Vec<String> = kept.iter().map(|atom| text_of(atom)).collect();
    let head_text: Vec<String> = head.iter().map(text_of).collect();
    // Variables per atom, after renaming, from the rendered text.
    fn vars_of(text: &str) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        let mut rest = text;
        while let Some(at) = rest.find("Variable(") {
            rest = &rest[at + 9..];
            if let Some(end) = rest.find(')') { out.insert(rest[..end].to_string()); }
        }
        out
    }
    let atom_vars: Vec<BTreeSet<String>> = body_text.iter().map(|t| vars_of(t)).collect();
    let head_vars: BTreeSet<String> = head_text.iter().flat_map(|t| vars_of(t)).collect();
    let body_vars: BTreeSet<String> = atom_vars.iter().flatten().cloned().collect();
    if !head_vars.is_subset(&body_vars) { return None; }
    // Connected parts.
    let mut part: BTreeMap<String, String> = body_vars.iter().map(|v| (v.clone(), v.clone())).collect();
    fn find(part: &mut BTreeMap<String, String>, v: &str) -> String {
        let parent = part[v].clone();
        if parent == v { return parent; }
        let root = find(part, &parent);
        part.insert(v.to_string(), root.clone());
        root
    }
    for vars in &atom_vars {
        let mut iter = vars.iter();
        if let Some(first) = iter.next() {
            for other in iter {
                let (a, b) = (find(&mut part, first), find(&mut part, other));
                if a != b { part.insert(a, b); }
            }
        }
    }
    let head_roots: BTreeSet<String> = head_vars.iter().map(|v| find(&mut part, v)).collect();
    let mut loose: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    let mut main: Vec<usize> = Vec::new();
    for (i, vars) in atom_vars.iter().enumerate() {
        match vars.iter().next() {
            None => main.push(i),
            Some(v) => {
                let root = find(&mut part, v);
                if head_roots.contains(&root) { main.push(i); } else { loose.entry(root).or_default().push(i); }
            }
        }
    }
    // One part and nothing else in the body: no gain.
    if loose.is_empty() || (loose.len() == 1 && main.is_empty() && head_vars.is_empty() && !unified) {
        if !unified { return None; }
        return Some((format!("DLSafeRule(Body({}) Head({}))", body_text.join(" "), head_text.join(" ")), Vec::new()));
    }
    if loose.len() == 1 && main.is_empty() {
        // The whole body is one part and the head is ground: already minimal.
        if !unified { return None; }
        return Some((format!("DLSafeRule(Body({}) Head({}))", body_text.join(" "), head_text.join(" ")), Vec::new()));
    }
    let mut out = String::new();
    let mut classes = Vec::new();
    let mut flags = Vec::new();
    for atoms in loose.values() {
        let class_iri = format!("{ns}{}", *fresh);
        let class = format!("<{class_iri}>");
        *fresh += 1;
        let part_text: Vec<&str> = atoms.iter().map(|&i| body_text[i].as_str()).collect();
        out.push_str(&format!("DLSafeRule(Body({}) Head(ClassAtom({class} {anchor})))\n", part_text.join(" ")));
        flags.push(format!("ClassAtom({class} {anchor})"));
        classes.push(class_iri);
    }
    let mut main_text: Vec<String> = main.iter().map(|&i| body_text[i].clone()).collect();
    main_text.extend(flags);
    out.push_str(&format!("DLSafeRule(Body({}) Head({}))", main_text.join(" "), head_text.join(" ")));
    Some((out, classes))
}

/// Rewrite every qualifying rule and return the exact fresh class IRIs
/// introduced in this run (see the module docs).
pub fn encode_tracked(text: &str) -> Result<Option<EncodedRuleComponents>, String> {
    if !text.contains("DLSafeRule") || std::env::var_os("KM_NO_RULE_COMPONENTS").is_some() {
        return Ok(None);
    }
    let prefixes = super::fresh_iri::parse_prefixes(text);
    let ns = super::fresh_iri::fresh_namespace(text, NAMESPACE_STEM, "#");
    let is_named_anchor = |tok: &str| -> bool {
        if tok.starts_with("_:") || tok.starts_with('"') {
            return false;
        }
        let full = super::fresh_iri::expand_token(tok, &prefixes)
            .unwrap_or_else(|| tok.trim_matches(['<', '>']).to_string());
        !super::lenient::is_tracked_skolem_anon_iri(&full)
    };
    let mut parser = Parser::new(text);
    while parser.peek() == Some("Prefix") {
        parser.parse()?;
    }
    if parser.next_tok() != Some("Ontology") || parser.next_tok() != Some("(") {
        return Ok(None);
    }
    let base = text.as_ptr() as usize;
    let mut rules: Vec<(usize, Vec<Node<'_>>)> = Vec::new();
    let mut anchor: Option<&str> = None;
    loop {
        match parser.peek() {
            None => return Err("rule parts rewrite: unterminated Ontology".into()),
            Some(")") => break,
            Some(_) => match parser.parse()? {
                Node::List("Import", _) => return Ok(None),
                Node::List(head @ "DLSafeRule", args) => rules.push((head.as_ptr() as usize - base, args)),
                Node::List("Declaration", args) if anchor.is_none() => {
                    if let Some(Node::List("NamedIndividual", inner)) = args.iter().find(|n| n.head() != Some("Annotation")) {
                        anchor = inner.first().and_then(|n| n.as_atom()).filter(|name| is_named_anchor(name));
                    }
                }
                Node::List("ClassAssertion", args) if anchor.is_none() => {
                    let plain: Vec<&Node<'_>> = args.iter().filter(|n| n.head() != Some("Annotation")).collect();
                    anchor = plain.get(1).and_then(|n| n.as_atom()).filter(|name| is_named_anchor(name));
                }
                _ => {}
            },
        }
    }
    let Some(anchor) = anchor else { return Ok(None) };
    let mut edits: Vec<(usize, usize, String)> = Vec::new();
    let mut declarations = String::new();
    let mut fresh_classes: BTreeSet<String> = BTreeSet::new();
    let mut fresh = 0usize;
    for (start, args) in &rules {
        let Some((rewritten, classes)) = rule(args, anchor, &ns, &mut fresh) else { continue };
        let mut depth = 0usize;
        let mut end = None;
        for token in tokens(&text[start + "DLSafeRule".len()..]) {
            match token {
                "(" => depth += 1,
                ")" => {
                    depth = depth.checked_sub(1).ok_or("rule parts rewrite: unbalanced rule")?;
                    if depth == 0 { end = Some(token.as_ptr() as usize - base + 1); break; }
                }
                _ => {}
            }
        }
        for class_iri in classes {
            declarations.push_str(&format!("Declaration(Class(<{class_iri}>))\n"));
            fresh_classes.insert(class_iri);
        }
        edits.push((*start, end.ok_or("rule parts rewrite: unterminated rule")?, rewritten));
    }
    if edits.is_empty() {
        return Ok(None);
    }
    let mut out = String::with_capacity(text.len() + declarations.len() + 256);
    let mut copied = 0;
    for (i, (start, end, rewritten)) in edits.into_iter().enumerate() {
        out.push_str(&text[copied..start]);
        if i == 0 { out.push_str(&declarations); }
        out.push_str(&rewritten);
        copied = end;
    }
    out.push_str(&text[copied..]);
    if std::env::var_os("KM_TIMING").is_some() {
        eprintln!("KM_TIMING rule parts: {fresh} independent body part(s) split off");
    }
    Ok(Some(EncodedRuleComponents { text: out, fresh_classes }))
}

/// Rewrite every qualifying rule (see the module docs).
pub fn encode(text: &str) -> Result<Cow<'_, str>, String> {
    Ok(match encode_tracked(text)? {
        Some(encoded) => Cow::Owned(encoded.text),
        None => Cow::Borrowed(text),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rewritten(body: &str) -> Option<String> {
        match encode(&format!("Prefix(:=<urn:t#>) Ontology(<urn:t> Declaration(NamedIndividual(:n)) {body})")).unwrap() {
            Cow::Owned(out) => Some(out),
            Cow::Borrowed(_) => None,
        }
    }

    #[test]
    fn independent_parts_get_their_own_rules() {
        let out = rewritten("DLSafeRule(Body(ClassAtom(:I Variable(:i)) ObjectPropertyAtom(:r Variable(:m) Variable(:x)) \
            ObjectPropertyAtom(:s Variable(:x) Variable(:m)) ClassAtom(ObjectComplementOf(:X) Variable(:e))) \
            Head(ClassAtom(:Y Variable(:e))))").unwrap();
        assert!(out.contains("DLSafeRule(Body(ClassAtom(:I Variable(:i))) Head(ClassAtom(<urn:km:internal:rule-part#"), "{out}");
        assert!(out.contains("DLSafeRule(Body(ObjectPropertyAtom(:r Variable(:m) Variable(:x)) ObjectPropertyAtom(:s Variable(:x) Variable(:m))) Head(ClassAtom(<urn:km:internal:rule-part#"), "{out}");
        assert!(out.contains("DLSafeRule(Body(ClassAtom(ObjectComplementOf(:X) Variable(:e)) ClassAtom(<urn:km:internal:rule-part#"), "{out}");
        assert!(out.contains(" :n)) Head(ClassAtom(:Y Variable(:e))))"), "{out}");
        assert_eq!(out.matches("Declaration(Class(<urn:km:internal:rule-part#").count(), 2, "{out}");
    }

    #[test]
    fn a_connected_rule_and_a_rule_with_data_atoms_stay() {
        assert!(rewritten("DLSafeRule(Body(ObjectPropertyAtom(:r Variable(:x) Variable(:y)) ClassAtom(:A Variable(:y))) \
            Head(ClassAtom(:B Variable(:x))))").is_none());
        assert!(rewritten("DLSafeRule(Body(ClassAtom(:A Variable(:y)) DataPropertyAtom(:p Variable(:z) \"1\")) \
            Head(ClassAtom(:B Variable(:y))))").is_none());
        // A head variable that the body does not bind.
        assert!(rewritten("DLSafeRule(Body(ClassAtom(:A Variable(:y))) Head(ClassAtom(:B Variable(:x))))").is_none());
    }

    #[test]
    fn an_equality_between_variables_merges_them() {
        let out = rewritten("DLSafeRule(Body(ObjectPropertyAtom(:r Variable(:g1) Variable(:m1)) \
            ObjectPropertyAtom(:r Variable(:g2) Variable(:m2)) SameIndividualAtom(Variable(:m1) Variable(:m2)) \
            DifferentIndividualsAtom(Variable(:g1) Variable(:g2))) Head(ClassAtom(:B Variable(:g1))))").unwrap();
        assert!(out.contains("ObjectPropertyAtom(:r Variable(:g2) Variable(:m1))"), "{out}");
        assert!(!out.contains("SameIndividualAtom"), "{out}");
    }
}
