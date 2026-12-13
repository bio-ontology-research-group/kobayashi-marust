//! Exact source rewrite of data variables in DL-safe rule bodies (W8).
//!
//! A DL-safe rule binds its object variables to named individuals and its
//! data variables to data values (any value, not only literals of the
//! source: HermiT answers `a : ∃p.xsd:integer`, `p(?x, ?v) → B(?x)` with
//! `a : B`). A data variable `?v` that occurs in the body in exactly one
//! `DataPropertyAtom(p t ?v)`, with `p` a named data property, and otherwise
//! only in `DataRangeAtom(Di ?v)` atoms of the body, is satisfied for a
//! binding of `t` exactly when the value of `t` has some `p`-value in every
//! `Di`, so those atoms are replaced by `ClassAtom(N t)` for a fresh class
//! `N ≡ DataSomeValuesFrom(p D)`, with `D` the intersection of the `Di`
//! (`rdfs:Literal` when there is none). The rule is otherwise unchanged.
//! The fresh classes live in [`NAMESPACE`]; the classification removes
//! every row that mentions one (`orchestrate`), so the extension is
//! conservative and invisible.
//! A class atom `ClassAtom(C t)` over a class expression `C`, in the body or
//! the head, likewise reads a fresh class `N ≡ C`; a head `¬A(t)` over a
//! named class instead adds `A(t)` to the body with the head `owl:Nothing(t)`.
//! Any other occurrence of a data variable (in the head, a built-in, a second
//! data property atom, a join) leaves the rule as it is, so it is handled or
//! refused as before. Sources without such a variable are returned borrowed
//! and byte-identical. `KM_NO_RULE_DATA_ATOMS` disables the rewrite.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

use super::sexpr::{tokens, Node, Parser};

/// Base stem of the fresh classes. On collision with the source,
/// `fresh_iri::fresh_namespace` selects a non-colliding sibling namespace.
const NAMESPACE_STEM: &str = "urn:km:internal:rule-data";

/// Default namespace of the fresh classes. Live runs track the exact generated
/// IRIs via [`EncodedRuleDataAtoms`].
pub const NAMESPACE: &str = "urn:km:internal:rule-data#";

/// Result of [`encode_tracked`], carrying the exact fresh class IRIs (without
/// `<...>`) introduced in this run.
pub struct EncodedRuleDataAtoms {
    pub text: String,
    pub fresh_classes: BTreeSet<String>,
}

struct Spans<'a> {
    text: &'a str,
}

impl<'a> Spans<'a> {
    fn offset(&self, token: &str) -> Result<usize, String> {
        let start = (token.as_ptr() as usize)
            .checked_sub(self.text.as_ptr() as usize)
            .ok_or("rule data rewrite: foreign token")?;
        if self.text.get(start..start + token.len()) != Some(token) {
            return Err("rule data rewrite: invalid token range".into());
        }
        Ok(start)
    }

    fn list(&self, head: &str) -> Result<(usize, usize), String> {
        let start = self.offset(head)?;
        let mut depth = 0usize;
        for token in tokens(&self.text[start + head.len()..]) {
            match token {
                "(" => depth += 1,
                ")" => {
                    depth = depth.checked_sub(1).ok_or("rule data rewrite: unbalanced list")?;
                    if depth == 0 {
                        return Ok((start, self.offset(token)? + 1));
                    }
                }
                _ if depth == 0 => return Err("rule data rewrite: list without arguments".into()),
                _ => {}
            }
        }
        Err("rule data rewrite: unterminated list".into())
    }

    fn source(&self, node: &Node<'a>) -> Result<&'a str, String> {
        match node {
            Node::Atom(token) => Ok(token),
            Node::List(head, _) if !head.is_empty() => {
                let (start, end) = self.list(head)?;
                Ok(&self.text[start..end])
            }
            Node::List(..) => Err("rule data rewrite: anonymous list".into()),
        }
    }
}

/// The variable IRI of a `Variable(<iri>)` node.
fn variable<'a>(node: &Node<'a>) -> Option<&'a str> {
    match node {
        Node::List("Variable", inner) => match inner.as_slice() {
            [Node::Atom(iri)] => Some(iri),
            _ => None,
        },
        _ => None,
    }
}

/// Every variable occurring in `node`.
fn variables_in<'a>(node: &Node<'a>, out: &mut Vec<&'a str>) {
    if let Some(v) = variable(node) {
        out.push(v);
        return;
    }
    if let Node::List(_, args) = node {
        for arg in args {
            variables_in(arg, out);
        }
    }
}

fn has_variables(node: &Node<'_>) -> bool {
    let mut vs = Vec::new();
    variables_in(node, &mut vs);
    !vs.is_empty()
}

fn is_individual_or_var(node: &Node<'_>) -> bool {
    variable(node).is_some()
        || node
            .as_atom()
            .is_some_and(|t| !t.starts_with("_:") && !t.starts_with('"'))
}

/// Strict allow-list of OWL 2 / DL-safe SWRL rule atoms whose rewriting
/// semantics are completely modeled here. Any unrecognized atom fails closed
/// by leaving the rule untouched.
fn is_known_rule_atom(atom: &Node<'_>) -> bool {
    match atom {
        Node::List("ClassAtom", inner) => inner.len() == 2 && is_individual_or_var(&inner[1]),
        Node::List("DataRangeAtom", inner) => inner.len() == 2,
        Node::List("ObjectPropertyAtom", inner) => {
            inner.len() == 3 && is_individual_or_var(&inner[1]) && is_individual_or_var(&inner[2])
        }
        Node::List("DataPropertyAtom", inner) => {
            inner.len() >= 3 && inner[0].as_atom().is_some() && is_individual_or_var(&inner[1])
        }
        Node::List("SameIndividualAtom" | "DifferentIndividualsAtom", inner) => {
            inner.len() == 2 && is_individual_or_var(&inner[0]) && is_individual_or_var(&inner[1])
        }
        Node::List("BuiltInAtom", inner) => inner.len() >= 2 && inner[0].as_atom().is_some(),
        _ => false,
    }
}

/// The rewritten rule, or `None` when no data variable or complex class atom qualifies.
fn rule<'a>(
    spans: &Spans<'a>,
    args: &[Node<'a>],
    ns: &str,
    fresh: &mut usize,
    fresh_classes: &mut BTreeSet<String>,
) -> Result<Option<String>, String> {
    let annotations: Vec<&Node<'a>> = args.iter().filter(|a| a.head() == Some("Annotation")).collect();
    let logical: Vec<&Node<'a>> = args.iter().filter(|a| a.head() != Some("Annotation")).collect();
    let [Node::List("Body", body), Node::List("Head", head)] = logical.as_slice() else {
        return Ok(None);
    };
    if !body.iter().all(is_known_rule_atom) || !head.iter().all(is_known_rule_atom) {
        return Ok(None);
    }
    // Occurrence counts of each variable outside the candidate shapes.
    let mut property_atoms: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    let mut range_atoms: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    let mut other: BTreeMap<&str, usize> = BTreeMap::new();
    for (index, atom) in body.iter().enumerate() {
        match atom {
            Node::List("DataPropertyAtom", inner)
                if inner.len() == 3 && matches!(inner[0], Node::Atom(_)) && variable(&inner[2]).is_some() =>
            {
                property_atoms.entry(variable(&inner[2]).unwrap()).or_default().push(index);
                let mut vs = Vec::new();
                variables_in(&inner[1], &mut vs);
                for v in vs {
                    *other.entry(v).or_default() += 1;
                }
            }
            Node::List("DataRangeAtom", inner)
                if inner.len() == 2 && variable(&inner[1]).is_some() && !has_variables(&inner[0]) =>
            {
                range_atoms.entry(variable(&inner[1]).unwrap()).or_default().push(index);
            }
            _ => {
                let mut vs = Vec::new();
                variables_in(atom, &mut vs);
                for v in vs {
                    *other.entry(v).or_default() += 1;
                }
            }
        }
    }
    for atom in head {
        let mut vs = Vec::new();
        variables_in(atom, &mut vs);
        for v in vs {
            *other.entry(v).or_default() += 1;
        }
    }
    let mut replaced: BTreeMap<usize, String> = BTreeMap::new();
    let mut dropped: Vec<usize> = Vec::new();
    let mut definitions: Vec<String> = Vec::new();
    for (v, atoms) in &property_atoms {
        if atoms.len() != 1 || other.get(v).copied().unwrap_or(0) != 0 {
            continue;
        }
        let Node::List(_, inner) = &body[atoms[0]] else { continue };
        let property = spans.source(&inner[0])?;
        let subject = spans.source(&inner[1])?;
        let ranges: Vec<&str> = match range_atoms.get(v) {
            Some(indices) => indices
                .iter()
                .map(|&i| match &body[i] {
                    Node::List(_, inner) => spans.source(&inner[0]),
                    _ => Err("rule data rewrite: data range atom".into()),
                })
                .collect::<Result<_, _>>()?,
            None => Vec::new(),
        };
        let range = match ranges.as_slice() {
            [] => "<http://www.w3.org/2000/01/rdf-schema#Literal>".to_string(),
            [one] => one.to_string(),
            many => format!("DataIntersectionOf({})", many.join(" ")),
        };
        let class_iri = format!("{ns}c{}", *fresh);
        let class = format!("<{class_iri}>");
        *fresh += 1;
        fresh_classes.insert(class_iri);
        definitions.push(format!(
            "Declaration(Class({class})) EquivalentClasses({class} DataSomeValuesFrom({property} {range}))"
        ));
        replaced.insert(atoms[0], format!("ClassAtom({class} {subject})"));
        dropped.extend(range_atoms.get(v).into_iter().flatten().copied());
    }
    // A class atom over a class expression reads the fresh class equivalent
    // to that expression, in the body and in the head.
    let mut named_atom = |atom: &Node<'a>| -> Result<Option<String>, String> {
        let Node::List("ClassAtom", inner) = atom else { return Ok(None) };
        let [expression @ Node::List(..), argument] = inner.as_slice() else { return Ok(None) };
        if has_variables(expression) || !is_individual_or_var(argument) {
            return Ok(None);
        }
        let class_iri = format!("{ns}c{}", *fresh);
        let class = format!("<{class_iri}>");
        *fresh += 1;
        fresh_classes.insert(class_iri);
        definitions.push(format!(
            "Declaration(Class({class})) EquivalentClasses({class} {})",
            spans.source(expression)?
        ));
        Ok(Some(format!("ClassAtom({class} {})", spans.source(argument)?)))
    };
    for (index, atom) in body.iter().enumerate() {
        if !dropped.contains(&index) {
            if let Some(text) = named_atom(atom)? {
                replaced.insert(index, text);
            }
        }
    }
    let mut heads: Vec<String> = Vec::new();
    let mut head_replaced = false;
    // `Body → ¬C(t)` is equivalent to `Body ∧ C(t) → ⊥` ONLY when the head is
    // a single atom (`head.len() == 1`). With multiple head conjuncts, moving
    // `C(t)` into the body would silently drop the sibling conjuncts whenever
    // `C(t)` is false; those fall through to `named_atom` (fresh `N ≡ ¬C`) so
    // every head conjunct is preserved intact.
    let mut refuted: Vec<String> = Vec::new();
    for atom in head {
        if head.len() == 1 {
            if let Node::List("ClassAtom", inner) = atom {
                if let [Node::List("ObjectComplementOf", of), argument] = inner.as_slice() {
                    if let [class @ Node::Atom(_)] = of.as_slice() {
                        if is_individual_or_var(argument) {
                            let argument = spans.source(argument)?;
                            refuted.push(format!("ClassAtom({} {argument})", spans.source(class)?));
                            heads.push(format!("ClassAtom(<http://www.w3.org/2002/07/owl#Nothing> {argument})"));
                            head_replaced = true;
                            continue;
                        }
                    }
                }
            }
        }
        match named_atom(atom)? {
            Some(text) => {
                head_replaced = true;
                heads.push(text);
            }
            None => heads.push(spans.source(atom)?.to_string()),
        }
    }
    if replaced.is_empty() && !head_replaced {
        return Ok(None);
    }
    let mut atoms = Vec::new();
    for (index, atom) in body.iter().enumerate() {
        if let Some(text) = replaced.get(&index) {
            atoms.push(text.clone());
        } else if !dropped.contains(&index) {
            atoms.push(spans.source(atom)?.to_string());
        }
    }
    atoms.extend(refuted);
    let annotations: Vec<String> =
        annotations.iter().map(|a| spans.source(a).map(str::to_string)).collect::<Result<_, _>>()?;
    let prefix = if annotations.is_empty() { String::new() } else { format!("{} ", annotations.join(" ")) };
    Ok(Some(format!(
        "{} DLSafeRule({prefix}Body({}) Head({}))",
        definitions.join(" "),
        atoms.join(" "),
        heads.join(" ")
    )))
}

/// Whether some `ClassAtom` has a class expression as its class.
fn has_expression_class_atom(text: &str) -> bool {
    let mut toks = tokens(text).peekable();
    while let Some(tok) = toks.next() {
        if tok == "ClassAtom" && toks.peek() == Some(&"(") {
            toks.next();
            if let Some(first) = toks.next() {
                if !matches!(first, "(" | ")") && toks.peek() == Some(&"(") {
                    return true;
                }
            }
        }
    }
    false
}

/// Rewrite every qualifying rule and return the exact fresh class IRIs
/// introduced in this run (see the module docs).
pub fn encode_tracked(text: &str) -> Result<Option<EncodedRuleDataAtoms>, String> {
    if !text.contains("DLSafeRule")
        || !(text.contains("DataPropertyAtom") || has_expression_class_atom(text))
        || std::env::var_os("KM_NO_RULE_DATA_ATOMS").is_some()
    {
        return Ok(None);
    }
    let ns = super::fresh_iri::fresh_namespace(text, NAMESPACE_STEM, "#");
    let mut parser = Parser::new(text);
    while parser.peek() == Some("Prefix") {
        parser.parse()?;
    }
    if parser.next_tok() != Some("Ontology") || parser.next_tok() != Some("(") {
        return Ok(None);
    }
    let spans = Spans { text };
    let mut edits: Vec<(usize, usize, String)> = Vec::new();
    let mut fresh = 0usize;
    let mut fresh_classes: BTreeSet<String> = BTreeSet::new();
    loop {
        match parser.peek() {
            None => return Err("rule data rewrite: unterminated Ontology".into()),
            Some(")") => break,
            Some(_) => match parser.parse()? {
                Node::List("Import", _) => return Ok(None),
                Node::List(head @ "DLSafeRule", args) => {
                    if let Some(rewritten) = rule(&spans, &args, &ns, &mut fresh, &mut fresh_classes)? {
                        let (start, end) = spans.list(head)?;
                        edits.push((start, end, rewritten));
                    }
                }
                _ => {}
            },
        }
    }
    if edits.is_empty() {
        return Ok(None);
    }
    let mut out = String::with_capacity(text.len() + 64 * edits.len());
    let mut copied = 0;
    for (start, end, rewritten) in edits {
        out.push_str(&text[copied..start]);
        out.push_str(&rewritten);
        copied = end;
    }
    out.push_str(&text[copied..]);
    Ok(Some(EncodedRuleDataAtoms { text: out, fresh_classes }))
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

    fn rewritten(body: &str) -> String {
        encode(&format!("Prefix(:=<urn:t#>) Ontology(<urn:t> {body})")).unwrap().into_owned()
    }

    #[test]
    fn class_expressions_in_rule_atoms_are_named() {
        let _test_env = crate::test_env::read();
        let out = rewritten("DLSafeRule(Body(ClassAtom(:A Variable(<urn:x>)) \
            ClassAtom(ObjectSomeValuesFrom(:r :B) Variable(<urn:x>))) \
            Head(ClassAtom(ObjectComplementOf(:C) Variable(<urn:x>))))");
        assert!(out.contains("EquivalentClasses(<urn:km:internal:rule-data#c0> ObjectSomeValuesFrom(:r :B))"), "{out}");
        assert!(out.contains("DLSafeRule(Body(ClassAtom(:A Variable(<urn:x>)) \
            ClassAtom(<urn:km:internal:rule-data#c0> Variable(<urn:x>)) ClassAtom(:C Variable(<urn:x>))) \
            Head(ClassAtom(<http://www.w3.org/2002/07/owl#Nothing> Variable(<urn:x>))))"), "{out}");
        let plain = "Prefix(:=<urn:t#>) Ontology(<urn:t> DLSafeRule(Body(ClassAtom(:A Variable(<urn:x>))) \
            Head(ClassAtom(:B Variable(<urn:x>)))))";
        assert!(matches!(encode(plain).unwrap(), Cow::Borrowed(_)));
    }

    #[test]
    fn lone_data_variables_become_data_restrictions() {
        let _test_env = crate::test_env::read();
        let out = rewritten("DLSafeRule(Body(DataPropertyAtom(:p Variable(<urn:x>) Variable(<urn:v>)) \
            DataRangeAtom(xsd:integer Variable(<urn:v>))) Head(ClassAtom(:C Variable(<urn:x>))))");
        assert!(out.contains("Declaration(Class(<urn:km:internal:rule-data#c0>)) \
            EquivalentClasses(<urn:km:internal:rule-data#c0> DataSomeValuesFrom(:p xsd:integer)) \
            DLSafeRule(Body(ClassAtom(<urn:km:internal:rule-data#c0> Variable(<urn:x>))) \
            Head(ClassAtom(:C Variable(<urn:x>))))"), "{out}");
        let plain = rewritten("DLSafeRule(Body(DataPropertyAtom(:p Variable(<urn:x>) Variable(<urn:v>))) \
            Head(ClassAtom(:C Variable(<urn:x>))))");
        assert!(
            plain.contains("DataSomeValuesFrom(:p <http://www.w3.org/2000/01/rdf-schema#Literal>)"),
            "{plain}"
        );
    }

    #[test]
    fn joins_heads_and_builtins_are_left_alone() {
        let _test_env = crate::test_env::read();
        for body in [
            "DLSafeRule(Body(DataPropertyAtom(:p Variable(<urn:x>) Variable(<urn:v>)) DataPropertyAtom(:p Variable(<urn:y>) Variable(<urn:v>))) Head(SameIndividualAtom(Variable(<urn:x>) Variable(<urn:y>))))",
            "DLSafeRule(Body(DataPropertyAtom(:p Variable(<urn:x>) Variable(<urn:v>))) Head(DataPropertyAtom(:q Variable(<urn:x>) Variable(<urn:v>))))",
            "DLSafeRule(Body(DataPropertyAtom(:p Variable(<urn:x>) Variable(<urn:v>)) BuiltInAtom(<urn:b> Variable(<urn:v>))) Head(ClassAtom(:C Variable(<urn:x>))))",
        ] {
            let source = format!("Prefix(:=<urn:t#>) Ontology(<urn:t> {body})");
            assert!(matches!(encode(&source).unwrap(), Cow::Borrowed(_)), "{body}");
        }
    }

    #[test]
    fn multi_atom_head_with_complement_keeps_sibling_head_atoms_and_names_complement() {
        let _test_env = crate::test_env::read();
        let src = "Prefix(:=<urn:t#>) Ontology(<urn:t> \
            DLSafeRule(Body(ClassAtom(:A Variable(:x))) \
            Head(ClassAtom(ObjectComplementOf(:C) Variable(:x)) ClassAtom(:B Variable(:x)))))";
        let encoded = encode_tracked(src).unwrap().expect("rewritten");
        assert!(
            encoded.text.contains("EquivalentClasses(<urn:km:internal:rule-data#c0> ObjectComplementOf(:C))"),
            "{}",
            encoded.text
        );
        assert!(
            encoded.text.contains("Body(ClassAtom(:A Variable(:x)))"),
            "must NOT move :C into Body when Head has sibling atoms: {}",
            encoded.text
        );
        assert!(
            encoded.text.contains("Head(ClassAtom(<urn:km:internal:rule-data#c0> Variable(:x)) ClassAtom(:B Variable(:x)))"),
            "{}",
            encoded.text
        );
        assert!(encoded.fresh_classes.contains("urn:km:internal:rule-data#c0"));
    }

    #[test]
    fn collision_with_rule_data_namespace_renames_fresh_classes() {
        let _test_env = crate::test_env::read();
        let src = "Prefix(:=<urn:t#>) Ontology(<urn:t> \
            Declaration(Class(<urn:km:internal:rule-data#c0>)) \
            DLSafeRule(Body(ClassAtom(ObjectSomeValuesFrom(:r :B) Variable(:x))) \
            Head(ClassAtom(<urn:km:internal:rule-data#c0> Variable(:x)))))";
        let encoded = encode_tracked(src).unwrap().expect("rewritten");
        assert!(encoded.fresh_classes.contains("urn:km:internal:rule-data-1#c0"));
        assert!(!encoded.fresh_classes.contains("urn:km:internal:rule-data#c0"));
    }
}
