//! Exact source-level expansion of OWL 2 `DatatypeDefinition(D R)` axioms.
//!
//! In OWL 2 DL (Structural Specification §9.4 & §11.2), a `DatatypeDefinition`
//! defines a non-builtin datatype IRI `D` to denote the exact value space of
//! the data range `R`, acyclically, with at most one definition per `D`, and
//! `D` cannot be the base of a `DatatypeRestriction`.
//!
//! Expanding `DatatypeDefinition` at the source level (after spelling
//! canonicalization and before streaming parse / profiling / normalization)
//! ensures that every position a data range can occur — direct restrictions,
//! `DataPropertyRange`, qualified data cardinalities, `DataComplementOf`,
//! `DataIntersectionOf`, `DataUnionOf`, arbitrary nesting, chained definitions
//! referencing other defined datatypes, and `DLSafeRule` `DataRangeAtom` —
//! receives the exact expanded data range, and every downstream observer
//! (`data_ranges`, `data_abox`, `profile`, `parse`, `vocabulary`, `bridge`)
//! sees one consistent ontology.
//!
//! Invalid or unexpandable inputs (cyclic definitions, conflicting multiple
//! definitions, redefining a built-in/reserved datatype, restricting a defined
//! datatype with facets, literals typed by a defined datatype, malformed
//! definitions, or exponential DAG expansion exceeding the safety cap) are
//! refused with `Err(...)`, never silently dropped or weakened.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

use super::conformance::datatypes::builtin as is_builtin_datatype;
use super::parse::{glue_literal, strip_annotations};
use super::sexpr::{tokens, Node, Parser};

const STANDARD_PREFIXES: [(&str, &str); 4] = [
    ("owl", "http://www.w3.org/2002/07/owl#"),
    ("rdf", "http://www.w3.org/1999/02/22-rdf-syntax-ns#"),
    ("rdfs", "http://www.w3.org/2000/01/rdf-schema#"),
    ("xsd", "http://www.w3.org/2001/XMLSchema#"),
];

const RESERVED_NAMESPACES: [&str; 4] = [
    "http://www.w3.org/2001/XMLSchema#",
    "http://www.w3.org/2002/07/owl#",
    "http://www.w3.org/2000/01/rdf-schema#",
    "http://www.w3.org/1999/02/22-rdf-syntax-ns#",
];

const MAX_EXPANSION_DEPTH: usize = 64;
const MAX_SINGLE_EXPANDED_BYTES: usize = 1 << 20;
const MAX_TOTAL_EXPANDED_BYTES: usize = 16 << 20;

struct Spans<'a> {
    text: &'a str,
}

impl<'a> Spans<'a> {
    fn offset(&self, token: &str) -> Result<usize, String> {
        let start = (token.as_ptr() as usize)
            .checked_sub(self.text.as_ptr() as usize)
            .ok_or("datatype-definition rewrite: foreign token")?;
        if self.text.get(start..start + token.len()) != Some(token) {
            return Err("datatype-definition rewrite: invalid token range".into());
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
                    depth = depth
                        .checked_sub(1)
                        .ok_or("datatype-definition rewrite: unbalanced list")?;
                    if depth == 0 {
                        return Ok((start, self.offset(token)? + 1));
                    }
                }
                _ if depth == 0 => {
                    return Err("datatype-definition rewrite: list without arguments".into());
                }
                _ => {}
            }
        }
        Err("datatype-definition rewrite: unterminated list".into())
    }

    fn node(&self, node: &Node<'a>) -> Result<(usize, usize), String> {
        match node {
            Node::Atom(token) => {
                let start = self.offset(token)?;
                Ok((start, start + token.len()))
            }
            Node::List(head, _) if !head.is_empty() => self.list(head),
            Node::List(..) => Err("datatype-definition rewrite: anonymous list in data range".into()),
        }
    }
}

fn expand_iri(token: &str, prefixes: &BTreeMap<String, String>) -> String {
    if let Some(full) = token.strip_prefix('<').and_then(|s| s.strip_suffix('>')) {
        return full.to_string();
    }
    if let Some((prefix, local)) = token.split_once(':') {
        if let Some(ns) = prefixes.get(prefix) {
            return format!("{ns}{local}");
        }
    }
    token.to_string()
}

fn canonical_range(node: &Node<'_>, prefixes: &BTreeMap<String, String>) -> String {
    match node {
        Node::Atom(name) => expand_iri(name, prefixes),
        Node::List(head, args) => {
            let mut parts: Vec<String> = args
                .iter()
                .map(|arg| canonical_range(arg, prefixes))
                .collect();
            if matches!(*head, "DataUnionOf" | "DataIntersectionOf") {
                parts.sort();
                parts.dedup();
            }
            format!("{head}({})", parts.join(" "))
        }
    }
}

fn check_literal_datatype(
    literal: &str,
    defs: &BTreeMap<String, (String, usize)>,
    prefixes: &BTreeMap<String, String>,
) -> Result<(), String> {
    let Some(close) = literal.rfind('"') else {
        return Ok(());
    };
    let Some(dt_tok) = literal[close + 1..].strip_prefix("^^") else {
        return Ok(());
    };
    let dt_iri = expand_iri(dt_tok, prefixes);
    if defs.contains_key(&dt_iri) {
        return Err(format!(
            "datatype definition: literal cannot use defined datatype <{dt_iri}>"
        ));
    }
    Ok(())
}

fn check_glued_literals(
    args: &[&Node<'_>],
    start: usize,
    defs: &BTreeMap<String, (String, usize)>,
    prefixes: &BTreeMap<String, String>,
) -> Result<(), String> {
    let mut i = start;
    while i < args.len() {
        if let Some((lit, used)) = glue_literal(args, i) {
            check_literal_datatype(&lit, defs, prefixes)?;
            i += used;
        } else {
            i += 1;
        }
    }
    Ok(())
}

fn any_atom_is_defined(
    node: &Node<'_>,
    defs: &BTreeMap<String, (String, usize)>,
    prefixes: &BTreeMap<String, String>,
) -> bool {
    match node {
        Node::Atom(tok) => {
            if let Some(dt) = tok.strip_prefix("^^") {
                defs.contains_key(&expand_iri(dt, prefixes))
            } else {
                defs.contains_key(&expand_iri(tok, prefixes))
            }
        }
        Node::List("Annotation", _) => false,
        Node::List(_, args) => args.iter().any(|a| any_atom_is_defined(a, defs, prefixes)),
    }
}

fn resolve_defined<'a>(
    iri: &str,
    axioms: &[Node<'a>],
    defs: &BTreeMap<String, (String, usize)>,
    prefixes: &BTreeMap<String, String>,
    visiting: &mut BTreeSet<String>,
    resolved: &mut BTreeMap<String, String>,
    depth: usize,
) -> Result<String, String> {
    if let Some(done) = resolved.get(iri) {
        return Ok(done.clone());
    }
    if depth > MAX_EXPANSION_DEPTH {
        return Err(format!(
            "datatype definition expansion exceeded maximum depth ({MAX_EXPANSION_DEPTH}) at <{iri}>"
        ));
    }
    if !visiting.insert(iri.to_string()) {
        return Err(format!(
            "invalid OWL 2 DL input: cyclic datatype definition involving <{iri}>"
        ));
    }
    let &(_, axiom_idx) = defs
        .get(iri)
        .ok_or_else(|| format!("datatype definition: missing definition for <{iri}>"))?;
    let Node::List("DatatypeDefinition", raw_args) = &axioms[axiom_idx] else {
        return Err("datatype definition: internal index mismatch".into());
    };
    let logical = strip_annotations(raw_args);
    let rhs = logical
        .get(1)
        .copied()
        .ok_or("datatype definition: missing right-hand side")?;
    let expanded = expand_data_range(rhs, axioms, defs, prefixes, visiting, resolved, depth + 1)?;
    visiting.remove(iri);
    if expanded.len() > MAX_SINGLE_EXPANDED_BYTES {
        return Err(format!(
            "datatype definition expansion for <{iri}> exceeds size limit"
        ));
    }
    resolved.insert(iri.to_string(), expanded.clone());
    Ok(expanded)
}

fn expand_data_range<'a>(
    node: &Node<'a>,
    axioms: &[Node<'a>],
    defs: &BTreeMap<String, (String, usize)>,
    prefixes: &BTreeMap<String, String>,
    visiting: &mut BTreeSet<String>,
    resolved: &mut BTreeMap<String, String>,
    depth: usize,
) -> Result<String, String> {
    if depth > MAX_EXPANSION_DEPTH {
        return Err(format!(
            "datatype definition expansion exceeded maximum depth ({MAX_EXPANSION_DEPTH})"
        ));
    }
    match node {
        Node::Atom(token) => {
            let iri = expand_iri(token, prefixes);
            if defs.contains_key(&iri) {
                resolve_defined(&iri, axioms, defs, prefixes, visiting, resolved, depth)
            } else {
                Ok((*token).to_string())
            }
        }
        Node::List("DataComplementOf", args) => {
            if args.len() != 1 {
                return Err("datatype definition: malformed DataComplementOf".into());
            }
            let inner = expand_data_range(
                &args[0],
                axioms,
                defs,
                prefixes,
                visiting,
                resolved,
                depth + 1,
            )?;
            let out = format!("DataComplementOf({inner})");
            if out.len() > MAX_SINGLE_EXPANDED_BYTES {
                return Err("datatype definition expansion exceeds size limit".into());
            }
            Ok(out)
        }
        Node::List(head @ ("DataIntersectionOf" | "DataUnionOf"), args) => {
            if args.len() < 2 {
                return Err(format!("datatype definition: malformed {head}"));
            }
            let mut out = String::from(*head);
            out.push('(');
            for (i, arg) in args.iter().enumerate() {
                if i > 0 {
                    out.push(' ');
                }
                let expanded =
                    expand_data_range(arg, axioms, defs, prefixes, visiting, resolved, depth + 1)?;
                out.push_str(&expanded);
                if out.len() > MAX_SINGLE_EXPANDED_BYTES {
                    return Err("datatype definition expansion exceeds size limit".into());
                }
            }
            out.push(')');
            Ok(out)
        }
        Node::List("DataOneOf", args) => {
            if args.is_empty() {
                return Err("datatype definition: empty DataOneOf".into());
            }
            let refs: Vec<&Node<'a>> = args.iter().collect();
            let mut parts = Vec::new();
            let mut i = 0;
            while i < refs.len() {
                let Some((lit, used)) = glue_literal(&refs, i) else {
                    return Err("datatype definition: non-literal member in DataOneOf".into());
                };
                check_literal_datatype(&lit, defs, prefixes)?;
                parts.push(lit);
                i += used;
            }
            Ok(format!("DataOneOf({})", parts.join(" ")))
        }
        Node::List("DatatypeRestriction", args) => {
            let Some(base) = args.first().and_then(|n| n.as_atom()) else {
                return Err("datatype definition: malformed DatatypeRestriction base".into());
            };
            let base_iri = expand_iri(base, prefixes);
            if defs.contains_key(&base_iri) {
                return Err(format!(
                    "invalid OWL 2 DL input: defined datatype <{base_iri}> supports no facets and cannot be the base of DatatypeRestriction"
                ));
            }
            let refs: Vec<&Node<'a>> = args.iter().collect();
            let mut parts = vec![base.to_string()];
            let mut i = 1;
            while i < refs.len() {
                let Some(facet) = refs[i].as_atom() else {
                    return Err("datatype definition: malformed DatatypeRestriction facet".into());
                };
                let Some((lit, used)) = glue_literal(&refs, i + 1) else {
                    return Err("datatype definition: malformed DatatypeRestriction value".into());
                };
                check_literal_datatype(&lit, defs, prefixes)?;
                parts.push(facet.to_string());
                parts.push(lit);
                i += 1 + used;
            }
            Ok(format!("DatatypeRestriction({})", parts.join(" ")))
        }
        Node::List(other, _) => Err(format!(
            "datatype definition: unsupported data range constructor `{other}`"
        )),
    }
}

fn range_mentions_defined(
    node: &Node<'_>,
    defs: &BTreeMap<String, (String, usize)>,
    prefixes: &BTreeMap<String, String>,
) -> Result<bool, String> {
    match node {
        Node::Atom(tok) => Ok(defs.contains_key(&expand_iri(tok, prefixes))),
        Node::List("DataComplementOf", args) => {
            if args.len() != 1 {
                return Err("datatype definition: malformed DataComplementOf".into());
            }
            range_mentions_defined(&args[0], defs, prefixes)
        }
        Node::List(head @ ("DataIntersectionOf" | "DataUnionOf"), args) => {
            if args.len() < 2 {
                return Err(format!("datatype definition: malformed {head}"));
            }
            let mut any = false;
            for arg in args {
                any |= range_mentions_defined(arg, defs, prefixes)?;
            }
            Ok(any)
        }
        Node::List("DataOneOf", args) => {
            let refs: Vec<&Node<'_>> = args.iter().collect();
            check_glued_literals(&refs, 0, defs, prefixes)?;
            Ok(false)
        }
        Node::List("DatatypeRestriction", args) => {
            if let Some(base) = args.first().and_then(|n| n.as_atom()) {
                let base_iri = expand_iri(base, prefixes);
                if defs.contains_key(&base_iri) {
                    return Err(format!(
                        "invalid OWL 2 DL input: defined datatype <{base_iri}> supports no facets and cannot be the base of DatatypeRestriction"
                    ));
                }
            }
            let refs: Vec<&Node<'_>> = args.iter().collect();
            check_glued_literals(&refs, 1, defs, prefixes)?;
            Ok(false)
        }
        Node::List(other, _) => {
            if any_atom_is_defined(node, defs, prefixes) {
                Err(format!(
                    "datatype definition: unsupported data range constructor `{other}`"
                ))
            } else {
                Ok(false)
            }
        }
    }
}

struct Rewriter<'a, 'b> {
    spans: &'b Spans<'a>,
    axioms: &'b [Node<'a>],
    defs: &'b BTreeMap<String, (String, usize)>,
    prefixes: &'b BTreeMap<String, String>,
    resolved: &'b mut BTreeMap<String, String>,
    edits: &'b mut Vec<(usize, usize, String)>,
    added_bytes: usize,
}

impl<'a, 'b> Rewriter<'a, 'b> {
    fn rewrite_data_range(&mut self, node: &Node<'a>) -> Result<(), String> {
        if !range_mentions_defined(node, self.defs, self.prefixes)? {
            return Ok(());
        }
        let (start, end) = self.spans.node(node)?;
        let mut visiting = BTreeSet::new();
        let expanded = expand_data_range(
            node,
            self.axioms,
            self.defs,
            self.prefixes,
            &mut visiting,
            self.resolved,
            0,
        )?;
        self.added_bytes = self.added_bytes.saturating_add(expanded.len());
        if self.added_bytes > MAX_TOTAL_EXPANDED_BYTES {
            return Err("datatype definition expansion exceeds total document size limit".into());
        }
        self.edits.push((start, end, expanded));
        Ok(())
    }

    fn walk_class(&mut self, node: &Node<'a>) -> Result<(), String> {
        let Node::List(head, args) = node else {
            return Ok(());
        };
        match *head {
            "ObjectIntersectionOf" | "ObjectUnionOf" | "ObjectComplementOf" => {
                for arg in args {
                    self.walk_class(arg)?;
                }
            }
            "ObjectSomeValuesFrom" | "ObjectAllValuesFrom" => {
                if let Some(filler) = args.get(1) {
                    self.walk_class(filler)?;
                }
            }
            "ObjectMinCardinality" | "ObjectMaxCardinality" | "ObjectExactCardinality" => {
                if let Some(filler) = args.get(2) {
                    self.walk_class(filler)?;
                }
            }
            "ObjectOneOf" | "ObjectHasValue" | "ObjectHasSelf" => {}
            "DataSomeValuesFrom" | "DataAllValuesFrom" => {
                let Some(range) = args.last().filter(|_| args.len() >= 2) else {
                    return Err(format!("datatype definition: malformed {head}"));
                };
                self.rewrite_data_range(range)?;
            }
            "DataMinCardinality" | "DataMaxCardinality" | "DataExactCardinality" => {
                if let Some(range) = args.get(2) {
                    self.rewrite_data_range(range)?;
                }
            }
            "DataHasValue" => {
                let refs: Vec<&Node<'a>> = args.iter().collect();
                check_glued_literals(&refs, 1, self.defs, self.prefixes)?;
            }
            other => {
                if any_atom_is_defined(node, self.defs, self.prefixes) {
                    return Err(format!(
                        "datatype definition: defined datatype used in unsupported class construct `{other}`"
                    ));
                }
            }
        }
        Ok(())
    }

    fn walk_rule_atom(&mut self, node: &Node<'a>) -> Result<(), String> {
        let Node::List(head, raw) = node else {
            return Ok(());
        };
        let args = strip_annotations(raw);
        match *head {
            "ClassAtom" => {
                if let Some(cls) = args.first() {
                    self.walk_class(cls)?;
                }
            }
            "DataRangeAtom" => {
                let Some(range) = args.first() else {
                    return Err("datatype definition: malformed DataRangeAtom".into());
                };
                self.rewrite_data_range(range)?;
                check_glued_literals(&args, 1, self.defs, self.prefixes)?;
            }
            "DataPropertyAtom" => {
                check_glued_literals(&args, 2, self.defs, self.prefixes)?;
            }
            "BuiltInAtom" => {
                check_glued_literals(&args, 1, self.defs, self.prefixes)?;
            }
            "ObjectPropertyAtom" | "SameIndividualAtom" | "DifferentIndividualsAtom" => {}
            other => {
                if any_atom_is_defined(node, self.defs, self.prefixes) {
                    return Err(format!(
                        "datatype definition: defined datatype used in unsupported rule atom `{other}`"
                    ));
                }
            }
        }
        Ok(())
    }

    fn walk_axiom(&mut self, node: &Node<'a>) -> Result<(), String> {
        let Node::List(head, raw) = node else {
            return Ok(());
        };
        if matches!(
            *head,
            "Annotation"
                | "AnnotationAssertion"
                | "SubAnnotationPropertyOf"
                | "AnnotationPropertyDomain"
                | "AnnotationPropertyRange"
                | "Declaration"
                | "Import"
                | "DatatypeDefinition"
        ) {
            return Ok(());
        }
        let args = strip_annotations(raw);
        match *head {
            "SubClassOf" | "EquivalentClasses" | "DisjointClasses" | "DisjointUnion" => {
                for arg in args {
                    self.walk_class(arg)?;
                }
            }
            "ObjectPropertyDomain" | "ObjectPropertyRange" | "DataPropertyDomain" => {
                if let Some(cls) = args.get(1) {
                    self.walk_class(cls)?;
                }
            }
            "ClassAssertion" | "HasKey" => {
                if let Some(cls) = args.first() {
                    self.walk_class(cls)?;
                }
            }
            "DataPropertyRange" => {
                let Some(range) = args.get(1) else {
                    return Err("datatype definition: malformed DataPropertyRange".into());
                };
                self.rewrite_data_range(range)?;
            }
            "DataPropertyAssertion" | "NegativeDataPropertyAssertion" => {
                check_glued_literals(&args, 2, self.defs, self.prefixes)?;
            }
            "DLSafeRule" => {
                for part in args {
                    if let Node::List("Body" | "Head", atoms) = part {
                        for atom in strip_annotations(atoms) {
                            self.walk_rule_atom(atom)?;
                        }
                    }
                }
            }
            "SubObjectPropertyOf"
            | "EquivalentObjectProperties"
            | "DisjointObjectProperties"
            | "InverseObjectProperties"
            | "FunctionalObjectProperty"
            | "InverseFunctionalObjectProperty"
            | "ReflexiveObjectProperty"
            | "IrreflexiveObjectProperty"
            | "SymmetricObjectProperty"
            | "AsymmetricObjectProperty"
            | "TransitiveObjectProperty"
            | "SubDataPropertyOf"
            | "EquivalentDataProperties"
            | "DisjointDataProperties"
            | "FunctionalDataProperty"
            | "ObjectPropertyAssertion"
            | "NegativeObjectPropertyAssertion"
            | "SameIndividual"
            | "DifferentIndividuals" => {}
            other => {
                if any_atom_is_defined(node, self.defs, self.prefixes) {
                    return Err(format!(
                        "datatype definition: defined datatype used in unsupported axiom `{other}`"
                    ));
                }
            }
        }
        Ok(())
    }
}

/// Expand every `DatatypeDefinition(D R)` in every data-range position of an
/// OWL 2 functional-syntax document and remove the `DatatypeDefinition` axioms.
/// Documents without `DatatypeDefinition` are returned borrowed and unchanged.
pub fn encode(text: &str) -> Result<Cow<'_, str>, String> {
    if !text.contains("DatatypeDefinition") {
        return Ok(Cow::Borrowed(text));
    }
    let mut parser = Parser::new(text);
    let mut prefixes: BTreeMap<String, String> = STANDARD_PREFIXES
        .iter()
        .map(|(k, v)| ((*k).to_string(), (*v).to_string()))
        .collect();
    while parser.peek() == Some("Prefix") {
        let Node::List("Prefix", args) = parser.parse()? else {
            return Err("datatype-definition rewrite: malformed Prefix".into());
        };
        let parts: Option<Vec<&str>> = args.iter().map(Node::as_atom).collect();
        let def = parts
            .ok_or("datatype-definition rewrite: non-atom Prefix")?
            .concat();
        if let Some((prefix, value)) = def.split_once(":=") {
            if let Some(iri) = value.strip_prefix('<').and_then(|v| v.strip_suffix('>')) {
                prefixes.insert(prefix.to_string(), iri.to_string());
            }
        }
    }
    if parser.next_tok() != Some("Ontology") || parser.next_tok() != Some("(") {
        return Ok(Cow::Borrowed(text));
    }
    let mut axioms: Vec<Node<'_>> = Vec::new();
    loop {
        match parser.peek() {
            None => return Err("datatype-definition rewrite: unterminated Ontology".into()),
            Some(")") => break,
            Some(_) => axioms.push(parser.parse()?),
        }
    }

    let spans = Spans { text };
    let mut defs: BTreeMap<String, (String, usize)> = BTreeMap::new();
    let mut edits: Vec<(usize, usize, String)> = Vec::new();

    for (idx, axiom) in axioms.iter().enumerate() {
        let Node::List(head @ "DatatypeDefinition", raw_args) = axiom else {
            continue;
        };
        let logical = strip_annotations(raw_args);
        let [Node::Atom(dt_tok), range_node] = logical.as_slice() else {
            return Err("invalid OWL 2 DL input: malformed DatatypeDefinition axiom".into());
        };
        let dt_iri = expand_iri(dt_tok, &prefixes);
        if is_builtin_datatype(&dt_iri) {
            return Err(format!(
                "invalid OWL 2 DL input: datatype definition redefines built-in <{dt_iri}>"
            ));
        }
        if RESERVED_NAMESPACES.iter().any(|ns| dt_iri.starts_with(ns)) {
            return Err(format!(
                "invalid OWL 2 DL input: custom datatype <{dt_iri}> uses reserved vocabulary"
            ));
        }
        let canon = canonical_range(range_node, &prefixes);
        if let Some((existing, _)) = defs.get(&dt_iri) {
            if existing != &canon {
                return Err(format!(
                    "invalid OWL 2 DL input: datatype <{dt_iri}> has multiple definitions"
                ));
            }
        } else {
            defs.insert(dt_iri, (canon, idx));
        }
        let (start, end) = spans.list(head)?;
        edits.push((start, end, String::new()));
    }

    if defs.is_empty() {
        return Ok(Cow::Borrowed(text));
    }

    // Validate and resolve every definition transitively (catches cycles,
    // facet restrictions on defined datatypes, invalid nested forms, and
    // exponential DAGs even on unused definitions).
    let mut resolved: BTreeMap<String, String> = BTreeMap::new();
    let def_iris: Vec<String> = defs.keys().cloned().collect();
    for iri in &def_iris {
        let mut visiting = BTreeSet::new();
        resolve_defined(iri, &axioms, &defs, &prefixes, &mut visiting, &mut resolved, 0)?;
    }

    // Rewrite every data-range position across all remaining axioms.
    let mut rewriter = Rewriter {
        spans: &spans,
        axioms: &axioms,
        defs: &defs,
        prefixes: &prefixes,
        resolved: &mut resolved,
        edits: &mut edits,
        added_bytes: 0,
    };
    for axiom in &axioms {
        rewriter.walk_axiom(axiom)?;
    }

    let added_bytes = rewriter.added_bytes;

    edits.sort_by_key(|(start, _, _)| *start);
    let mut out = String::with_capacity(text.len() + added_bytes);
    let mut copied = 0usize;
    for (start, end, replacement) in edits {
        if start < copied || end < start || end > text.len() {
            return Err("datatype-definition rewrite: overlapping or out-of-bounds edit".into());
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

    fn doc(body: &str) -> String {
        format!(
            "Prefix(:=<http://ex.org/#>)\n\
             Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n\
             Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n\
             Ontology(<http://ex.org/o>\n{body}\n)"
        )
    }

    #[test]
    fn expands_nested_and_complex_data_ranges_everywhere() {
        let src = doc(r#"
            DatatypeDefinition(:Pos DatatypeRestriction(owl:real xsd:minInclusive "0"^^xsd:integer))
            DatatypeDefinition(:Unit DataIntersectionOf(:Pos DatatypeRestriction(owl:real xsd:maxInclusive "1"^^xsd:integer)))
            DatatypeDefinition(:NotUnit DataComplementOf(:Unit))
            SubClassOf(:A DataSomeValuesFrom(:p DataComplementOf(:Unit)))
            SubClassOf(:B DataAllValuesFrom(:p DataIntersectionOf(:Unit xsd:string)))
            SubClassOf(:C DataExactCardinality(2 :p DataUnionOf(:NotUnit xsd:boolean)))
            DataPropertyRange(:p DataIntersectionOf(:Pos :Unit))
            DLSafeRule(Body(DataRangeAtom(:Unit Variable(:x))) Head(ClassAtom(:A Variable(:x))))
        "#);
        let out = encode(&src).unwrap().into_owned();
        assert!(!out.contains("DatatypeDefinition"));
        assert!(!out.contains(":Pos"));
        assert!(!out.contains(":Unit"));
        assert!(!out.contains(":NotUnit"));
        assert!(out.contains(r#"DataComplementOf(DataIntersectionOf(DatatypeRestriction(owl:real xsd:minInclusive "0"^^xsd:integer) DatatypeRestriction(owl:real xsd:maxInclusive "1"^^xsd:integer)))"#));
        assert!(out.contains(r#"DataUnionOf(DataComplementOf(DataIntersectionOf(DatatypeRestriction(owl:real xsd:minInclusive "0"^^xsd:integer) DatatypeRestriction(owl:real xsd:maxInclusive "1"^^xsd:integer))) xsd:boolean)"#));
        assert!(out.contains(r#"DataRangeAtom(DataIntersectionOf(DatatypeRestriction(owl:real xsd:minInclusive "0"^^xsd:integer) DatatypeRestriction(owl:real xsd:maxInclusive "1"^^xsd:integer)) Variable(:x))"#));
    }

    #[test]
    fn refuses_cycles_conflicts_and_restricted_defined_datatypes() {
        for bad in [
            "DatatypeDefinition(:A :A)",
            "DatatypeDefinition(:A DataComplementOf(:B)) DatatypeDefinition(:B DataUnionOf(:A xsd:string))",
            "DatatypeDefinition(:A xsd:integer) DatatypeDefinition(:A xsd:string)",
            "DatatypeDefinition(xsd:integer xsd:string)",
            r#"DatatypeDefinition(:A xsd:integer) SubClassOf(:C DataSomeValuesFrom(:p DatatypeRestriction(:A xsd:minInclusive "0"^^xsd:integer)))"#,
            r#"DatatypeDefinition(:A xsd:integer) SubClassOf(:C DataHasValue(:p "1"^^:A))"#,
        ] {
            let src = doc(bad);
            assert!(encode(&src).is_err(), "expected refusal for: {bad}");
        }
    }

    #[test]
    fn preserves_punned_property_or_individual_names() {
        let src = doc(r#"
            DatatypeDefinition(:Foo xsd:integer)
            SubClassOf(:A DataSomeValuesFrom(:Foo DataComplementOf(:Foo)))
            ClassAssertion(:A :Foo)
        "#);
        let out = encode(&src).unwrap().into_owned();
        assert!(out.contains("DataSomeValuesFrom(:Foo DataComplementOf(xsd:integer))"));
        assert!(out.contains("ClassAssertion(:A :Foo)"));
    }

    #[test]
    fn no_definition_stays_borrowed() {
        let src = doc("SubClassOf(:A DataSomeValuesFrom(:p xsd:integer))");
        assert!(matches!(encode(&src).unwrap(), Cow::Borrowed(_)));
    }
}
