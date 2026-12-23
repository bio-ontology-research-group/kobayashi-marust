//! Tolerant repair of documents that are not OWL 2 DL (lenient mode only).
//!
//! A document that the conformance checks reject is repaired in two steps, and
//! every change is reported as a lenient note (a warning on standard error):
//!
//! 1. Annotations are removed: annotation axioms, annotation-property
//!    declarations and embedded `Annotation(...)` nodes. Annotations never
//!    affect an entailment, so the answer is unchanged.
//! 2. While the checks still reject the document, the axioms that the reported
//!    violation is attributed to are removed. The answer is then the complete
//!    answer for the remaining axioms, which is a subset of the input.
//!
//! A document the checks accept is never changed. A violation that cannot be
//! attributed to axioms leaves the document as it is, and the caller reports
//! the original error.
use std::collections::BTreeMap;

use super::{entities, expand, roles, Node};
use crate::frontend::sexpr;

/// Upper bound on repair rounds; each round removes at least one axiom.
const MAX_ROUNDS: usize = 2048;
/// Upper bound on candidate removals tried for a property-chain violation.
const MAX_CHAIN_TRIALS: usize = 400;

fn check(text: &str) -> Result<(), String> {
    match super::check_user_source(text) {
        Ok(()) | Err(super::UserSourceError::Imports) => Ok(()),
        Err(super::UserSourceError::Invalid(message)) => Err(message),
    }
}

/// Repair `text` if the conformance checks reject it. Returns the repaired
/// document, or `None` when `text` is accepted or nothing could be repaired.
pub(crate) fn repair(text: &str, notes: &mut Vec<String>) -> Option<String> {
    repair_rejected(text, notes, None)
}

/// `repair`, with the violation `check` reports for exactly `text` when the
/// caller has just obtained it (`known`), so that the check is not repeated.
pub(crate) fn repair_rejected(text: &str, notes: &mut Vec<String>, known: Option<String>) -> Option<String> {
    let first = match known {
        Some(message) => message,
        None => check(text).err()?,
    };
    let (mut current, stripped) = strip_annotations(text);
    if stripped > 0 {
        notes.push(format!(
            "ignored {stripped} annotation(s) after the input was rejected ({}); annotations do not affect reasoning",
            brief(&first)
        ));
    }
    let mut dropped: BTreeMap<String, usize> = BTreeMap::new();
    let mut total = 0usize;
    let mut declared: std::collections::BTreeSet<String> = Default::default();
    let mut punned: std::collections::BTreeSet<String> = Default::default();
    for _ in 0..MAX_ROUNDS {
        let Err(message) = check(&current) else { break };
        // A use whose declaration went with the axioms of the other kind:
        // declare it (a declaration excludes no model). A name the source
        // never declared is declared only under the full repair; in a
        // session it stays the error it was.
        if let Some(declaration) = missing_declaration(&message) {
            let Some(close) = super::super::lenient::ontology_close_offset(&current) else { break };
            if !(full_repair()
                || declare_missing()
                || punned.iter().any(|name| declaration.ends_with(&format!("(<{name}>))"))))
                || !declared.insert(declaration.clone())
            {
                break;
            }
            current.insert_str(close, &format!("\n{declaration}\n"));
            continue;
        }
        if let Some(name) = between(&message, "IRI <", "> is used with incompatible entity types") {
            punned.insert(name.to_owned());
        }
        let Some(layout) = Layout::of(&current) else { break };
        let victims = locate(&current, &layout, &message);
        if victims.is_empty() {
            break;
        }
        total += victims.len();
        *dropped.entry(class_of(&message)).or_default() += victims.len();
        current = layout.without(&current, &victims);
    }
    for (class, count) in &dropped {
        notes.push(format!("ignored {count} axiom(s) outside OWL 2 DL: {class}"));
    }
    if !declared.is_empty() {
        notes.push(format!("added {} declaration(s) for entities that were used without one", declared.len()));
    }
    if stripped == 0 && total == 0 && declared.is_empty() {
        return None;
    }
    Some(current)
}

/// `Declaration(Kind(<iri>))` for a "used as Kind but has no matching
/// declaration" message.
fn missing_declaration(message: &str) -> Option<String> {
    let rest = message.strip_suffix(" but has no matching declaration")?;
    let (name, kind) = rest.rsplit_once(" is used as ")?;
    let name = &name[name.find('<')?..];
    let inner = name.strip_prefix('<')?.strip_suffix('>')?;
    if inner.is_empty() || inner.contains(['>', '\r', '\n']) {
        return None;
    }
    matches!(kind, "Class" | "Datatype" | "ObjectProperty" | "DataProperty" | "AnnotationProperty" | "NamedIndividual")
        .then(|| format!("Declaration({kind}({name}))"))
}

/// Set by the `classify` command: declare names the source never declared,
/// and allow the attempt without built-in rules.
pub(crate) const FULL_REPAIR_ENV: &str = "KM_LENIENT_FULL_REPAIR";

pub(crate) fn full_repair() -> bool {
    std::env::var_os(FULL_REPAIR_ENV).is_some()
}

/// Set by extended `classify` modes (`--realize`, `--properties`, `--top`,
/// `--data-properties`, `--values`, `--different`): declare names the source
/// used without a `Declaration(...)` axiom (which excludes no model), without
/// enabling the class-taxonomy-only step-6b rewrites (`idle_data_properties`,
/// `closed_enumerations`, `free_datatypes`, `drop_top_object_property_tautologies`).
pub(crate) const DECLARE_MISSING_ENV: &str = "KM_LENIENT_DECLARE_MISSING";

pub(crate) fn declare_missing() -> bool {
    std::env::var_os(DECLARE_MISSING_ENV).is_some()
}

/// Set for the second attempt of a tolerant run whose rules no route could
/// process: the rewrite then leaves out the rules with SWRL built-in atoms.
pub(crate) const DROP_BUILTIN_RULES_ENV: &str = "KM_LENIENT_DROP_BUILTIN_RULES";

/// Whether `node` contains a `BuiltInAtom(...)` outside `Annotation(...)`.
fn has_builtin_atom(node: &Node<'_>) -> bool {
    match node {
        Node::Atom(_) => false,
        Node::List("Annotation", _) => false,
        Node::List("BuiltInAtom", _) => true,
        Node::List(_, children) => children.iter().any(has_builtin_atom),
    }
}

/// Whether `atom` is a recognized SQWRL query-output observer atom, accepting
/// both full `<...>` IRIs and prefixed names resolved through `prefixes`.
fn is_sqwrl_observer_atom(atom: &Node<'_>, prefixes: &BTreeMap<String, String>) -> bool {
    const PREFIX: &str = "http://sqwrl.stanford.edu/ontologies/built-ins/3.4/sqwrl.owl#";
    let Node::List("BuiltInAtom", args) = atom else { return false };
    let Some(name) = args.first().and_then(Node::as_atom) else { return false };
    let Some(iri) = super::super::iri::resolve_token(name, prefixes) else { return false };
    let Some(op) = iri.strip_prefix(PREFIX) else { return false };
    let values: Vec<_> = args.iter().skip(1).collect();
    let mut i = 0;
    let mut arity = 0;
    while i < values.len() {
        i += super::super::parse::glue_literal(&values, i).map_or(1, |(_, used)| used);
        arity += 1;
    }
    match op {
        "select" | "selectDistinct" | "orderBy" | "orderByDescending" | "columnNames" => arity > 0,
        "count" | "countDistinct" | "min" | "max" | "sum" | "avg" | "median" | "limit"
        | "first" | "last" | "firstN" | "lastN" | "notFirst" | "notLast"
        | "notFirstN" | "notLastN" | "nth" | "nthLast" | "notNth" | "notNthLast" => arity == 1,
        "nthSlice" | "nthLastSlice" | "notNthSlice" | "notNthLastSlice" => arity == 2,
        _ => false,
    }
}

/// Whether `node` is a `DLSafeRule` whose `Head` contains a non-SQWRL SWRL
/// `BuiltInAtom` (which is forbidden in SWRL / OWL 2 DL-safe rules).
fn has_head_non_observer_builtin(node: &Node<'_>, prefixes: &BTreeMap<String, String>) -> bool {
    let Node::List("DLSafeRule", args) = node else { return false };
    args.iter().any(|part| match part {
        Node::List("Head", atoms) => atoms.iter().any(|atom| {
            matches!(atom, Node::List("BuiltInAtom", _))
                && !is_sqwrl_observer_atom(atom, prefixes)
        }),
        _ => false,
    })
}

/// Remove non-DL-safe `DLSafeRule` axioms that place a non-SQWRL SWRL
/// built-in atom in the rule `Head`. Removing them before `data_rule_tables`
/// lets valid DL-safe built-in rules in the same document be evaluated
/// exactly instead of failing together as unsupported.
pub(crate) fn drop_head_builtin_rules(text: &str, notes: &mut Vec<String>) -> Option<String> {
    if !text.contains("BuiltInAtom") {
        return None;
    }
    let layout = Layout::of(text)?;
    let prefixes = super::super::iri::parse_prefixes(text).ok()?;
    let victims: Vec<usize> = (0..layout.spans.len())
        .filter(|&i| {
            parse_span(text, layout.spans[i])
                .is_some_and(|node| has_head_non_observer_builtin(&node, &prefixes))
        })
        .collect();
    if victims.is_empty() {
        return None;
    }
    notes.push(format!(
        "ignored {} non-DL-safe rule(s) with SWRL built-in atom(s) in the rule head; \
         entailments that need these rules are missing from the answer",
        victims.len()
    ));
    Some(layout.without(text, &victims))
}

/// Remove the `DLSafeRule` axioms that have a SWRL built-in atom. Such rules
/// are outside the DL-safe rules over class and property atoms; leaving one
/// out can only lose entailments, and the note says how many were left out.
pub(crate) fn drop_builtin_rules(text: &str, notes: &mut Vec<String>) -> Option<String> {
    if !text.contains("BuiltInAtom") {
        return None;
    }
    let layout = Layout::of(text)?;
    let victims: Vec<usize> = (0..layout.spans.len())
        .filter(|&i| {
            parse_span(text, layout.spans[i]).is_some_and(|node| {
                matches!(node, Node::List("DLSafeRule", _)) && has_builtin_atom(&node)
            })
        })
        .collect();
    if victims.is_empty() {
        return None;
    }
    notes.push(format!(
        "ignored {} rule(s) with SWRL built-in atoms that km could not process; \
         entailments that need these rules are missing from the answer",
        victims.len()
    ));
    Some(layout.without(text, &victims))
}

/// Extract the datatype token of the typed literal argument of a parsed
/// `DataPropertyAssertion` / `NegativeDataPropertyAssertion` node, ignoring
/// annotations and `#` comments. Returns `None` for plain or language-tagged
/// literals (which are always in the OWL 2 datatype map).
fn typed_literal_datatype<'a>(node: &Node<'a>) -> Option<&'a str> {
    let Node::List(
        "DataPropertyAssertion" | "NegativeDataPropertyAssertion",
        args,
    ) = node
    else {
        return None;
    };
    let plain: Vec<&Node<'a>> = args
        .iter()
        .filter(|arg| arg.head() != Some("Annotation"))
        .collect();
    let literal = plain.get(2)?.as_atom()?;
    if !literal.starts_with('"') {
        return None;
    }
    let suffix = plain.get(3)?.as_atom()?;
    if suffix == "^^" {
        return plain.get(4)?.as_atom();
    }
    suffix.strip_prefix("^^")
}

/// Remove the data property assertions whose value has a datatype outside
/// the OWL 2 datatype map (`xsd:time`, `xsd:date`, a user datatype without a
/// definition). Such an assertion is outside OWL 2 DL. Used on the second
/// attempt only, after the rules over data values have read these values.
pub(crate) fn drop_foreign_datatype_assertions(text: &str, notes: &mut Vec<String>) -> Option<String> {
    let layout = Layout::of(text)?;
    let prefixes = super::super::iri::parse_prefixes(text).ok()?;
    let owl2 = |datatype: &str| -> bool {
        super::super::iri::resolve_token(datatype, &prefixes)
            .is_some_and(|iri| super::datatypes::builtin(iri.as_ref()))
    };
    let mut kinds: BTreeMap<String, usize> = BTreeMap::new();
    let victims: Vec<usize> = (0..layout.spans.len())
        .filter(|&i| {
            let body = &text[layout.spans[i].0..layout.spans[i].1];
            if !(sexpr::starts_with_keyword_call(body, "DataPropertyAssertion")
                || sexpr::starts_with_keyword_call(body, "NegativeDataPropertyAssertion"))
            {
                return false;
            }
            let Some(node) = parse_span(text, layout.spans[i]) else {
                return false;
            };
            let Some(datatype) = typed_literal_datatype(&node) else {
                return false;
            };
            if owl2(datatype) {
                return false;
            }
            *kinds.entry(datatype.to_string()).or_default() += 1;
            true
        })
        .collect();
    if victims.is_empty() {
        return None;
    }
    let listed: Vec<String> = kinds.keys().take(4).cloned().collect();
    notes.push(format!(
        "ignored {} data property assertion(s) outside OWL 2 DL: the value has a datatype that is not in the \
         OWL 2 datatype map ({})",
        victims.len(), listed.join(", ")
    ));
    Some(layout.without(text, &victims))
}

fn brief(message: &str) -> String {
    let message = message.strip_prefix("invalid OWL 2 DL input: ").unwrap_or(message);
    let mut out: String = message.chars().take(160).collect();
    if out.len() < message.len() {
        out.push_str("...");
    }
    out
}

/// The violation with its entity names and literals removed, so that notes
/// group by kind of violation.
fn class_of(message: &str) -> String {
    let message = message.strip_prefix("invalid OWL 2 DL input: ").unwrap_or(message);
    let mut out = String::new();
    let mut chars = message.chars().peekable();
    while let Some(c) = chars.next() {
        match c {
            '<' => {
                for d in chars.by_ref() {
                    if d == '>' {
                        break;
                    }
                }
                out.push_str("<...>");
            }
            '"' => {
                let mut escaped = false;
                for d in chars.by_ref() {
                    if escaped {
                        escaped = false;
                    } else if d == '\\' {
                        escaped = true;
                    } else if d == '"' {
                        break;
                    }
                }
                out.push_str("\"...\"");
            }
            _ => out.push(c),
        }
    }
    out.chars().take(200).collect()
}

/// Remove annotation axioms, annotation-property declarations and embedded
/// `Annotation(...)` nodes. Returns the new text and the number removed.
pub(crate) fn strip_annotations(text: &str) -> (String, usize) {
    let base = text.as_ptr() as usize;
    let mut out = String::with_capacity(text.len());
    let mut copied = 0usize;
    let mut removed = 0usize;
    let mut depth = 0usize;
    // Depth of the children of `Ontology(`; 0 while outside it.
    let mut ontology_depth = 0usize;
    let mut tokens = sexpr::tokens(text).peekable();
    while let Some(tok) = tokens.next() {
        match tok {
            "(" => depth += 1,
            ")" => {
                depth = depth.saturating_sub(1);
                if ontology_depth > depth {
                    ontology_depth = 0;
                }
            }
            _ if tokens.peek() == Some(&"(") => {
                let start = tok.as_ptr() as usize - base;
                if tok == "Ontology" && depth == 0 {
                    ontology_depth = 1;
                    continue;
                }
                let top = ontology_depth != 0 && depth == ontology_depth;
                let mut drop = tok == "Annotation" && ontology_depth != 0
                    || top && matches!(tok, "AnnotationAssertion" | "SubAnnotationPropertyOf"
                        | "AnnotationPropertyDomain" | "AnnotationPropertyRange");
                if !drop && top && tok == "Declaration" {
                    let mut ahead = tokens.clone();
                    ahead.next();
                    // Skip the declaration's own annotations.
                    let mut inner = 0usize;
                    let mut entity = None;
                    while let Some(t) = ahead.next() {
                        if t == "(" {
                            inner += 1;
                        } else if t == ")" {
                            if inner == 0 {
                                break;
                            }
                            inner -= 1;
                        } else if inner == 0 && t != "Annotation" {
                            entity = Some(t);
                            break;
                        }
                    }
                    drop = entity == Some("AnnotationProperty");
                }
                if drop {
                    // Consume through the matching `)`.
                    let mut inner = 0usize;
                    let mut end = text.len();
                    for t in tokens.by_ref() {
                        if t == "(" {
                            inner += 1;
                        } else if t == ")" {
                            inner -= 1;
                            if inner == 0 {
                                end = t.as_ptr() as usize - base + 1;
                                break;
                            }
                        }
                    }
                    out.push_str(&text[copied..start]);
                    copied = end;
                    removed += 1;
                }
            }
            _ => {}
        }
    }
    out.push_str(&text[copied..]);
    (out, removed)
}

/// Byte spans of the children of `Ontology(...)` and the document header.
pub(crate) struct Layout {
    /// Everything before `Ontology(` (the prefix declarations).
    header_end: usize,
    pub(crate) spans: Vec<(usize, usize)>,
}

impl Layout {
    pub(crate) fn of(text: &str) -> Option<Self> {
        let base = text.as_ptr() as usize;
        let mut tokens = sexpr::tokens(text).peekable();
        let mut depth = 0usize;
        let mut header_end = None;
        let mut spans = Vec::new();
        let mut open: Option<usize> = None;
        while let Some(tok) = tokens.next() {
            let at = tok.as_ptr() as usize - base;
            match tok {
                "(" => depth += 1,
                ")" => {
                    depth = depth.checked_sub(1)?;
                    if header_end.is_some() && depth == 1 {
                        if let Some(start) = open.take() {
                            spans.push((start, at + 1));
                        }
                    }
                    if header_end.is_some() && depth == 0 {
                        break;
                    }
                }
                "Ontology" if depth == 0 && header_end.is_none() && tokens.peek() == Some(&"(") => {
                    header_end = Some(at);
                }
                _ if header_end.is_some() && depth == 1 && tokens.peek() == Some(&"(") => {
                    open = Some(at);
                }
                _ => {}
            }
        }
        Some(Self { header_end: header_end?, spans })
    }

    pub(crate) fn without(&self, text: &str, victims: &[usize]) -> String {
        let mut out = String::with_capacity(text.len());
        let mut copied = 0usize;
        for &index in victims {
            let (start, end) = self.spans[index];
            out.push_str(&text[copied..start]);
            copied = end;
        }
        out.push_str(&text[copied..]);
        out
    }

    fn mini(&self, text: &str, indexes: impl Iterator<Item = usize>) -> String {
        let mut out = String::from(&text[..self.header_end]);
        out.push_str("Ontology(\n");
        for index in indexes {
            let (start, end) = self.spans[index];
            out.push_str(&text[start..end]);
            out.push('\n');
        }
        out.push_str(")\n");
        out
    }
}

pub(crate) fn parse_span<'a>(text: &'a str, span: (usize, usize)) -> Option<Node<'a>> {
    sexpr::Parser::new(&text[span.0..span.1]).parse().ok()
}

/// Indexes (ascending) of the axioms the violation `message` is attributed to.
fn locate(text: &str, layout: &Layout, message: &str) -> Vec<usize> {
    let Ok(prefixes) = super::prefixes(text) else { return Vec::new() };
    if let Some(name) = between(message, "but ", " is non-simple") {
        let name = name.trim_start_matches("ObjectInverseOf(").trim_end_matches(')');
        let name = name.trim_start_matches('<').trim_end_matches('>');
        let victims: Vec<usize> = (0..layout.spans.len())
            .filter(|&i| {
                parse_span(text, layout.spans[i]).is_some_and(|node| requires_simple(&node, name, &prefixes))
            })
            .collect();
        if !victims.is_empty() {
            return victims;
        }
    }
    if message.contains("is used with incompatible entity types") {
        if let Some(name) = between(message, "IRI <", ">") {
            let victims = punning_victims(text, layout, name, &prefixes);
            if !victims.is_empty() {
                return victims;
            }
        }
    }
    if message.contains("irregular object-property chain hierarchy") {
        let victims = chain_victims(text, layout, &prefixes);
        if !victims.is_empty() {
            return victims;
        }
    }
    // Violations of a single axiom: test each candidate on its own. The
    // candidates are the axioms that contain a name or literal of the
    // message; when the message names nothing that occurs, every axiom.
    let keys = message_keys(message);
    let mentions = |i: usize| {
        let body = &text[layout.spans[i].0..layout.spans[i].1];
        keys.iter().any(|key| body.contains(key.as_str()))
    };
    let mut candidates: Vec<usize> = (0..layout.spans.len()).filter(|&i| mentions(i)).collect();
    if candidates.is_empty() {
        candidates = (0..layout.spans.len()).collect();
    }
    let local = |candidates: &[usize]| -> Vec<usize> {
        candidates.iter().copied()
            .filter(|&i| super::check_source_uncached(&layout.mini(text, std::iter::once(i))).is_err())
            .collect()
    };
    let victims = local(&candidates);
    if !victims.is_empty() || candidates.len() == layout.spans.len() {
        return victims;
    }
    local(&(0..layout.spans.len()).collect::<Vec<_>>())
}

fn between<'a>(message: &'a str, left: &str, right: &str) -> Option<&'a str> {
    let start = message.find(left)? + left.len();
    let end = message[start..].find(right)? + start;
    Some(&message[start..end])
}

/// Names and literals quoted in a message, as they can occur in the text.
fn message_keys(message: &str) -> Vec<String> {
    let mut keys = Vec::new();
    let mut rest = message;
    while let Some(start) = rest.find('<') {
        let Some(len) = rest[start..].find('>') else { break };
        let iri = &rest[start + 1..start + len];
        if !iri.is_empty() {
            keys.push(format!("<{iri}>"));
            // A prefixed name ends with the local part.
            if let Some(local) = iri.rsplit(['#', '/']).next().filter(|l| !l.is_empty()) {
                keys.push(format!(":{local}"));
            }
        }
        rest = &rest[start + len + 1..];
    }
    if let Some(start) = message.find('"') {
        if let Some(len) = message[start + 1..].rfind('"') {
            keys.push(message[start..start + len + 2].to_string());
        }
    }
    for word in message.split(|c: char| c.is_whitespace()) {
        if word.starts_with("_:") {
            keys.push(word.trim_end_matches([',', '.', ';']).to_string());
        }
    }
    keys
}

fn role_is(node: &Node<'_>, name: &str, prefixes: &BTreeMap<String, String>) -> bool {
    match node {
        Node::Atom(s) => expand(s, prefixes) == name,
        Node::List("ObjectInverseOf", args) if args.len() == 1 => role_is(&args[0], name, prefixes),
        _ => false,
    }
}

/// Whether `node` uses the property `name` where OWL 2 DL requires a simple
/// property (the constructs of `roles::Hierarchy::observe`).
fn requires_simple(node: &Node<'_>, name: &str, prefixes: &BTreeMap<String, String>) -> bool {
    let Node::List(kind, children) = node else { return false };
    if matches!(*kind, "Annotation" | "AnnotationAssertion") {
        return false;
    }
    let args: Vec<_> = children.iter().filter(|n| n.head() != Some("Annotation")).collect();
    let here = match (*kind, args.as_slice()) {
        ("ObjectMinCardinality" | "ObjectMaxCardinality" | "ObjectExactCardinality", [_, r, ..]) => {
            role_is(r, name, prefixes)
        }
        ("ObjectHasSelf" | "FunctionalObjectProperty" | "InverseFunctionalObjectProperty"
            | "IrreflexiveObjectProperty" | "AsymmetricObjectProperty" | "DisjointObjectProperties", _) => {
            args.iter().any(|r| role_is(r, name, prefixes))
        }
        _ => false,
    };
    here || children.iter().any(|child| requires_simple(child, name, prefixes))
}

/// Axioms that use `name` with an entity kind other than the kind most of its
/// axioms use, per group of mutually exclusive kinds.
fn punning_victims(text: &str, layout: &Layout, name: &str, prefixes: &BTreeMap<String, String>) -> Vec<usize> {
    let key_full = format!("<{name}>");
    let local = name.rsplit(['#', '/']).next().unwrap_or(name);
    let masks: Vec<(usize, u8)> = (0..layout.spans.len())
        .filter(|&i| {
            let body = &text[layout.spans[i].0..layout.spans[i].1];
            body.contains(key_full.as_str()) || (!local.is_empty() && body.contains(local))
        })
        .filter_map(|i| {
            let node = parse_span(text, layout.spans[i])?;
            let mask = entities::kinds_of(&node, name, prefixes);
            (mask != 0).then_some((i, mask))
        })
        .collect();
    let mut victims = Vec::new();
    for group in entities::EXCLUSIVE_GROUPS {
        let mut best = (0usize, 0u8);
        for &bit in group {
            // Declarations do not vote: the uses decide.
            let count = masks.iter().filter(|(i, mask)| mask & bit != 0
                && !sexpr::starts_with_keyword_call(&text[layout.spans[*i].0..layout.spans[*i].1], "Declaration")).count();
            if count > best.0 || best.1 == 0 && masks.iter().any(|(_, mask)| mask & bit != 0) {
                best = (count, bit);
            }
        }
        let present = group.iter().filter(|&&bit| masks.iter().any(|(_, mask)| mask & bit != 0)).count();
        if present < 2 {
            continue;
        }
        let losing: u8 = group.iter().filter(|&&bit| bit != best.1).fold(0, |a, b| a | b);
        victims.extend(masks.iter().filter(|(_, mask)| mask & losing != 0).map(|(i, _)| *i));
    }
    victims.sort_unstable();
    victims.dedup();
    victims
}

/// Property-chain axioms to remove so that the property hierarchy is regular:
/// the chains are added back one at a time in source order, and a chain that
/// makes the hierarchy irregular stays out. The kept set is maximal.
fn chain_victims(text: &str, layout: &Layout, prefixes: &BTreeMap<String, String>) -> Vec<usize> {
    let rbox: Vec<usize> = (0..layout.spans.len())
        .filter(|&i| {
            let body = &text[layout.spans[i].0..layout.spans[i].1];
            ["SubObjectPropertyOf", "EquivalentObjectProperties", "InverseObjectProperties",
                "SymmetricObjectProperty", "TransitiveObjectProperty"]
                .iter().any(|head| sexpr::starts_with_keyword_call(body, head))
        })
        .collect();
    let irregular = |out: &[usize]| {
        roles::check(&layout.mini(text, rbox.iter().copied().filter(|i| !out.contains(i))), prefixes)
            .is_err_and(|error| error.contains("irregular object-property chain hierarchy"))
    };
    let chains: Vec<usize> = rbox.iter().copied()
        .filter(|&i| text[layout.spans[i].0..layout.spans[i].1].contains("ObjectPropertyChain"))
        .collect();
    if chains.len() > MAX_CHAIN_TRIALS || !irregular(&[]) || irregular(&chains) {
        return Vec::new();
    }
    let mut out = chains.clone();
    for &chain in &chains {
        let without: Vec<usize> = out.iter().copied().filter(|&i| i != chain).collect();
        if !irregular(&without) {
            out = without;
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    const HEAD: &str = "Prefix(:=<http://ex.org/>)\nPrefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)\nPrefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\nPrefix(owl:=<http://www.w3.org/2002/07/owl#>)\n";

    fn repaired(body: &str) -> (String, Vec<String>) {
        let text = format!("{HEAD}Ontology(<http://ex.org/o>\n{body}\n)\n");
        let mut notes = Vec::new();
        let out = repair(&text, &mut notes).expect("repaired");
        assert_eq!(check(&out), Ok(()), "{out}");
        (out, notes)
    }

    #[test]
    fn a_valid_document_is_left_alone() {
        let text = format!("{HEAD}Ontology(<http://ex.org/o>\nDeclaration(Class(:A))\nDeclaration(Class(:B))\nSubClassOf(:A :B)\n)\n");
        let mut notes = Vec::new();
        assert!(repair(&text, &mut notes).is_none());
        assert!(notes.is_empty());
    }

    #[test]
    fn annotation_violations_are_removed_with_the_annotations() {
        let (out, notes) = repaired(
            "Declaration(Class(:A))\nDeclaration(Class(:B))\nDeclaration(ObjectProperty(:p))\nDeclaration(AnnotationProperty(:p))\n\
             AnnotationAssertion(rdf:type :A \"x\")\nAnnotationAssertion(:p :A \"bad tag\"@25 °c)\n\
             SubClassOf(Annotation(:p \"y\") :A ObjectSomeValuesFrom(:p :B))");
        assert!(!out.contains("Annotation"), "{out}");
        assert!(out.contains("SubClassOf( :A ObjectSomeValuesFrom(:p :B))"), "{out}");
        assert_eq!(notes.len(), 1, "{notes:?}");
    }

    #[test]
    fn a_number_restriction_on_a_transitive_property_is_removed() {
        let (out, notes) = repaired(
            "Declaration(Class(:A))\nDeclaration(Class(:B))\nDeclaration(ObjectProperty(:p))\nTransitiveObjectProperty(:p)\n\
             SubClassOf(:A ObjectExactCardinality(1 :p :B))\nSubClassOf(:A :B)\nAsymmetricObjectProperty(:p)");
        assert!(out.contains("TransitiveObjectProperty(:p)") && out.contains("SubClassOf(:A :B)"), "{out}");
        assert!(!out.contains("ObjectExactCardinality") && !out.contains("Asymmetric"), "{out}");
        assert!(notes.iter().any(|n| n.contains("ignored 2 axiom(s) outside OWL 2 DL")), "{notes:?}");
    }

    #[test]
    fn a_literal_outside_its_lexical_space_drops_only_its_axiom() {
        let (out, _) = repaired(
            "Declaration(Class(:A))\nDeclaration(DataProperty(:d))\nDeclaration(NamedIndividual(:a))\n\
             DataPropertyAssertion(:d :a \"1961\"^^xsd:dateTime)\nClassAssertion(:A :a)");
        assert!(!out.contains("1961") && out.contains("ClassAssertion(:A :a)"), "{out}");
    }

    #[test]
    fn object_and_data_property_punning_keeps_the_majority_use() {
        let (out, _) = repaired(
            "Declaration(Class(:A))\nDeclaration(ObjectProperty(:p))\nDeclaration(DataProperty(:p))\n\
             SubClassOf(:A ObjectSomeValuesFrom(:p :A))\nObjectPropertyDomain(:p :A)\nDataPropertyDomain(:p :A)");
        assert!(out.contains("ObjectPropertyDomain") && !out.contains("DataProperty"), "{out}");
    }

    #[test]
    fn reserved_vocabulary_in_an_axiom_drops_the_axiom() {
        let (out, _) = repaired(
            "Declaration(Class(:A))\nDeclaration(NamedIndividual(:a))\nDeclaration(NamedIndividual(:b))\n\
             ObjectPropertyAssertion(owl:differentFrom :a :b)\nClassAssertion(:A :a)");
        assert!(!out.contains("differentFrom") && out.contains("ClassAssertion(:A :a)"), "{out}");
    }

    #[test]
    fn an_irregular_chain_hierarchy_loses_one_chain() {
        let (out, _) = repaired(
            "Declaration(ObjectProperty(:p))\nDeclaration(ObjectProperty(:q))\n\
             SubObjectPropertyOf(ObjectPropertyChain(:p :q) :q)\nSubObjectPropertyOf(ObjectPropertyChain(:q :p) :p)\n\
             SubObjectPropertyOf(ObjectPropertyChain(:q :p :q) :p)");
        assert!(out.matches("ObjectPropertyChain").count() < 3, "{out}");
    }

    #[test]
    fn a_use_left_without_a_declaration_is_declared() {
        // :p is used as an object property three times and declared only as
        // a data property: the data-property axioms go, and the remaining
        // uses get their declaration.
        let (out, notes) = repaired(
            "Declaration(Class(:A))\nDeclaration(Class(:B))\nDeclaration(DataProperty(:p))\n\
             SubClassOf(:A ObjectSomeValuesFrom(:p :B))\nSubClassOf(:B ObjectSomeValuesFrom(:p :A))\n\
             ObjectPropertyDomain(:p :A)\nDataPropertyRange(:p xsd:string)");
        assert!(out.contains("Declaration(ObjectProperty(<http://ex.org/p>))"), "{out}");
        assert!(!out.contains("DataPropertyRange"), "{out}");
        assert!(out.contains("ObjectPropertyDomain(:p :A)"), "{out}");
        assert!(notes.iter().any(|n| n.starts_with("added 1 declaration")), "{notes:?}");
    }

    #[test]
    fn a_name_the_source_never_declared_stays_an_error() {
        let _test_env = crate::test_env::read();
        let text = format!("{HEAD}Ontology(<http://ex.org/o>\nDeclaration(Class(:A))\nSubClassOf(:A :B)\n)\n");
        let mut notes = Vec::new();
        assert!(repair(&text, &mut notes).is_none(), "{notes:?}");
    }

    #[test]
    fn only_rules_with_builtin_atoms_are_dropped() {
        let text = format!("{HEAD}Ontology(<http://ex.org/o>\nDeclaration(Class(:A))\n\
            DLSafeRule(Body(ClassAtom(:A Variable(:x))) Head(ClassAtom(:A Variable(:x))))\n\
            DLSafeRule(Body(DataPropertyAtom(:d Variable(:x) Variable(:v)) \
              BuiltInAtom(<http://www.w3.org/2003/11/swrlb#greaterThan> Variable(:v) \"3\"^^xsd:integer)) \
              Head(ClassAtom(:A Variable(:x))))\n)\n");
        let mut notes = Vec::new();
        let out = drop_builtin_rules(&text, &mut notes).expect("one rule dropped");
        assert_eq!(out.matches("DLSafeRule").count(), 1, "{out}");
        assert!(!out.contains("BuiltInAtom"), "{out}");
        assert!(notes[0].starts_with("ignored 1 rule(s) with SWRL built-in atoms"), "{notes:?}");
        assert!(drop_builtin_rules(&out, &mut notes).is_none());
    }

    #[test]
    fn drop_foreign_datatype_assertions_uses_parsed_prefixes_and_exact_builtin_iris() {
        let text = "Prefix ( : := <http://ex.org/> )\n\
            Prefix ( x := <http://www.w3.org/2001/XMLSchema#> )\n\
            Ontology ( <http://ex.org/o>\n\
            DataPropertyAssertion ( :p :a \"3\"^^x:integer # comment inside axiom\n )\n\
            DataPropertyAssertion ( :p :c \"5\"^^<http://www.w3.org/2001/XMLSchema#integer> # full IRI comment\n )\n\
            DataPropertyAssertion ( :p :b \"x\"^^<http://evil.org/owl#real> )\n\
            )\n";
        let mut notes = Vec::new();
        let out = drop_foreign_datatype_assertions(text, &mut notes).expect("drop evil owl#real");
        assert!(out.contains("\"3\"^^x:integer"), "must keep valid x:integer with comment: {out}");
        assert!(
            out.contains("\"5\"^^<http://www.w3.org/2001/XMLSchema#integer>"),
            "must keep valid full xsd:integer with comment: {out}"
        );
        assert!(!out.contains("http://evil.org/owl#real"), "must drop foreign datatype: {out}");
        assert_eq!(notes.len(), 1, "{notes:?}");
    }

    #[test]
    fn drop_head_builtin_rules_keeps_body_builtins_and_sqwrl_observers() {
        let text = format!("{HEAD}Prefix(sqwrl:=<http://sqwrl.stanford.edu/ontologies/built-ins/3.4/sqwrl.owl#>)\n\
            Ontology(<http://ex.org/o>\nDeclaration(Class(:A))\n\
            DLSafeRule(Body(ClassAtom(:A Variable(:x)) DataPropertyAtom(:d Variable(:x) Variable(:v)) \
              BuiltInAtom(<http://www.w3.org/2003/11/swrlb#greaterThan> Variable(:v) \"3\"^^xsd:integer)) \
              Head(ClassAtom(:A Variable(:x))))\n\
            DLSafeRule(Body(ClassAtom(:A Variable(:x))) \
              Head(BuiltInAtom(sqwrl:select Variable(:x))))\n\
            DLSafeRule(Body(ClassAtom(:A Variable(:x))) \
              Head(ClassAtom(:A Variable(:x)) BuiltInAtom(<http://www.w3.org/2003/11/swrlb#notEqual> Variable(:x) Variable(:y))))\n)\n");
        let mut notes = Vec::new();
        let out = drop_head_builtin_rules(&text, &mut notes).expect("head-builtin rule dropped");
        assert_eq!(out.matches("DLSafeRule").count(), 2, "{out}");
        assert!(out.contains("swrlb#greaterThan"), "body builtin must stay: {out}");
        assert!(out.contains("sqwrl:select"), "SQWRL observer head must stay: {out}");
        assert!(!out.contains("swrlb#notEqual"), "non-observer head builtin must be dropped: {out}");
        assert!(notes[0].starts_with("ignored 1 non-DL-safe rule(s)"), "{notes:?}");
        assert!(drop_head_builtin_rules(&out, &mut notes).is_none());
    }
}
