//! Collision-free internal IRI namespace allocation for source rewrites.
//!
//! Source rewrites that introduce fresh classes, roles, individuals, or rule
//! variables must never collide with any entity IRI in the user's ontology,
//! regardless of whether the user writes the IRI in `<...>` form, through a
//! `Prefix(...)` declaration, or with `PN_LOCAL_ESC` backslash escapes.

use std::borrow::Cow;
use std::collections::BTreeSet;

use super::sexpr::{tokens, Node, Parser};

const STANDARD_PREFIXES: &[(&str, &str)] = &[
    ("owl", "http://www.w3.org/2002/07/owl#"),
    ("rdf", "http://www.w3.org/1999/02/22-rdf-syntax-ns#"),
    ("rdfs", "http://www.w3.org/2000/01/rdf-schema#"),
    ("xsd", "http://www.w3.org/2001/XMLSchema#"),
    ("xml", "http://www.w3.org/XML/1998/namespace"),
];

/// Parse `Prefix(p:=<base>)` declarations from the header of an OFN document,
/// appending the standard OWL/RDF/RDFS/XSD/XML prefixes as fallbacks.
pub(crate) fn parse_prefixes(text: &str) -> Vec<(String, String)> {
    let mut prefixes: Vec<(String, String)> = Vec::new();
    let mut parser = Parser::new(text);
    while parser.peek() == Some("Prefix") {
        let Ok(Node::List(_, args)) = parser.parse() else {
            break;
        };
        let Some(parts): Option<Vec<&str>> = args.iter().map(Node::as_atom).collect() else {
            continue;
        };
        let decl = parts.concat();
        if let Some((prefix, value)) = decl.split_once(":=") {
            if let Some(iri) = value.strip_prefix('<').and_then(|v| v.strip_suffix('>')) {
                prefixes.push((prefix.to_string(), iri.to_string()));
            }
        }
    }
    for &(pfx, ns) in STANDARD_PREFIXES {
        if !prefixes.iter().any(|(p, _)| p == pfx) {
            prefixes.push((pfx.to_string(), ns.to_string()));
        }
    }
    prefixes
}

fn unescape_local(local: &str) -> Cow<'_, str> {
    if !local.contains('\\') {
        return Cow::Borrowed(local);
    }
    let mut out = String::with_capacity(local.len());
    let mut chars = local.chars();
    while let Some(ch) = chars.next() {
        if ch == '\\' {
            if let Some(escaped) = chars.next() {
                out.push(escaped);
            }
        } else {
            out.push(ch);
        }
    }
    Cow::Owned(out)
}

/// Expand a `<FullIRI>` or `prefix:local` token to its full IRI string
/// (without angle brackets). Returns `None` for literals, blank nodes,
/// datatype/language suffixes, or undeclared prefixes.
pub(crate) fn expand_token(tok: &str, prefixes: &[(String, String)]) -> Option<String> {
    let raw = tok.trim();
    if let Some(iri) = raw.strip_prefix('<').and_then(|s| s.strip_suffix('>')) {
        return Some(iri.to_string());
    }
    if raw.is_empty()
        || raw.starts_with(['"', '@'])
        || raw.starts_with("_:")
        || raw.starts_with("^^")
    {
        return None;
    }
    let (pfx, local) = raw.split_once(':')?;
    if local.starts_with('=') {
        return None;
    }
    let (_, base) = prefixes.iter().find(|(p, _)| p == pfx)?;
    Some(format!("{base}{}", unescape_local(local)))
}

fn prefix_could_touch_stem(prefixes: &[(String, String)], stem: &str) -> bool {
    prefixes
        .iter()
        .any(|(_, base)| !base.is_empty() && (stem.starts_with(base.as_str()) || base.starts_with(stem)))
}

/// Collect every full IRI in `text` (from both `<...>` and prefix-expanded
/// tokens) that starts with `stem`. Fast-returns an empty set without scanning
/// tokens when neither `text` nor any prefix declaration can reach `stem`.
pub(crate) fn used_full_iris_with_prefix(text: &str, stem: &str) -> BTreeSet<String> {
    let prefixes = parse_prefixes(text);
    if !text.contains(stem) && !prefix_could_touch_stem(&prefixes, stem) {
        return BTreeSet::new();
    }
    let mut used = BTreeSet::new();
    for (_, base) in &prefixes {
        if base.starts_with(stem) {
            used.insert(base.clone());
        }
    }
    for tok in tokens(text) {
        if let Some(full) = expand_token(tok, &prefixes) {
            if full.starts_with(stem) {
                used.insert(full);
            }
        }
    }
    used
}

/// Allocate a namespace `{stem}{sep}` (or `{stem}-{n}{sep}` on collision)
/// guaranteed not to collide with any raw substring, prefix base, or
/// prefix-expanded IRI anywhere in `text`.
pub(crate) fn fresh_namespace(text: &str, stem: &str, sep: &str) -> String {
    let prefixes = parse_prefixes(text);
    if !text.contains(stem) && !prefix_could_touch_stem(&prefixes, stem) {
        return format!("{stem}{sep}");
    }
    let mut used = BTreeSet::new();
    for (_, base) in &prefixes {
        if base.starts_with(stem) {
            used.insert(base.clone());
        }
    }
    for tok in tokens(text) {
        if let Some(full) = expand_token(tok, &prefixes) {
            if full.starts_with(stem) {
                used.insert(full);
            }
        }
    }
    for nonce in 0u64.. {
        let stem_cand = if nonce == 0 {
            stem.to_string()
        } else {
            format!("{stem}-{nonce}")
        };
        let cand = format!("{stem_cand}{sep}");
        let collides = text.contains(&cand)
            || text.contains(&stem_cand)
            || used
                .iter()
                .any(|iri| iri.starts_with(&cand) || cand.starts_with(iri.as_str()));
        if !collides {
            return cand;
        }
    }
    unreachable!("unbounded nonce search")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fast_path_returns_default_namespace() {
        let src = "Prefix(:=<http://ex.org/#>) Ontology(Declaration(Class(:A)))";
        assert_eq!(
            fresh_namespace(src, "urn:km:internal:universal-role", "#"),
            "urn:km:internal:universal-role#"
        );
    }

    #[test]
    fn renames_on_direct_iri_and_prefix_split_collisions() {
        let direct = "Ontology(Declaration(NamedIndividual(<urn:km:internal:universal-role#hub>)))";
        assert_eq!(
            fresh_namespace(direct, "urn:km:internal:universal-role", "#"),
            "urn:km:internal:universal-role-1#"
        );

        let split = "Prefix(p:=<urn:km:internal:>) Ontology(Declaration(NamedIndividual(p:universal-role#hub)))";
        assert_eq!(
            fresh_namespace(split, "urn:km:internal:universal-role", "#"),
            "urn:km:internal:universal-role-1#"
        );

        let escaped = r"Prefix(p:=<urn:km:internal:>) Ontology(Declaration(NamedIndividual(p:universal\-role\#hub)))";
        assert_eq!(
            fresh_namespace(escaped, "urn:km:internal:universal-role", "#"),
            "urn:km:internal:universal-role-1#"
        );

        let chained = "Ontology(\
            Declaration(NamedIndividual(<urn:km:internal:universal-role#hub>))\
            Declaration(NamedIndividual(<urn:km:internal:universal-role-1#hub>)))";
        assert_eq!(
            fresh_namespace(chained, "urn:km:internal:universal-role", "#"),
            "urn:km:internal:universal-role-2#"
        );
    }
}
