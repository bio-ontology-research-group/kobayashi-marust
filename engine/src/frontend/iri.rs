//! Collision-safe IRI -> internal-name registry.
//!
//! Direct port of `frontend._short_base`, `short`, `full_iri`, `is_named_iri`,
//! `local_name` and the `_short_iri` / `_short_owner` maps. The registry is
//! reset per ontology (`reset_short` in Python; a fresh `IriRegistry` here).

use std::borrow::Cow;
use std::collections::BTreeMap;

use crate::fxhash::FxHashMap;
use super::sexpr::{Node, Parser};

const OWL_THING_IRI: &str = "http://www.w3.org/2002/07/owl#Thing";
const OWL_NOTHING_IRI: &str = "http://www.w3.org/2002/07/owl#Nothing";

/// The four standard prefixes of OWL 2 Functional-Style Syntax (Table 2).
pub const STANDARD_PREFIXES: [(&str, &str); 4] = [
    ("owl", "http://www.w3.org/2002/07/owl#"),
    ("rdf", "http://www.w3.org/1999/02/22-rdf-syntax-ns#"),
    ("rdfs", "http://www.w3.org/2000/01/rdf-schema#"),
    ("xsd", "http://www.w3.org/2001/XMLSchema#"),
];

/// Return the four standard OWL 2 FSS prefixes (`owl`, `rdf`, `rdfs`, `xsd`).
pub fn standard_prefixes() -> BTreeMap<String, String> {
    STANDARD_PREFIXES
        .iter()
        .map(|(name, iri)| ((*name).to_owned(), (*iri).to_owned()))
        .collect()
}

/// Parse leading `Prefix(p:=<base>)` declarations from `parser`, initialized
/// with the four standard OWL 2 FSS prefixes.
pub fn parse_prefixes_from_parser(parser: &mut Parser<'_>) -> Result<BTreeMap<String, String>, String> {
    let mut prefixes = standard_prefixes();
    while parser.peek() == Some("Prefix") {
        let Node::List(_, args) = parser.parse()? else {
            return Err("invalid OWL 2 DL input: expected Prefix(...) declaration".into());
        };
        let parts: Option<Vec<_>> = args.iter().map(Node::as_atom).collect();
        if let Some(parts) = parts {
            let definition = parts.concat();
            if let Some((prefix, iri)) = definition.split_once(":=") {
                if let Some(iri) = iri.strip_prefix('<').and_then(|s| s.strip_suffix('>')) {
                    prefixes.insert(prefix.to_owned(), iri.to_owned());
                }
            }
        }
    }
    Ok(prefixes)
}

/// Parse leading `Prefix(p:=<base>)` declarations from a Functional-Syntax
/// document, initialized with the four standard OWL 2 FSS prefixes.
pub fn parse_prefixes(text: &str) -> Result<BTreeMap<String, String>, String> {
    let mut parser = Parser::new(text);
    parse_prefixes_from_parser(&mut parser)
}

/// Resolve a parsed OWL 2 Functional-Syntax IRI token (`<FullIRI>` or
/// `prefix:local`) to its full IRI string (without angle brackets).
///
/// Strictly distinguishes `<FullIRI>` (returned verbatim, never prefix-expanded,
/// even if its scheme matches a declared or standard prefix such as `<owl:Thing>`
/// or `<tag:P>`) from abbreviated `prefix:local` names. Returns `None` for
/// literals, language tags, `^^` datatype suffixes, blank nodes (`_:...`),
/// prefix-declaration assignments (`p:=...`), bare keywords, and undeclared
/// prefixes.
pub fn resolve_token<'a>(
    token: &'a str,
    prefixes: &BTreeMap<String, String>,
) -> Option<Cow<'a, str>> {
    let raw = token.trim();
    if let Some(iri) = raw.strip_prefix('<').and_then(|s| s.strip_suffix('>')) {
        return Some(Cow::Borrowed(iri));
    }
    if raw.is_empty()
        || raw.starts_with(['"', '@'])
        || raw.starts_with("_:")
        || raw.starts_with("^^")
    {
        return None;
    }
    let (prefix, local) = raw.split_once(':')?;
    if local.starts_with('=') {
        return None;
    }
    let base = prefixes.get(prefix)?;
    Some(Cow::Owned(format!("{base}{local}")))
}

/// Like [`resolve_token`], stripping a leading `^^` literal-datatype marker first.
pub fn resolve_datatype_token<'a>(
    token: &'a str,
    prefixes: &BTreeMap<String, String>,
) -> Option<Cow<'a, str>> {
    let raw = token.trim();
    let body = raw.strip_prefix("^^").unwrap_or(raw);
    resolve_token(body, prefixes)
}

/// Like [`resolve_token`], returning the trimmed token itself when it cannot be
/// resolved as a `<FullIRI>` or declared `prefix:local`.
pub fn resolve_token_or_self<'a>(
    token: &'a str,
    prefixes: &BTreeMap<String, String>,
) -> Cow<'a, str> {
    resolve_token(token, prefixes).unwrap_or_else(|| Cow::Borrowed(token.trim()))
}

/// Zero-allocation check whether a parsed IRI token resolves to `target`
/// (without angle brackets), distinguishing `<FullIRI>` from `prefix:local`.
pub fn resolve_equals(
    token: &str,
    prefixes: &BTreeMap<String, String>,
    target: &str,
) -> bool {
    let raw = token.trim();
    if let Some(iri) = raw.strip_prefix('<').and_then(|s| s.strip_suffix('>')) {
        return iri == target;
    }
    if raw.is_empty()
        || raw.starts_with(['"', '@'])
        || raw.starts_with("_:")
        || raw.starts_with("^^")
    {
        return raw == target;
    }
    if let Some((prefix, local)) = raw.split_once(':') {
        if !local.starts_with('=') {
            if let Some(base) = prefixes.get(prefix) {
                return target.strip_prefix(base.as_str()) == Some(local);
            }
        }
    }
    raw == target
}

/// Resolve a parsed IRI token using a prefix lookup whose keys include the
/// trailing colon (e.g. `"owl:"`, `":"`), as produced by `source_locality::Scan`.
/// Strictly distinguishes `<FullIRI>` from `prefix:local`.
pub fn resolve_token_with_lookup<'a, 'b>(
    token: &'a str,
    lookup_prefix_with_colon: impl Fn(&str) -> Option<&'b str>,
) -> Option<Cow<'a, str>> {
    let raw = token.trim();
    if let Some(inner) = raw.strip_prefix('<') {
        return Some(Cow::Borrowed(inner.strip_suffix('>').unwrap_or(inner)));
    }
    let first = *raw.as_bytes().first()?;
    if first == b'"'
        || first == b'^'
        || first == b'@'
        || first.is_ascii_digit()
        || first == b'-'
        || first == b'+'
        || raw.starts_with("_:")
    {
        return None;
    }
    let colon = raw.find(':')?;
    let (pre, local) = (&raw[..=colon], &raw[colon + 1..]);
    if local.starts_with('=') {
        return None;
    }
    if let Some(base) = lookup_prefix_with_colon(pre) {
        return Some(Cow::Owned(format!("{base}{local}")));
    }
    let builtin = match pre {
        "owl:" => "http://www.w3.org/2002/07/owl#",
        "rdf:" => "http://www.w3.org/1999/02/22-rdf-syntax-ns#",
        "rdfs:" => "http://www.w3.org/2000/01/rdf-schema#",
        "xsd:" => "http://www.w3.org/2001/XMLSchema#",
        "xml:" => "http://www.w3.org/XML/1998/namespace",
        _ => return None,
    };
    Some(Cow::Owned(format!("{builtin}{local}")))
}

/// Return KM's canonical spelling for an actual OWL top/bottom IRI.
///
/// This tests the complete source token rather than its local name. A non-OWL
/// class IRI may legally end in `#Thing` or `#Nothing` and must remain named.
/// The abbreviation `owl:Thing` is a builtin only as an abbreviated IRI: the
/// full IRI `<owl:Thing>` (scheme `owl`) is an ordinary class.
fn owl_builtin_class(name: &str) -> Option<&'static str> {
    let raw = name.trim();
    match raw.strip_prefix('<').and_then(|s| s.strip_suffix('>')) {
        Some(OWL_THING_IRI) => Some("owl:Thing"),
        Some(OWL_NOTHING_IRI) => Some("owl:Nothing"),
        Some(_) => None,
        None => match raw {
            "owl:Thing" => Some("owl:Thing"),
            "owl:Nothing" => Some("owl:Nothing"),
            _ => None,
        },
    }
}

/// Fragment / local-name of an IRI. Port of `_short_base`. NOT collision-safe
/// on its own; `IriRegistry::short` disambiguates collisions.
pub fn short_base(name: &str) -> String {
    let name = name.trim();
    let name = if name.starts_with('<') && name.ends_with('>') {
        &name[1..name.len() - 1]
    } else {
        name
    };
    if let Some(idx) = name.rfind('#') {
        return name[idx + 1..].to_string();
    }
    if let Some(stripped) = name.strip_prefix(':') {
        return stripped.to_string();
    }
    if name.starts_with("owl:") {
        return name.to_string(); // keep owl:Thing / owl:Nothing for special-casing
    }
    if name.contains('/') && name.contains("://") {
        if let Some(idx) = name.rfind('/') {
            return name[idx + 1..].to_string();
        }
    }
    if let Some(idx) = name.find(':') {
        // other prefixed name pfx:Local
        return name[idx + 1..].to_string();
    }
    name.to_string()
}

/// Per-ontology IRI -> internal-name registry. Port of the module-level
/// `_short_iri` / `_short_owner` dicts plus `reset_short`/`short`/`full_iri`/
/// `is_named_iri`/`local_name`.
#[derive(Default)]
pub struct IriRegistry {
    /// full IRI -> assigned unique short name
    short_iri: FxHashMap<String, String>,
    /// short name -> full IRI that owns it
    short_owner: FxHashMap<String, String>,
}

impl IriRegistry {
    pub fn new() -> Self {
        IriRegistry::default()
    }

    /// The internal name already assigned to `name` (either spelling), without
    /// registering it.
    pub fn assigned(&self, name: &str) -> Option<&str> {
        let raw = name.trim();
        let full = raw.strip_prefix('<').and_then(|r| r.strip_suffix('>')).unwrap_or(raw);
        self.short_iri.get(full).map(String::as_str)
    }

    /// Port of `short`. Distinct full IRIs always get distinct internal names;
    /// unique local names are returned unchanged.
    pub fn short(&mut self, name: &str) -> String {
        let raw = name.trim();
        let full: &str = if raw.starts_with('<') && raw.ends_with('>') {
            &raw[1..raw.len() - 1]
        } else {
            raw
        };
        // Every occurrence of an already registered symbol takes this path.
        // Probe with the borrowed spelling; only a first sighting owns a copy.
        if let Some(cached) = self.short_iri.get(full) {
            return cached.clone();
        }
        let full = full.to_string();
        if let Some(builtin) = owl_builtin_class(name) {
            // Builtins are semantic constants rather than source-owned named
            // classes. Canonicalise both abbreviated and full spellings.
            self.short_iri.insert(full, builtin.to_string());
            return builtin.to_string();
        }
        let raw_base = short_base(name);
        // Source IRIs and generated concepts are different symbol kinds in
        // Sequoia. KM historically encoded that distinction through prefixes,
        // so a legal source class such as `#__A` was mistaken for an auxiliary:
        // no query context was created and definer preprocessing could rewrite
        // it. Escape only registry-owned source names; generated symbols never
        // pass through this registry. The inverse `full_iri` mapping preserves
        // the exact public IRI.
        // A legal IRI can end at a namespace separator. Its empty local part
        // must not become an empty internal entity identifier: native ABox
        // coverage deliberately rejects those. Keep the full-IRI owner and
        // use the ordinary collision handling for the replacement name.
        let base = if raw_base.is_empty() && !full.is_empty() {
            "km_src_empty_iri".to_string()
        } else if !is_owl_builtin_property(name) && reserved_internal_prefix(&raw_base) {
            format!("km_src_{raw_base}")
        } else {
            raw_base.clone()
        };
        let mut cand = base.clone();
        if let Some(owner) = self.short_owner.get(&cand) {
            if owner != &full {
                // collision with a different IRI
                // `base` may be the escaped spelling, which is not a suffix of
                // the source IRI. Namespace extraction must use `raw_base`.
                let ns: &str = full[..full.len().saturating_sub(raw_base.len())]
                    .trim_end_matches(['#', '/', ':']);
                let tag = {
                    let t = short_base(ns);
                    if t.is_empty() {
                        "ns".to_string()
                    } else {
                        t
                    }
                };
                cand = format!("{}__{}", base, tag);
                let mut i = 2;
                // while _short_owner.get(cand, full) != full
                while self
                    .short_owner
                    .get(&cand)
                    .map(|s| s.as_str())
                    .unwrap_or(full.as_str())
                    != full.as_str()
                {
                    cand = format!("{}__{}{}", base, tag, i);
                    i += 1;
                }
            }
        }
        self.short_owner.insert(cand.clone(), full.clone());
        self.short_iri.insert(full, cand.clone());
        cand
    }

    /// Port of `full_iri`: internal name -> full IRI, identity if unregistered.
    pub fn full_iri(&self, internal: &str) -> String {
        self.short_owner
            .get(internal)
            .cloned()
            .unwrap_or_else(|| internal.to_string())
    }

    /// Port of `is_named_iri`: true iff `internal` names a real OWL IRI.
    pub fn is_named_iri(&self, internal: &str) -> bool {
        self.short_owner.contains_key(internal)
    }

    /// All internal short names registered to a real IRI (keys of `_short_owner`).
    pub fn owned_names(&self) -> Vec<String> {
        self.short_owner.keys().cloned().collect()
    }

    /// Borrowed internal-name/full-IRI pairs. Output construction already has
    /// to own its final map and name list; borrowing here avoids an additional
    /// temporary key vector and one hash lookup per registered IRI.
    pub fn owned_entries(&self) -> impl Iterator<Item = (&str, &str)> {
        self.short_owner
            .iter()
            .map(|(internal, iri)| (internal.as_str(), iri.as_str()))
    }
}

fn is_owl_builtin_property(name: &str) -> bool {
    matches!(
        name.trim(),
        "owl:topObjectProperty"
            | "owl:bottomObjectProperty"
            | "owl:topDataProperty"
            | "owl:bottomDataProperty"
            | "<http://www.w3.org/2002/07/owl#topObjectProperty>"
            | "<http://www.w3.org/2002/07/owl#bottomObjectProperty>"
            | "<http://www.w3.org/2002/07/owl#topDataProperty>"
            | "<http://www.w3.org/2002/07/owl#bottomDataProperty>"
    )
}

fn reserved_internal_prefix(name: &str) -> bool {
    // `⊤` / `⊥` are the ELC interner's reserved TOP/BOTTOM symbols
    // (`elcomplete.rs`): an unescaped source class with that local name was
    // read as owl:Thing / owl:Nothing (docs/EL-ALGORITHM-PROOF.md, C1).
    // Reserved CURIE prefixes (`owl:`, `rdf:`, `rdfs:`, `xsd:`, `xml:`) are
    // also escaped for non-builtin user IRIs so they cannot collide with
    // `cb_to_ht::is_internal`.
    matches!(
        name,
        "Thing" | "Nothing" | "owl:Thing" | "owl:Nothing" | "\u{22a4}" | "\u{22a5}"
    )
        || name.starts_with("Q_")
        || name.starts_with("__")
        || name.starts_with("_aux")
        || name.starts_with("aux_")
        || name.starts_with("def_")
        || matches!(
            name.split_once(':'),
            Some(("owl" | "rdf" | "rdfs" | "xsd" | "xml", _))
        )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn terminal_separator_iris_keep_nonempty_collision_safe_owned_names() {
        let _test_env = crate::test_env::read();
        let sources = [
            "http://first.example/", "http://second.example#",
            "http://third.example/#", "http://fourth.example#km_src_empty_iri",
        ];
        for order in [sources.to_vec(), sources.into_iter().rev().collect()] {
            let mut reg = IriRegistry::new();
            let mut names = std::collections::HashSet::new();
            for full in order {
                let name = reg.short(&format!("<{full}>"));
                assert!(!name.is_empty());
                assert!(!reserved_internal_prefix(&name));
                assert!(names.insert(name.clone()), "distinct IRIs must remain distinct");
                assert_eq!(reg.full_iri(&name), full);
                assert!(reg.is_named_iri(&name));
                assert_eq!(reg.short(full), name);
            }
        }
    }

    #[test]
    fn source_names_that_look_generated_are_typed_as_named() {
        let _test_env = crate::test_env::read();
        let mut reg = IriRegistry::new();
        for local in ["__A", "Q_7", "_auxA", "aux_A", "def_A", "\u{22a4}", "\u{22a5}"] {
            let full = format!("http://example.org#{local}");
            let internal = reg.short(&format!("<{full}>"));
            assert!(internal.starts_with("km_src_"), "{local} -> {internal}");
            assert!(!reserved_internal_prefix(&internal));
            assert_eq!(reg.full_iri(&internal), full);
            assert!(reg.is_named_iri(&internal));
        }
    }

    #[test]
    fn escaped_source_name_remains_collision_safe() {
        let _test_env = crate::test_env::read();
        let mut reg = IriRegistry::new();
        let ordinary = reg.short("<http://first.example#km_src___A>");
        let escaped = reg.short("<http://second.example#__A>");
        assert_ne!(ordinary, escaped);
        assert!(!reserved_internal_prefix(&escaped));
        assert_eq!(reg.full_iri(&ordinary), "http://first.example#km_src___A");
        assert_eq!(reg.full_iri(&escaped), "http://second.example#__A");
    }

    #[test]
    fn only_actual_owl_thing_and_nothing_are_builtins() {
        let _test_env = crate::test_env::read();
        let mut reg = IriRegistry::new();
        for (source, canonical) in [
            ("owl:Thing", "owl:Thing"),
            ("<http://www.w3.org/2002/07/owl#Thing>", "owl:Thing"),
            ("owl:Nothing", "owl:Nothing"),
            ("<http://www.w3.org/2002/07/owl#Nothing>", "owl:Nothing"),
        ] {
            let internal = reg.short(source);
            assert_eq!(internal, canonical, "{source}");
            assert!(!reg.is_named_iri(&internal), "{source} is a builtin");
        }
    }

    #[test]
    fn non_owl_thing_and_nothing_local_names_remain_named() {
        let _test_env = crate::test_env::read();
        let mut reg = IriRegistry::new();
        for source in [
            "<http://example.org#Thing>",
            "<http://example.org#Nothing>",
            "example:Thing",
            "example:Nothing",
            "<http://example.org#owl:Thing>",
            "<http://example.org#owl:Nothing>",
        ] {
            let full = source.trim_matches(['<', '>']);
            let internal = reg.short(source);
            assert!(internal.starts_with("km_src_"), "{source} -> {internal}");
            assert_ne!(internal, "owl:Thing");
            assert_ne!(internal, "owl:Nothing");
            assert_eq!(reg.full_iri(&internal), full);
            assert!(reg.is_named_iri(&internal));
        }
    }

    #[test]
    fn non_builtin_reserved_curie_local_names_are_escaped_while_builtin_roles_stay() {
        let _test_env = crate::test_env::read();
        let mut reg = IriRegistry::new();
        for source in [
            "<http://example.org#owl:Custom>",
            "<http://example.org#rdfs:Literal>",
            "<http://example.org#xsd:Custom>",
            "<owl:topObjectProperty>",
        ] {
            let full = source.trim_matches(['<', '>']);
            let internal = reg.short(source);
            assert!(internal.starts_with("km_src_"), "{source} -> {internal}");
            assert_eq!(reg.full_iri(&internal), full);
            assert!(reg.is_named_iri(&internal));
        }
        // Use a fresh registry for actual unbracketed OWL builtin properties
        // (in full frontend runs, `builtin_aliases::canonicalize` separates
        // `<owl:topObjectProperty>` from the builtin property token).
        let mut builtin_reg = IriRegistry::new();
        for builtin_role in [
            "owl:topObjectProperty",
            "owl:bottomObjectProperty",
            "owl:topDataProperty",
            "owl:bottomDataProperty",
        ] {
            assert_eq!(builtin_reg.short(builtin_role), builtin_role);
        }
    }
}

#[cfg(test)]
mod borrowed_lookup_tests {
    use super::*;

    /// The pre-optimisation registry: an owned copy of every spelling on every
    /// probe, over the standard hasher. Kept verbatim as the oracle for the
    /// borrowed lookup path.
    #[derive(Default)]
    struct ReferenceRegistry {
        short_iri: std::collections::HashMap<String, String>,
        short_owner: std::collections::HashMap<String, String>,
    }

    impl ReferenceRegistry {
        fn short(&mut self, name: &str) -> String {
            let raw = name.trim();
            let full = if raw.starts_with('<') && raw.ends_with('>') {
                raw[1..raw.len() - 1].to_string()
            } else {
                raw.to_string()
            };
            if let Some(cached) = self.short_iri.get(&full) {
                return cached.clone();
            }
            if let Some(builtin) = owl_builtin_class(name) {
                self.short_iri.insert(full, builtin.to_string());
                return builtin.to_string();
            }
            let raw_base = short_base(name);
            let base = if reserved_internal_prefix(&raw_base) {
                format!("km_src_{raw_base}")
            } else {
                raw_base.clone()
            };
            let mut cand = base.clone();
            if let Some(owner) = self.short_owner.get(&cand) {
                if owner != &full {
                    let ns: &str = full[..full.len().saturating_sub(raw_base.len())]
                        .trim_end_matches(['#', '/', ':']);
                    let tag = {
                        let t = short_base(ns);
                        if t.is_empty() {
                            "ns".to_string()
                        } else {
                            t
                        }
                    };
                    cand = format!("{}__{}", base, tag);
                    let mut i = 2;
                    while self
                        .short_owner
                        .get(&cand)
                        .map(|s| s.as_str())
                        .unwrap_or(full.as_str())
                        != full.as_str()
                    {
                        cand = format!("{}__{}{}", base, tag, i);
                        i += 1;
                    }
                }
            }
            self.short_owner.insert(cand.clone(), full.clone());
            self.short_iri.insert(full, cand.clone());
            cand
        }
    }

    #[test]
    fn borrowed_probe_matches_the_owned_reference_on_unchanged_spellings() {
        let _test_env = crate::test_env::read();
        let spellings = [
            "<http://a.example/onto#Cell>",
            "<http://b.example/onto#Cell>",
            "<http://c.example/onto/Cell>",
            "<http://a.example/onto#Cell>",
            " <http://a.example/onto#Cell> ",
            "ex:Cell",
            ":Cell",
            "Cell",
            "<Cell>",
            "<>",
            "",
            "owl:Thing",
            "<http://www.w3.org/2002/07/owl#Thing>",
            "owl:Nothing",
            "<http://www.w3.org/2002/07/owl#Nothing>",
            "<http://x.example#Thing>",
            "<http://x.example#__A>",
            "<http://y.example#__A>",
            "<http://x.example#Q_1>",
            "<http://x.example#def_A>",
            "<http://x.example#aux_A>",
            "<http://z.example#Cell>",
            "<http://z.example/#Cell>",
            // Nonempty IRIs with empty local parts intentionally receive new
            // names; their ownership/collision contract has a separate test.
            "<http://a.example/onto#Cell__ns>",
            "<http://q.example#Cell__ns>",
            "<http://q.example#Cell>",
            "<urn:isbn:123>",
        ];
        let mut reference = ReferenceRegistry::default();
        let mut registry = IriRegistry::new();
        // Repeat the whole sequence so every spelling is also probed as a hit.
        for spelling in spellings.iter().chain(spellings.iter().rev()) {
            assert_eq!(
                registry.short(spelling),
                reference.short(spelling),
                "{spelling:?}"
            );
        }
        let mut entries: Vec<_> = registry.owned_entries().collect();
        entries.sort_unstable();
        let mut expected: Vec<_> = reference
            .short_owner
            .iter()
            .map(|(name, iri)| (name.as_str(), iri.as_str()))
            .collect();
        expected.sort_unstable();
        assert_eq!(entries, expected);
        for (internal, iri) in entries {
            assert!(registry.is_named_iri(internal));
            assert_eq!(registry.full_iri(internal), iri);
        }
        assert!(!registry.is_named_iri("owl:Thing"));
    }

    #[test]
    fn unified_resolver_distinguishes_full_iris_from_prefixed_names() {
        let _test_env = crate::test_env::read();
        let src = "Prefix(:=<http://ex.org/w#>)\nPrefix(tag:=<http://ex.org/w#>)\nOntology()";
        let prefixes = parse_prefixes(src).unwrap();
        assert_eq!(resolve_token(":P", &prefixes).as_deref(), Some("http://ex.org/w#P"));
        assert_eq!(resolve_token("tag:P", &prefixes).as_deref(), Some("http://ex.org/w#P"));
        assert_eq!(resolve_token("<tag:P>", &prefixes).as_deref(), Some("tag:P"));
        assert_eq!(resolve_token("<owl:Thing>", &prefixes).as_deref(), Some("owl:Thing"));
        assert_eq!(
            resolve_token("owl:Thing", &prefixes).as_deref(),
            Some("http://www.w3.org/2002/07/owl#Thing")
        );
        assert!(resolve_equals("owl:Thing", &prefixes, OWL_THING_IRI));
        assert!(!resolve_equals("<owl:Thing>", &prefixes, OWL_THING_IRI));
        assert!(resolve_equals("<owl:Thing>", &prefixes, "owl:Thing"));
        assert!(resolve_equals("<tag:P>", &prefixes, "tag:P"));
        assert!(!resolve_equals("<tag:P>", &prefixes, "http://ex.org/w#P"));
        assert_eq!(resolve_token("_:b0", &prefixes), None);
        assert_eq!(resolve_token("\"tag:P\"", &prefixes), None);
        assert_eq!(
            resolve_datatype_token("^^xsd:integer", &prefixes).as_deref(),
            Some("http://www.w3.org/2001/XMLSchema#integer")
        );
        assert_eq!(
            resolve_datatype_token("^^<xsd:integer>", &prefixes).as_deref(),
            Some("xsd:integer")
        );
    }
}
