//! Collision-safe IRI -> internal-name registry.
//!
//! Direct port of `frontend._short_base`, `short`, `full_iri`, `is_named_iri`,
//! `local_name` and the `_short_iri` / `_short_owner` maps. The registry is
//! reset per ontology (`reset_short` in Python; a fresh `IriRegistry` here).

use std::borrow::Cow;
use std::collections::BTreeMap;

use crate::fxhash::FxHashMap;
use super::sexpr::{Node, Parser};

pub const OWL_NS: &str = "http://www.w3.org/2002/07/owl#";
pub const RDF_NS: &str = "http://www.w3.org/1999/02/22-rdf-syntax-ns#";
pub const RDFS_NS: &str = "http://www.w3.org/2000/01/rdf-schema#";
pub const XSD_NS: &str = "http://www.w3.org/2001/XMLSchema#";

pub const OWL_THING_IRI: &str = "http://www.w3.org/2002/07/owl#Thing";
pub const OWL_NOTHING_IRI: &str = "http://www.w3.org/2002/07/owl#Nothing";
pub const OWL_TOP_OBJECT_PROPERTY_IRI: &str = "http://www.w3.org/2002/07/owl#topObjectProperty";
pub const OWL_BOTTOM_OBJECT_PROPERTY_IRI: &str =
    "http://www.w3.org/2002/07/owl#bottomObjectProperty";
pub const OWL_TOP_DATA_PROPERTY_IRI: &str = "http://www.w3.org/2002/07/owl#topDataProperty";
pub const OWL_BOTTOM_DATA_PROPERTY_IRI: &str = "http://www.w3.org/2002/07/owl#bottomDataProperty";
pub const RDFS_LITERAL_IRI: &str = "http://www.w3.org/2000/01/rdf-schema#Literal";
pub const RDF_PLAIN_LITERAL_IRI: &str = "http://www.w3.org/1999/02/22-rdf-syntax-ns#PlainLiteral";
pub const RDF_XML_LITERAL_IRI: &str = "http://www.w3.org/1999/02/22-rdf-syntax-ns#XMLLiteral";
pub const OWL_REAL_IRI: &str = "http://www.w3.org/2002/07/owl#real";
pub const OWL_RATIONAL_IRI: &str = "http://www.w3.org/2002/07/owl#rational";

/// Logical OWL 2 entity kinds.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum EntityKind {
    Class,
    Datatype,
    ObjectProperty,
    DataProperty,
    AnnotationProperty,
    NamedIndividual,
}

/// The six OWL 2 semantic built-in entities, recognized strictly by absolute IRI.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BuiltinEntity {
    TopClass,
    BottomClass,
    TopObjectProperty,
    BottomObjectProperty,
    TopDataProperty,
    BottomDataProperty,
}

/// Recognize an OWL 2 built-in entity strictly by its resolved absolute IRI.
/// Abbreviated spellings such as `"owl:Thing"` or `"owl:bottomObjectProperty"`
/// never match here — callers must resolve source tokens first.
pub fn builtin_by_iri(abs_iri: &str) -> Option<BuiltinEntity> {
    match abs_iri {
        OWL_THING_IRI => Some(BuiltinEntity::TopClass),
        OWL_NOTHING_IRI => Some(BuiltinEntity::BottomClass),
        OWL_TOP_OBJECT_PROPERTY_IRI => Some(BuiltinEntity::TopObjectProperty),
        OWL_BOTTOM_OBJECT_PROPERTY_IRI => Some(BuiltinEntity::BottomObjectProperty),
        OWL_TOP_DATA_PROPERTY_IRI => Some(BuiltinEntity::TopDataProperty),
        OWL_BOTTOM_DATA_PROPERTY_IRI => Some(BuiltinEntity::BottomDataProperty),
        _ => None,
    }
}

pub fn is_top_class_iri(abs_iri: &str) -> bool {
    abs_iri == OWL_THING_IRI
}

pub fn is_bottom_class_iri(abs_iri: &str) -> bool {
    abs_iri == OWL_NOTHING_IRI
}

pub fn is_builtin_class_iri(abs_iri: &str) -> bool {
    matches!(abs_iri, OWL_THING_IRI | OWL_NOTHING_IRI)
}

pub fn is_top_object_property_iri(abs_iri: &str) -> bool {
    abs_iri == OWL_TOP_OBJECT_PROPERTY_IRI
}

pub fn is_bottom_object_property_iri(abs_iri: &str) -> bool {
    abs_iri == OWL_BOTTOM_OBJECT_PROPERTY_IRI
}

pub fn is_top_data_property_iri(abs_iri: &str) -> bool {
    abs_iri == OWL_TOP_DATA_PROPERTY_IRI
}

pub fn is_bottom_data_property_iri(abs_iri: &str) -> bool {
    abs_iri == OWL_BOTTOM_DATA_PROPERTY_IRI
}

pub fn is_top_property_iri(abs_iri: &str) -> bool {
    matches!(abs_iri, OWL_TOP_OBJECT_PROPERTY_IRI | OWL_TOP_DATA_PROPERTY_IRI)
}

pub fn is_bottom_property_iri(abs_iri: &str) -> bool {
    matches!(
        abs_iri,
        OWL_BOTTOM_OBJECT_PROPERTY_IRI | OWL_BOTTOM_DATA_PROPERTY_IRI
    )
}

pub fn is_builtin_object_property_iri(abs_iri: &str) -> bool {
    matches!(
        abs_iri,
        OWL_TOP_OBJECT_PROPERTY_IRI | OWL_BOTTOM_OBJECT_PROPERTY_IRI
    )
}

pub fn is_builtin_data_property_iri(abs_iri: &str) -> bool {
    matches!(
        abs_iri,
        OWL_TOP_DATA_PROPERTY_IRI | OWL_BOTTOM_DATA_PROPERTY_IRI
    )
}

pub fn is_builtin_property_iri(abs_iri: &str) -> bool {
    is_builtin_object_property_iri(abs_iri) || is_builtin_data_property_iri(abs_iri)
}

/// The four standard prefixes of OWL 2 Functional-Style Syntax (Table 2).
pub const STANDARD_PREFIXES: [(&str, &str); 4] = [
    ("owl", OWL_NS),
    ("rdf", RDF_NS),
    ("rdfs", RDFS_NS),
    ("xsd", XSD_NS),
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
                if prefix != "_" {
                    if let Some(iri) = iri.strip_prefix('<').and_then(|s| s.strip_suffix('>')) {
                        prefixes.insert(prefix.to_owned(), iri.to_owned());
                    }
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

/// Streaming zero-AST walk over every atom token in a logical position inside
/// `Ontology(...)`, skipping `Prefix(...)`, ontology/version IRIs, `Import(...)`,
/// `Annotation(...)`, annotation axioms, and `Declaration(AnnotationProperty(...))`.
///
/// Matches `sexpr::Parser::parse`'s exact constructor rule (only purely ASCII
/// alphabetic tokens before `(` introduce lists, so `HasKey(:A (:r) (:d))`
/// visits `:A`, `:r`, and `:d`).
pub fn for_each_logical_token<'a>(
    text: &'a str,
    mut f: impl FnMut(&'a str),
) -> Result<(), String> {
    let mut toks = super::sexpr::tokens(text).peekable();
    while toks.peek() == Some(&"Prefix") {
        toks.next();
        if toks.next() != Some("(") {
            return Err("malformed Prefix declaration".into());
        }
        let mut depth = 1usize;
        while depth > 0 {
            match toks.next() {
                Some("(") => depth += 1,
                Some(")") => depth -= 1,
                Some(_) => {}
                None => return Err("unterminated Prefix declaration".into()),
            }
        }
    }
    if toks.next() != Some("Ontology") || toks.next() != Some("(") {
        return Err("missing Ontology(".into());
    }
    let mut depth = 1usize;
    while let Some(tok) = toks.next() {
        match tok {
            "(" => depth += 1,
            ")" => {
                depth -= 1;
                if depth == 0 {
                    return Ok(());
                }
            }
            _ if !tok.is_empty()
                && tok.bytes().all(|b| b.is_ascii_alphabetic())
                && toks.peek() == Some(&"(") =>
            {
                let skip = tok == "Annotation"
                    || (depth == 1
                        && matches!(
                            tok,
                            "AnnotationAssertion"
                                | "SubAnnotationPropertyOf"
                                | "AnnotationPropertyDomain"
                                | "AnnotationPropertyRange"
                                | "Import"
                        ))
                    || (depth == 1 && tok == "Declaration" && is_annotation_property_decl(&toks));
                if skip {
                    toks.next(); // consume '('
                    let mut inner = 1usize;
                    while inner > 0 {
                        match toks.next() {
                            Some("(") => inner += 1,
                            Some(")") => inner -= 1,
                            Some(_) => {}
                            None => return Err("unterminated skipped expression".into()),
                        }
                    }
                }
            }
            _ => {
                if depth >= 2 {
                    f(tok);
                }
            }
        }
    }
    Err("unterminated Ontology".into())
}

fn is_annotation_property_decl(toks: &std::iter::Peekable<super::sexpr::Tokens<'_>>) -> bool {
    let mut ahead = toks.clone();
    if ahead.next() != Some("(") {
        return false;
    }
    let mut inner = 0usize;
    while let Some(t) = ahead.next() {
        if t == "(" {
            inner += 1;
        } else if t == ")" {
            if inner == 0 {
                return false;
            }
            inner -= 1;
        } else if inner == 0 && t != "Annotation" {
            return t == "AnnotationProperty";
        }
    }
    false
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
    if local.starts_with('=') || local.starts_with("//") {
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
        if !local.starts_with('=') && !local.starts_with("//") {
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
#[cfg(test)]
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

/// Per-ontology IRI -> internal-name registry.
///
/// Every Functional-Syntax entity token is resolved once via the document's
/// `prefixes` into its exact absolute IRI (`<FullIRI>` verbatim; `prefix:local`
/// expanded via `prefixes`), and built-in OWL 2 semantic constants are
/// recognized strictly by absolute IRI. `short_owner` therefore stores exact
/// absolute IRIs for every non-class-builtin entity.
pub struct IriRegistry {
    /// Active prefix bindings (standard prefixes plus document `Prefix(...)`).
    prefixes: BTreeMap<String, String>,
    /// Absolute IRI -> assigned unique internal short name
    short_iri: FxHashMap<String, String>,
    /// Internal short name -> absolute IRI that owns it
    short_owner: FxHashMap<String, String>,
    /// Abbreviated source token (e.g. `":A"`, `"owl:Thing"`) -> internal short name
    abbrev_cache: FxHashMap<String, String>,
}

impl Default for IriRegistry {
    fn default() -> Self {
        Self::new()
    }
}

impl IriRegistry {
    pub fn new() -> Self {
        Self::with_prefixes(standard_prefixes())
    }

    pub fn with_prefixes(prefixes: BTreeMap<String, String>) -> Self {
        IriRegistry {
            prefixes,
            short_iri: FxHashMap::default(),
            short_owner: FxHashMap::default(),
            abbrev_cache: FxHashMap::default(),
        }
    }

    /// Create a registry seeded with the `Prefix(...)` bindings of `text`
    /// (plus the four standard OWL 2 prefixes).
    pub fn from_source(text: &str) -> Self {
        let prefixes = parse_prefixes(text).unwrap_or_else(|_| standard_prefixes());
        Self::with_prefixes(prefixes)
    }

    /// Merge leading `Prefix(...)` declarations from `text` into this registry.
    pub fn load_prefixes_from_source(&mut self, text: &str) {
        if let Ok(parsed) = parse_prefixes(text) {
            if parsed != self.prefixes {
                self.prefixes = parsed;
                self.abbrev_cache.clear();
            }
        }
    }

    pub fn prefixes(&self) -> &BTreeMap<String, String> {
        &self.prefixes
    }

    /// Resolve a Functional-Syntax token (`<FullIRI>` or `prefix:local`) into
    /// its absolute IRI using this registry's prefix bindings.
    pub fn resolve<'a>(&self, token: &'a str) -> Cow<'a, str> {
        resolve_token_or_self(token, &self.prefixes)
    }

    /// The internal name already assigned to Functional-Syntax token `name`
    /// (resolved via `self.prefixes`), without registering it.
    pub fn assigned(&self, name: &str) -> Option<&str> {
        let abs = self.resolve(name);
        self.short_iri.get(abs.as_ref()).map(String::as_str)
    }

    /// The internal name already assigned to an already-resolved absolute IRI,
    /// without prefix expansion or registration.
    pub fn assigned_abs(&self, abs_iri: &str) -> Option<&str> {
        self.short_iri.get(abs_iri).map(String::as_str)
    }

    /// Register or look up an already-resolved absolute IRI (no `<...>`
    /// stripping, no prefix expansion).
    pub fn short_abs(&mut self, abs_iri: &str) -> String {
        if let Some(cached) = self.short_iri.get(abs_iri) {
            return cached.clone();
        }
        self.register_abs(abs_iri)
    }

    /// Port of `short`. Resolves `name` once via `self.prefixes` into its
    /// absolute IRI. Distinct absolute IRIs always get distinct internal names;
    /// built-ins are recognized strictly by absolute IRI.
    pub fn short(&mut self, name: &str) -> String {
        let raw = name.trim();
        // Fast path for `<FullIRI>` (all OBO IRIs and converted syntaxes):
        // zero allocation on every repeated sighting.
        if let Some(abs_iri) = raw.strip_prefix('<').and_then(|s| s.strip_suffix('>')) {
            if let Some(cached) = self.short_iri.get(abs_iri) {
                return cached.clone();
            }
            return self.register_abs(abs_iri);
        }
        // Fast path for repeated abbreviated tokens (`:A`, `owl:Thing`, ...):
        // zero allocation after the first occurrence of each spelling.
        if let Some(cached) = self.abbrev_cache.get(raw) {
            return cached.clone();
        }
        let abs = resolve_token_or_self(raw, &self.prefixes);
        let short = if let Some(cached) = self.short_iri.get(abs.as_ref()) {
            cached.clone()
        } else {
            self.register_abs(abs.as_ref())
        };
        self.abbrev_cache.insert(raw.to_owned(), short.clone());
        short
    }

    fn register_abs(&mut self, abs_iri: &str) -> String {
        let full = abs_iri.to_string();
        match builtin_by_iri(abs_iri) {
            Some(BuiltinEntity::TopClass) => {
                self.short_iri.insert(full, "owl:Thing".to_string());
                return "owl:Thing".to_string();
            }
            Some(BuiltinEntity::BottomClass) => {
                self.short_iri.insert(full, "owl:Nothing".to_string());
                return "owl:Nothing".to_string();
            }
            Some(BuiltinEntity::TopObjectProperty) => {
                let cand = "owl:topObjectProperty".to_string();
                self.short_owner.insert(cand.clone(), full.clone());
                self.short_iri.insert(full, cand.clone());
                return cand;
            }
            Some(BuiltinEntity::BottomObjectProperty) => {
                let cand = "owl:bottomObjectProperty".to_string();
                self.short_owner.insert(cand.clone(), full.clone());
                self.short_iri.insert(full, cand.clone());
                return cand;
            }
            Some(BuiltinEntity::TopDataProperty) => {
                let cand = "owl:topDataProperty".to_string();
                self.short_owner.insert(cand.clone(), full.clone());
                self.short_iri.insert(full, cand.clone());
                return cand;
            }
            Some(BuiltinEntity::BottomDataProperty) => {
                let cand = "owl:bottomDataProperty".to_string();
                self.short_owner.insert(cand.clone(), full.clone());
                self.short_iri.insert(full, cand.clone());
                return cand;
            }
            None => {}
        }
        let raw_base = short_base(&full);
        // Source IRIs and generated concepts are different symbol kinds in
        // Sequoia. KM historically encoded that distinction through prefixes,
        // so a legal source class such as `#__A` was mistaken for an auxiliary:
        // no query context was created and definer preprocessing could rewrite
        // it. Escape only registry-owned source names; generated symbols never
        // pass through this registry. The inverse `full_iri` mapping preserves
        // the exact public absolute IRI.
        // A legal IRI can end at a namespace separator. Its empty local part
        // must not become an empty internal entity identifier: native ABox
        // coverage deliberately rejects those. Keep the full-IRI owner and
        // use the ordinary collision handling for the replacement name.
        let base = if raw_base.is_empty() && !full.is_empty() {
            "km_src_empty_iri".to_string()
        } else if reserved_internal_prefix(&raw_base) {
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

    #[test]
    fn registry_from_source_unifies_spellings_and_isolates_user_owl_iris() {
        let _test_env = crate::test_env::read();
        let src = "\
Prefix(:=<http://ex.org/w#>)
Prefix(tag:=<http://ex.org/w#>)
Prefix(o:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://ex.org/w>)";
        let mut reg = IriRegistry::from_source(src);

        // Dual spellings of builtins unify to one internal name & absolute IRI.
        assert_eq!(reg.short("owl:bottomObjectProperty"), "owl:bottomObjectProperty");
        assert_eq!(
            reg.short("<http://www.w3.org/2002/07/owl#bottomObjectProperty>"),
            "owl:bottomObjectProperty"
        );
        assert_eq!(reg.short("o:bottomObjectProperty"), "owl:bottomObjectProperty");
        assert_eq!(reg.full_iri("owl:bottomObjectProperty"), OWL_BOTTOM_OBJECT_PROPERTY_IRI);

        // User full IRI <owl:bottomObjectProperty> stays completely distinct.
        let user_bot = reg.short("<owl:bottomObjectProperty>");
        assert!(user_bot.starts_with("km_src_"), "{user_bot}");
        assert_ne!(user_bot, "owl:bottomObjectProperty");
        assert_eq!(reg.full_iri(&user_bot), "owl:bottomObjectProperty");
        assert_eq!(reg.assigned_abs(OWL_BOTTOM_OBJECT_PROPERTY_IRI), Some("owl:bottomObjectProperty"));
        assert_eq!(reg.assigned_abs("owl:bottomObjectProperty"), Some(user_bot.as_str()));

        // User <owl:Thing> vs builtin owl:Thing.
        let user_thing = reg.short("<owl:Thing>");
        assert!(user_thing.starts_with("km_src_"), "{user_thing}");
        assert_eq!(reg.full_iri(&user_thing), "owl:Thing");
        assert_eq!(reg.short("owl:Thing"), "owl:Thing");
        assert_eq!(reg.short("o:Thing"), "owl:Thing");

        // User <tag:P> vs prefixed tag:P and :P.
        let full_tag = reg.short("<tag:P>");
        let pref_tag = reg.short("tag:P");
        let def_p = reg.short(":P");
        assert_eq!(pref_tag, def_p);
        assert_ne!(full_tag, pref_tag);
        assert_eq!(reg.full_iri(&full_tag), "tag:P");
        assert_eq!(reg.full_iri(&pref_tag), "http://ex.org/w#P");
    }
}
