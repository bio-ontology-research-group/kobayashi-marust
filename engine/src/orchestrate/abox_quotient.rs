//! Fail-closed ABox quotient for large ABoxes over a nominal-free TBox.
//!
//! The classification of a *consistent* ontology `K = T ∪ A` whose TBox `T`
//! is closed under disjoint unions (nominal-free, no universal role, no keys,
//! no rules) equals the classification of `T` alone
//! (`NativeABox.entailsSubWith_iff_entailsSub_of_modelAmalgamation` in
//! `lean/ContextCalculus/HypertableauDisjointUnionABoxProjection.lean`).
//! What remains is a complete *consistency* decision for `K`. This module
//! builds a much smaller ABox `Q` such that
//!
//! ```text
//!     T ∪ Q consistent  ==>  T ∪ A consistent                          (1)
//! ```
//!
//! and hands `T ∪ Q` to the ordinary certified pipeline. If that pipeline
//! certifies `T ∪ Q` consistent, then `K` is consistent by (1), and the
//! taxonomy of `T ∪ Q` equals the taxonomy of `T`, which equals the taxonomy
//! of `K` (the theorem above applied to `Q` and to `A`). If `T ∪ Q` is
//! inconsistent, or the pipeline declines, nothing is published and the
//! unchanged ontology is classified as before: a quotient clash means
//! "defer", never "inconsistent".
//!
//! `Q` is obtained from `A` by three transformations, each satisfying (1):
//!
//! * **Component canonicalisation (S2).** Two connected components of the
//!   ABox graph that are equal up to a bijective renaming of individuals and a
//!   bijective renaming of `xsd:string` values that fixes every literal of the
//!   TBox (and is the identity on all other literals) are equi-consistent with
//!   `T`: a global data-value permutation that preserves every data range of
//!   `T` maps models of `T` to models of `T`. Since `T` is closed under
//!   disjoint unions, `T ∪ A` is consistent iff `T ∪ C` is consistent for every
//!   component `C`; one representative per isomorphism class suffices.
//!   String renaming is admitted only when no data range of the ontology can
//!   distinguish two string values outside the literal set of the ontology
//!   (no facet restriction, datatype definition, or string-derived datatype).
//! * **Homomorphic merging (S1).** OWL has no unique-name assumption. For any
//!   map `h` on individuals (fixing every individual that occurs outside the
//!   ABox), a model `I` of `T ∪ h(A)` yields a model of `T ∪ A` by
//!   interpreting `a` as `h(a)^I`. Individuals are merged by a key (asserted
//!   classes, values of count-restricted data properties, identity-assertion
//!   participation) refined along count-restricted object roles. The key only
//!   influences how often the merged ABox stays consistent, never soundness.
//! * **Data-value thinning.** Let `p` be a data property such that neither `p`
//!   nor any super-property is functional, used in a data max/exact
//!   cardinality, or disjoint with another data property. Adding a `p`-edge
//!   from an element to a value that no data range of the ontology can
//!   distinguish from a value the element already has for `p` preserves every
//!   axiom of `T`. A model of the thinned ABox (one renamable value per node
//!   and such property) therefore extends to a model of the complete ABox.
//!
//! Every input feature outside the admitted syntax declines: imports, rules,
//! keys, the universal object/data role, negative property assertions,
//! nominals (`ObjectOneOf`, `ObjectHasValue`) anywhere, comments, and any
//! malformed or unexpected token.

use std::borrow::Cow;
use std::collections::hash_map::DefaultHasher;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::hash::{Hash, Hasher};
use std::io::{Read, Seek, SeekFrom};
use std::path::Path;

use super::tmpfile::TempPath;
use super::OrchestrateError;

/// Minimum number of ABox assertions before the quotient is attempted.
const MIN_ABOX_ASSERTIONS: usize = 10_000;
/// Required reduction of the assertion count. The quotient attempt is a
/// complete classification of a smaller ontology and, when it is a source
/// subset, a certified inconsistency is accepted outright (see
/// `Quotient::subset_of_source`). A 2x reduction already pays for it: on the
/// frozen corpus every input with a 2x-8x reduction was faster through the
/// quotient (ORE 4410 117 -> 32 s, 10391 38 -> 1.1 s, 13526 43 -> 1.0 s,
/// 5544 4.1 -> 0.6 s) or failed both ways.
const MIN_REDUCTION: usize = 2;
/// Largest component that is canonicalised in S2.
const MAX_CANONICAL_COMPONENT: usize = 64;
const SAMPLE_BYTES: usize = 256 * 1024;
const XSD: &str = "http://www.w3.org/2001/XMLSchema#";
const XSD_STRING: &str = "<http://www.w3.org/2001/XMLSchema#string>";
const CANON_PREFIX: &str = "urn:km:abox-quotient:";
const OWL_THING: &str = "http://www.w3.org/2002/07/owl#Thing";
const OWL_NOTHING: &str = "http://www.w3.org/2002/07/owl#Nothing";
const OWL_THING_ANGLE: &str = "<http://www.w3.org/2002/07/owl#Thing>";
const OWL_NOTHING_ANGLE: &str = "<http://www.w3.org/2002/07/owl#Nothing>";
const OWL_TOP_OBJECT_PROPERTY_IRI: &str = "http://www.w3.org/2002/07/owl#topObjectProperty";
const OWL_TOP_DATA_PROPERTY_IRI: &str = "http://www.w3.org/2002/07/owl#topDataProperty";
const OWL_TOP_OBJECT_PROPERTY: &str = "<http://www.w3.org/2002/07/owl#topObjectProperty>";
const OWL_BOTTOM_OBJECT_PROPERTY: &str = "<http://www.w3.org/2002/07/owl#bottomObjectProperty>";
const OWL_TOP_DATA_PROPERTY: &str = "<http://www.w3.org/2002/07/owl#topDataProperty>";
const OWL_BOTTOM_DATA_PROPERTY: &str = "<http://www.w3.org/2002/07/owl#bottomDataProperty>";
const RDFS_LITERAL_ANGLE: &str = "<http://www.w3.org/2000/01/rdf-schema#Literal>";

/// Built quotient source plus provenance for diagnostics.
pub(super) struct Quotient {
    pub(super) path: TempPath,
    /// The ontology without its ABox. Present exactly when the TBox contains
    /// nominals; the taxonomy may then be published only if the TBox
    /// taxonomy equals the quotient taxonomy (sandwich argument).
    pub(super) tbox: Option<TempPath>,
    /// Atomic mode: `path` holds the TBox without any individual. The source
    /// is consistent iff none of these (full-IRI) classes is unsatisfiable.
    pub(super) atomic_classes: Option<Vec<String>>,
    /// Every quotient assertion is literally an assertion of the source ABox
    /// (same individuals, classes, roles and values). Then the quotient
    /// ontology is a subset of the source, so a certified inconsistency of
    /// the quotient is an inconsistency of the source (monotonicity).
    pub(super) subset_of_source: bool,
    pub(super) individuals: usize,
    pub(super) blocks: usize,
    pub(super) assertions: usize,
    pub(super) quotient_assertions: usize,
}

// ---------------------------------------------------------------------------
// Lexical layer: a strict subset of OWL 2 functional syntax.
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Tok<'a> {
    Open,
    Close,
    /// `<...>` including the brackets.
    Iri(&'a str),
    /// Prefixed name, keyword, number, or blank node.
    Word(&'a str),
    /// Complete literal: quoted lexical form plus optional `^^dt` / `@lang`.
    Lit(&'a str),
}

struct Lexer<'a> {
    text: &'a str,
    pos: usize,
}

impl<'a> Lexer<'a> {
    fn new(text: &'a str) -> Self {
        Lexer { text, pos: 0 }
    }

    /// Next token and its start offset. `Err(())` marks unsupported syntax.
    fn next(&mut self) -> Result<Option<(usize, Tok<'a>)>, ()> {
        let bytes = self.text.as_bytes();
        // Whitespace and comments (`#` to the end of the line, OWL 2
        // functional syntax section 2.4; the main parser's rule). The OWL API
        // writer puts banner comments between entity blocks, so without this
        // every Protégé/OWL API source lost the quotient (2026-12-01
        // plugin-timing profile, ore_ont_1886: 18 s instead of 2 s).
        loop {
            while self.pos < bytes.len() && bytes[self.pos].is_ascii_whitespace() {
                self.pos += 1;
            }
            if bytes.get(self.pos) != Some(&b'#') {
                break;
            }
            while self.pos < bytes.len() && bytes[self.pos] != b'\n' && bytes[self.pos] != b'\r' {
                self.pos += 1;
            }
        }
        if self.pos >= bytes.len() {
            return Ok(None);
        }
        let start = self.pos;
        let tok = match bytes[start] {
            b'(' => {
                self.pos += 1;
                Tok::Open
            }
            b')' => {
                self.pos += 1;
                Tok::Close
            }
            b'<' => {
                let end = memchr(b'>', &bytes[start..]).ok_or(())?;
                let iri = &self.text[start..start + end + 1];
                if iri[1..iri.len() - 1]
                    .bytes()
                    .any(|b| b.is_ascii_whitespace() || b == b'<' || b == b'"')
                {
                    return Err(());
                }
                self.pos = start + end + 1;
                Tok::Iri(iri)
            }
            b'"' => {
                let mut i = start + 1;
                loop {
                    match bytes.get(i) {
                        None => return Err(()),
                        Some(b'\\') => i += 2,
                        Some(b'"') => break,
                        Some(_) => i += 1,
                    }
                }
                i += 1;
                if bytes.get(i) == Some(&b'^') {
                    if bytes.get(i + 1) != Some(&b'^') {
                        return Err(());
                    }
                    i += 2;
                    if bytes.get(i) == Some(&b'<') {
                        let end = memchr(b'>', &bytes[i..]).ok_or(())?;
                        i += end + 1;
                    } else {
                        let len = word_len(&bytes[i..]);
                        if len == 0 {
                            return Err(());
                        }
                        i += len;
                    }
                } else if bytes.get(i) == Some(&b'@') {
                    i += 1;
                    let len = bytes[i..]
                        .iter()
                        .take_while(|b| b.is_ascii_alphanumeric() || **b == b'-')
                        .count();
                    if len == 0 {
                        return Err(());
                    }
                    i += len;
                }
                self.pos = i;
                Tok::Lit(&self.text[start..i])
            }
            _ => {
                let len = word_len(&bytes[start..]);
                if len == 0 {
                    return Err(());
                }
                self.pos = start + len;
                Tok::Word(&self.text[start..start + len])
            }
        };
        Ok(Some((start, tok)))
    }
}

fn memchr(needle: u8, haystack: &[u8]) -> Option<usize> {
    haystack.iter().position(|&b| b == needle)
}

fn word_len(bytes: &[u8]) -> usize {
    bytes
        .iter()
        .take_while(|&&b| {
            !(b.is_ascii_whitespace() || b == b'(' || b == b')' || b == b'"' || b == b'<' || b == b'#')
        })
        .count()
}

/// Split a literal into (quoted lexical form without quotes, suffix).
fn split_literal(lit: &str) -> Option<(&str, &str)> {
    let bytes = lit.as_bytes();
    let mut i = 1;
    while i < bytes.len() {
        match bytes[i] {
            b'\\' => i += 2,
            b'"' => return Some((&lit[1..i], &lit[i + 1..])),
            _ => i += 1,
        }
    }
    None
}

/// One top-level item inside `Ontology( ... )`.
struct Item<'a> {
    keyword: &'a str,
    start: usize,
    end: usize,
    /// Tokens strictly inside the item's outer parentheses.
    tokens: Vec<Tok<'a>>,
}

struct Document<'a> {
    prefixes: HashMap<&'a str, &'a str>,
    items: Vec<Item<'a>>,
    /// Offset of the closing parenthesis of `Ontology(`.
    close: usize,
}

fn parse_document(text: &str) -> Result<Document<'_>, ()> {
    let mut lexer = Lexer::new(text);
    let mut prefixes = HashMap::new();
    // Header: Prefix(name:=<iri>)* Ontology(
    loop {
        let (_, tok) = lexer.next()?.ok_or(())?;
        match tok {
            Tok::Word("Prefix") => {
                if lexer.next()?.map(|t| t.1) != Some(Tok::Open) {
                    return Err(());
                }
                let (_, name_tok) = lexer.next()?.ok_or(())?;
                let Tok::Word(name_raw) = name_tok else { return Err(()) };
                let name = if let Some(n) = name_raw.strip_suffix(":=") {
                    n
                } else if let Some(n) = name_raw.strip_suffix(':') {
                    let (_, eq_tok) = lexer.next()?.ok_or(())?;
                    if eq_tok != Tok::Word("=") {
                        return Err(());
                    }
                    n
                } else {
                    return Err(());
                };
                let (_, iri) = lexer.next()?.ok_or(())?;
                let Tok::Iri(iri) = iri else { return Err(()) };
                if lexer.next()?.map(|t| t.1) != Some(Tok::Close) {
                    return Err(());
                }
                prefixes.insert(name, &iri[1..iri.len() - 1]);
            }
            Tok::Word("Ontology") => {
                if lexer.next()?.map(|t| t.1) != Some(Tok::Open) {
                    return Err(());
                }
                break;
            }
            _ => return Err(()),
        }
    }
    // Reserved prefixes of OWL 2 functional syntax.
    for (name, iri) in [
        ("owl", "http://www.w3.org/2002/07/owl#"),
        ("rdf", "http://www.w3.org/1999/02/22-rdf-syntax-ns#"),
        ("rdfs", "http://www.w3.org/2000/01/rdf-schema#"),
        ("xsd", "http://www.w3.org/2001/XMLSchema#"),
        ("xml", "http://www.w3.org/XML/1998/namespace"),
    ] {
        prefixes.entry(name).or_insert(iri);
    }
    let mut items = Vec::new();
    let close;
    loop {
        let (start, tok) = lexer.next()?.ok_or(())?;
        match tok {
            Tok::Close => {
                close = start;
                break;
            }
            // Ontology IRI and version IRI.
            Tok::Iri(_) => continue,
            Tok::Word(keyword) => {
                if lexer.next()?.map(|t| t.1) != Some(Tok::Open) {
                    return Err(());
                }
                let mut depth = 1usize;
                let mut tokens = Vec::new();
                let end;
                loop {
                    let (offset, tok) = lexer.next()?.ok_or(())?;
                    match tok {
                        Tok::Open => depth += 1,
                        Tok::Close => {
                            depth -= 1;
                            if depth == 0 {
                                end = offset + 1;
                                break;
                            }
                        }
                        _ => {}
                    }
                    tokens.push(tok);
                }
                items.push(Item { keyword, start, end, tokens });
            }
            _ => return Err(()),
        }
    }
    if lexer.next()?.is_some() {
        return Err(());
    }
    Ok(Document { prefixes, items, close })
}

/// Split the argument tokens of an item (or nested expression) into
/// top-level arguments.
fn split_args<'t, 'a>(tokens: &'t [Tok<'a>]) -> Result<Vec<&'t [Tok<'a>]>, ()> {
    let mut args = Vec::new();
    let mut i = 0;
    while i < tokens.len() {
        let start = i;
        match tokens[i] {
            Tok::Word(_) if tokens.get(i + 1) == Some(&Tok::Open) => {
                let mut depth = 0usize;
                i += 1;
                loop {
                    match tokens.get(i).ok_or(())? {
                        Tok::Open => depth += 1,
                        Tok::Close => {
                            depth -= 1;
                            if depth == 0 {
                                break;
                            }
                        }
                        _ => {}
                    }
                    i += 1;
                }
                i += 1;
            }
            Tok::Open | Tok::Close => return Err(()),
            _ => i += 1,
        }
        args.push(&tokens[start..i]);
    }
    Ok(args)
}

fn is_annotation(arg: &[Tok<'_>]) -> bool {
    matches!(arg.first(), Some(Tok::Word("Annotation")))
}

struct Expander<'a> {
    prefixes: HashMap<&'a str, &'a str>,
}

impl<'a> Expander<'a> {
    /// Zero-allocation check whether an entity token expands to
    /// `target_no_brackets`.
    fn is_iri(&self, tok: &Tok<'a>, target_no_brackets: &str) -> bool {
        match *tok {
            Tok::Iri(iri) => {
                iri.len() == target_no_brackets.len() + 2
                    && &iri[1..iri.len() - 1] == target_no_brackets
            }
            Tok::Word(word) => {
                let Some(colon) = word.find(':') else { return false };
                let Some(&base) = self.prefixes.get(&word[..colon]) else { return false };
                let local = &word[colon + 1..];
                base.len() + local.len() == target_no_brackets.len()
                    && target_no_brackets.starts_with(base)
                    && &target_no_brackets[base.len()..] == local
            }
            _ => false,
        }
    }

    /// Full IRI (with brackets) for an IRI or prefixed-name entity token,
    /// borrowing zero-copy when the token is already an IRI or blank node.
    fn entity_cow(&self, tok: &Tok<'a>) -> Result<Cow<'a, str>, ()> {
        match *tok {
            Tok::Iri(iri) => Ok(Cow::Borrowed(iri)),
            Tok::Word(word) => {
                if word.starts_with("_:") {
                    return Ok(Cow::Borrowed(word));
                }
                let colon = word.find(':').ok_or(())?;
                let base = self.prefixes.get(&word[..colon]).ok_or(())?;
                Ok(Cow::Owned(format!("<{}{}>", base, &word[colon + 1..])))
            }
            _ => Err(()),
        }
    }

    /// Full IRI (with brackets) for an IRI or prefixed-name entity token.
    fn entity(&self, tok: &Tok<'a>) -> Result<String, ()> {
        self.entity_cow(tok).map(Cow::into_owned)
    }

    /// Canonical literal text: prefixed datatypes expanded, plain literals
    /// without a language tag written as `xsd:string` literals (same value).
    fn literal(&self, lit: &str) -> Result<String, ()> {
        let (lexical, suffix) = split_literal(lit).ok_or(())?;
        if suffix.is_empty() {
            return Ok(format!("\"{lexical}\"^^{XSD_STRING}"));
        }
        if suffix.starts_with('@') {
            return Ok(lit.to_string());
        }
        let datatype = suffix.strip_prefix("^^").ok_or(())?;
        let datatype = if datatype.starts_with('<') {
            datatype.to_string()
        } else {
            self.entity(&Tok::Word(datatype))?
        };
        Ok(format!("\"{lexical}\"^^{datatype}"))
    }

    /// Canonical single-space serialization of an expression with all
    /// prefixed names expanded.
    fn expression(&self, tokens: &[Tok<'a>]) -> Result<String, ()> {
        let mut out = String::new();
        let mut previous_open = true;
        for (index, tok) in tokens.iter().enumerate() {
            match tok {
                Tok::Open => {
                    out.push('(');
                    previous_open = true;
                    continue;
                }
                Tok::Close => {
                    out.push(')');
                    previous_open = false;
                    continue;
                }
                _ => {}
            }
            if !previous_open {
                out.push(' ');
            }
            previous_open = false;
            match tok {
                Tok::Iri(iri) => out.push_str(iri),
                Tok::Lit(lit) => out.push_str(&self.literal(lit)?),
                Tok::Word(word) => {
                    let keyword = tokens.get(index + 1) == Some(&Tok::Open)
                        || word.bytes().all(|b| b.is_ascii_digit());
                    if keyword {
                        out.push_str(word);
                    } else {
                        out.push_str(&self.entity(tok)?);
                    }
                }
                Tok::Open | Tok::Close => unreachable!(),
            }
        }
        Ok(out)
    }
}

// ---------------------------------------------------------------------------
// Semantic screen of the non-ABox part.
// ---------------------------------------------------------------------------

const DECLINED_KEYWORDS: &[&str] = &[
    "ObjectOneOf",
    "ObjectHasValue",
    "HasKey",
    "DLSafeRule",
    "Import",
    "NegativeObjectPropertyAssertion",
    "NegativeDataPropertyAssertion",
];
const UNIVERSAL_ROLES: &[&str] = &[
    OWL_TOP_OBJECT_PROPERTY,
    OWL_TOP_DATA_PROPERTY,
    OWL_BOTTOM_OBJECT_PROPERTY,
    OWL_BOTTOM_DATA_PROPERTY,
];

// ---------------------------------------------------------------------------
// General sound OWL 2 tautology detection.
// ---------------------------------------------------------------------------

fn parse_ope(expander: &Expander<'_>, arg: &[Tok<'_>]) -> Option<(String, bool)> {
    match arg {
        [tok] => expander.entity(tok).ok().map(|iri| (iri, false)),
        [Tok::Word("ObjectInverseOf"), Tok::Open, tok, Tok::Close] => {
            expander.entity(tok).ok().map(|iri| (iri, true))
        }
        _ => None,
    }
}

fn is_top_ope(expander: &Expander<'_>, arg: &[Tok<'_>]) -> bool {
    parse_ope(expander, arg).is_some_and(|(iri, _)| iri == OWL_TOP_OBJECT_PROPERTY)
}

fn is_bottom_ope(expander: &Expander<'_>, arg: &[Tok<'_>]) -> bool {
    parse_ope(expander, arg).is_some_and(|(iri, _)| iri == OWL_BOTTOM_OBJECT_PROPERTY)
}

fn canonical_ope(expander: &Expander<'_>, arg: &[Tok<'_>]) -> Option<(String, bool)> {
    let (iri, inv) = parse_ope(expander, arg)?;
    if iri == OWL_TOP_OBJECT_PROPERTY || iri == OWL_BOTTOM_OBJECT_PROPERTY {
        Some((iri, false))
    } else {
        Some((iri, inv))
    }
}

fn parse_dpe(expander: &Expander<'_>, arg: &[Tok<'_>]) -> Option<String> {
    match arg {
        [tok] => expander.entity(tok).ok(),
        _ => None,
    }
}

fn is_top_dpe(expander: &Expander<'_>, arg: &[Tok<'_>]) -> bool {
    parse_dpe(expander, arg).as_deref() == Some(OWL_TOP_DATA_PROPERTY)
}

fn is_bottom_dpe(expander: &Expander<'_>, arg: &[Tok<'_>]) -> bool {
    parse_dpe(expander, arg).as_deref() == Some(OWL_BOTTOM_DATA_PROPERTY)
}

fn split_call<'t, 'a>(arg: &'t [Tok<'a>]) -> Option<(&'a str, Vec<&'t [Tok<'a>]>)> {
    if arg.len() < 3 {
        return None;
    }
    let Tok::Word(head) = arg[0] else { return None };
    if arg[1] != Tok::Open || *arg.last()? != Tok::Close {
        return None;
    }
    let inner = split_args(&arg[2..arg.len() - 1]).ok()?;
    Some((head, inner))
}

fn parse_nonneg_int(arg: &[Tok<'_>]) -> Option<u64> {
    match arg {
        [Tok::Word(w)] => w.parse().ok(),
        _ => None,
    }
}

fn is_top_data_range(expander: &Expander<'_>, arg: &[Tok<'_>], depth: usize) -> bool {
    if depth > 32 {
        return false;
    }
    if let [tok] = arg {
        return expander.entity(tok).ok().as_deref() == Some(RDFS_LITERAL_ANGLE);
    }
    let Some((head, inner)) = split_call(arg) else { return false };
    match head {
        "DataComplementOf" if inner.len() == 1 => is_bottom_data_range(expander, inner[0], depth + 1),
        "DataUnionOf" if !inner.is_empty() => {
            inner.iter().any(|d| is_top_data_range(expander, d, depth + 1))
        }
        "DataIntersectionOf" if !inner.is_empty() => {
            inner.iter().all(|d| is_top_data_range(expander, d, depth + 1))
        }
        _ => false,
    }
}

fn is_bottom_data_range(expander: &Expander<'_>, arg: &[Tok<'_>], depth: usize) -> bool {
    if depth > 32 {
        return false;
    }
    let Some((head, inner)) = split_call(arg) else { return false };
    match head {
        "DataComplementOf" if inner.len() == 1 => is_top_data_range(expander, inner[0], depth + 1),
        "DataIntersectionOf" if !inner.is_empty() => {
            inner.iter().any(|d| is_bottom_data_range(expander, d, depth + 1))
        }
        "DataUnionOf" if !inner.is_empty() => {
            inner.iter().all(|d| is_bottom_data_range(expander, d, depth + 1))
        }
        _ => false,
    }
}

fn is_top_class(expander: &Expander<'_>, arg: &[Tok<'_>], depth: usize) -> bool {
    if depth > 32 {
        return false;
    }
    if let [tok] = arg {
        return expander.entity(tok).ok().as_deref() == Some(OWL_THING_ANGLE);
    }
    let Some((head, inner)) = split_call(arg) else { return false };
    match head {
        "ObjectComplementOf" if inner.len() == 1 => is_bottom_class(expander, inner[0], depth + 1),
        "ObjectUnionOf" if !inner.is_empty() => {
            inner.iter().any(|c| is_top_class(expander, c, depth + 1))
        }
        "ObjectIntersectionOf" if !inner.is_empty() => {
            inner.iter().all(|c| is_top_class(expander, c, depth + 1))
        }
        "ObjectAllValuesFrom" if inner.len() == 2 => {
            is_bottom_ope(expander, inner[0]) || is_top_class(expander, inner[1], depth + 1)
        }
        "ObjectHasSelf" if inner.len() == 1 => is_top_ope(expander, inner[0]),
        "ObjectMinCardinality" if inner.len() == 2 || inner.len() == 3 => {
            parse_nonneg_int(inner[0]) == Some(0) && parse_ope(expander, inner[1]).is_some()
        }
        "ObjectMaxCardinality" if inner.len() == 2 || inner.len() == 3 => {
            parse_nonneg_int(inner[0]).is_some()
                && (is_bottom_ope(expander, inner[1])
                    || (inner.len() == 3 && is_bottom_class(expander, inner[2], depth + 1)))
        }
        "ObjectExactCardinality" if inner.len() == 2 || inner.len() == 3 => {
            parse_nonneg_int(inner[0]) == Some(0)
                && (is_bottom_ope(expander, inner[1])
                    || (inner.len() == 3 && is_bottom_class(expander, inner[2], depth + 1)))
        }
        "DataAllValuesFrom" if inner.len() == 2 => {
            is_bottom_dpe(expander, inner[0]) || is_top_data_range(expander, inner[1], depth + 1)
        }
        "DataMinCardinality" if inner.len() == 2 || inner.len() == 3 => {
            parse_nonneg_int(inner[0]) == Some(0) && parse_dpe(expander, inner[1]).is_some()
        }
        "DataMaxCardinality" if inner.len() == 2 || inner.len() == 3 => {
            parse_nonneg_int(inner[0]).is_some()
                && (is_bottom_dpe(expander, inner[1])
                    || (inner.len() == 3 && is_bottom_data_range(expander, inner[2], depth + 1)))
        }
        "DataExactCardinality" if inner.len() == 2 || inner.len() == 3 => {
            parse_nonneg_int(inner[0]) == Some(0)
                && (is_bottom_dpe(expander, inner[1])
                    || (inner.len() == 3 && is_bottom_data_range(expander, inner[2], depth + 1)))
        }
        _ => false,
    }
}

fn is_bottom_class(expander: &Expander<'_>, arg: &[Tok<'_>], depth: usize) -> bool {
    if depth > 32 {
        return false;
    }
    if let [tok] = arg {
        return expander.entity(tok).ok().as_deref() == Some(OWL_NOTHING_ANGLE);
    }
    let Some((head, inner)) = split_call(arg) else { return false };
    match head {
        "ObjectComplementOf" if inner.len() == 1 => is_top_class(expander, inner[0], depth + 1),
        "ObjectIntersectionOf" if !inner.is_empty() => {
            inner.iter().any(|c| is_bottom_class(expander, c, depth + 1))
        }
        "ObjectUnionOf" if !inner.is_empty() => {
            inner.iter().all(|c| is_bottom_class(expander, c, depth + 1))
        }
        "ObjectSomeValuesFrom" if inner.len() == 2 => {
            is_bottom_ope(expander, inner[0]) || is_bottom_class(expander, inner[1], depth + 1)
        }
        "ObjectHasValue" if inner.len() == 2 => is_bottom_ope(expander, inner[0]),
        "ObjectHasSelf" if inner.len() == 1 => is_bottom_ope(expander, inner[0]),
        "ObjectMinCardinality" | "ObjectExactCardinality" if inner.len() == 2 || inner.len() == 3 => {
            parse_nonneg_int(inner[0]).is_some_and(|n| n >= 1)
                && (is_bottom_ope(expander, inner[1])
                    || (inner.len() == 3 && is_bottom_class(expander, inner[2], depth + 1)))
        }
        "DataSomeValuesFrom" if inner.len() == 2 => {
            is_bottom_dpe(expander, inner[0]) || is_bottom_data_range(expander, inner[1], depth + 1)
        }
        "DataHasValue" if inner.len() == 2 => is_bottom_dpe(expander, inner[0]),
        "DataMinCardinality" | "DataExactCardinality" if inner.len() == 2 || inner.len() == 3 => {
            parse_nonneg_int(inner[0]).is_some_and(|n| n >= 1)
                && (is_bottom_dpe(expander, inner[1])
                    || (inner.len() == 3 && is_bottom_data_range(expander, inner[2], depth + 1)))
        }
        _ => false,
    }
}

fn is_haskey_tautology(expander: &Expander<'_>, tokens: &[Tok<'_>]) -> bool {
    let mut i = 0usize;
    let next_expr = |tokens: &[Tok<'_>], idx: &mut usize| -> Option<(usize, usize)> {
        let start = *idx;
        if start >= tokens.len() {
            return None;
        }
        match tokens[start] {
            Tok::Word(w) if !w.contains(':') && tokens.get(start + 1) == Some(&Tok::Open) => {
                let end = matching_close(tokens, start + 1).ok()? + 1;
                *idx = end;
                Some((start, end))
            }
            Tok::Open => {
                let end = matching_close(tokens, start).ok()? + 1;
                *idx = end;
                Some((start, end))
            }
            Tok::Close => None,
            _ => {
                *idx = start + 1;
                Some((start, start + 1))
            }
        }
    };
    let mut parts: Vec<&[Tok<'_>]> = Vec::new();
    while i < tokens.len() {
        let Some((s, e)) = next_expr(tokens, &mut i) else { return false };
        let slice = &tokens[s..e];
        if !is_annotation(slice) {
            parts.push(slice);
        }
    }
    if parts.len() != 3 {
        return false;
    }
    if is_bottom_class(expander, parts[0], 0) {
        return true;
    }
    let has_bottom_ope = parts[1].first() == Some(&Tok::Open)
        && parts[1].last() == Some(&Tok::Close)
        && split_args(&parts[1][1..parts[1].len() - 1])
            .is_ok_and(|opes| opes.iter().any(|o| is_bottom_ope(expander, o)));
    let has_bottom_dpe = parts[2].first() == Some(&Tok::Open)
        && parts[2].last() == Some(&Tok::Close)
        && split_args(&parts[2][1..parts[2].len() - 1])
            .is_ok_and(|dpes| dpes.iter().any(|d| is_bottom_dpe(expander, d)));
    has_bottom_ope || has_bottom_dpe
}

/// Whether `item` is an OWL 2 Direct Semantics tautology (satisfied by every
/// interpretation). Soundness-first: returns `false` on any doubt.
fn is_tautology_item(expander: &Expander<'_>, item: &Item<'_>) -> bool {
    if item.keyword == "HasKey" {
        return is_haskey_tautology(expander, &item.tokens);
    }
    let Ok(raw_args) = split_args(&item.tokens) else { return false };
    let args: Vec<_> = raw_args.into_iter().filter(|a| !is_annotation(a)).collect();
    match item.keyword {
        "SubObjectPropertyOf" if args.len() == 2 => {
            if is_top_ope(expander, args[1]) || is_bottom_ope(expander, args[0]) {
                return true;
            }
            if let Some(("ObjectPropertyChain", members)) = split_call(args[0]) {
                if !members.is_empty() && members.iter().any(|m| is_bottom_ope(expander, m)) {
                    return true;
                }
            }
            canonical_ope(expander, args[0])
                .zip(canonical_ope(expander, args[1]))
                .is_some_and(|(a, b)| a == b)
        }
        "EquivalentObjectProperties" if args.len() >= 2 => {
            let Some(first) = canonical_ope(expander, args[0]) else { return false };
            args[1..].iter().all(|a| canonical_ope(expander, a).as_ref() == Some(&first))
        }
        "InverseObjectProperties" if args.len() == 2 => {
            (is_top_ope(expander, args[0]) && is_top_ope(expander, args[1]))
                || (is_bottom_ope(expander, args[0]) && is_bottom_ope(expander, args[1]))
        }
        "DisjointObjectProperties" if args.len() >= 2 => {
            args.iter().filter(|a| !is_bottom_ope(expander, a)).count() <= 1
        }
        "ReflexiveObjectProperty" if args.len() == 1 => is_top_ope(expander, args[0]),
        "SymmetricObjectProperty" | "TransitiveObjectProperty" if args.len() == 1 => {
            is_top_ope(expander, args[0]) || is_bottom_ope(expander, args[0])
        }
        "FunctionalObjectProperty"
        | "InverseFunctionalObjectProperty"
        | "IrreflexiveObjectProperty"
        | "AsymmetricObjectProperty"
            if args.len() == 1 =>
        {
            is_bottom_ope(expander, args[0])
        }
        "ObjectPropertyDomain" | "ObjectPropertyRange" if args.len() == 2 => {
            is_bottom_ope(expander, args[0]) || is_top_class(expander, args[1], 0)
        }
        "SubDataPropertyOf" if args.len() == 2 => {
            is_top_dpe(expander, args[1])
                || is_bottom_dpe(expander, args[0])
                || parse_dpe(expander, args[0])
                    .zip(parse_dpe(expander, args[1]))
                    .is_some_and(|(a, b)| a == b)
        }
        "EquivalentDataProperties" if args.len() >= 2 => {
            let Some(first) = parse_dpe(expander, args[0]) else { return false };
            args[1..].iter().all(|a| parse_dpe(expander, a).as_ref() == Some(&first))
        }
        "DisjointDataProperties" if args.len() >= 2 => {
            args.iter().filter(|a| !is_bottom_dpe(expander, a)).count() <= 1
        }
        "FunctionalDataProperty" if args.len() == 1 => is_bottom_dpe(expander, args[0]),
        "DataPropertyDomain" if args.len() == 2 => {
            is_bottom_dpe(expander, args[0]) || is_top_class(expander, args[1], 0)
        }
        "DataPropertyRange" if args.len() == 2 => {
            is_bottom_dpe(expander, args[0]) || is_top_data_range(expander, args[1], 0)
        }
        "SubClassOf" if args.len() == 2 => {
            if is_bottom_class(expander, args[0], 0) || is_top_class(expander, args[1], 0) {
                return true;
            }
            if let (Ok(l), Ok(r)) = (expander.expression(args[0]), expander.expression(args[1])) {
                if l == r {
                    return true;
                }
            }
            if let Some(("ObjectSomeValuesFrom", inner)) = split_call(args[1]) {
                if inner.len() == 2 && is_top_ope(expander, inner[0]) {
                    if let (Ok(l), Ok(f)) =
                        (expander.expression(args[0]), expander.expression(inner[1]))
                    {
                        if l == f {
                            return true;
                        }
                    }
                }
            }
            if let Some(("ObjectAllValuesFrom", inner)) = split_call(args[0]) {
                if inner.len() == 2 && is_top_ope(expander, inner[0]) {
                    if let (Ok(f), Ok(r)) =
                        (expander.expression(inner[1]), expander.expression(args[1]))
                    {
                        if f == r {
                            return true;
                        }
                    }
                }
            }
            false
        }
        "EquivalentClasses" if args.len() >= 2 => {
            if args.iter().all(|c| is_top_class(expander, c, 0))
                || args.iter().all(|c| is_bottom_class(expander, c, 0))
            {
                return true;
            }
            let Ok(first) = expander.expression(args[0]) else { return false };
            args[1..].iter().all(|c| expander.expression(c).ok().as_deref() == Some(first.as_str()))
        }
        "DisjointClasses" if args.len() >= 2 => {
            args.iter().filter(|c| !is_bottom_class(expander, c, 0)).count() <= 1
        }
        "DisjointUnion" if args.len() >= 3 => {
            args.iter().all(|c| is_bottom_class(expander, c, 0))
        }
        "ClassAssertion" if args.len() == 2 => is_top_class(expander, args[0], 0),
        "ObjectPropertyAssertion" if args.len() == 3 => is_top_ope(expander, args[0]),
        "NegativeObjectPropertyAssertion" if args.len() == 3 => is_bottom_ope(expander, args[0]),
        "DataPropertyAssertion" if args.len() == 3 => {
            is_top_dpe(expander, args[0]) && matches!(args[2], [Tok::Lit(_)])
        }
        "NegativeDataPropertyAssertion" if args.len() == 3 => {
            is_bottom_dpe(expander, args[0]) && matches!(args[2], [Tok::Lit(_)])
        }
        "SameIndividual" if args.len() >= 2 => {
            let Ok(first) = individual(expander, args[0]) else { return false };
            args[1..].iter().all(|a| individual(expander, a).ok().as_deref() == Some(first.as_str()))
        }
        _ => false,
    }
}

/// Fast zero-allocation prefilter so large ABoxes avoid allocating `split_args`
/// vectors inside [`is_tautology_item`] on ordinary ground assertions.
fn may_be_tautology_item(expander: &Expander<'_>, item: &Item<'_>) -> bool {
    match item.keyword {
        "DifferentIndividuals" => false,
        "ClassAssertion" => {
            item.tokens.len() != 2 || expander.is_iri(&item.tokens[0], OWL_THING)
        }
        "ObjectPropertyAssertion" => {
            item.tokens.len() != 3 || expander.is_iri(&item.tokens[0], OWL_TOP_OBJECT_PROPERTY_IRI)
        }
        "DataPropertyAssertion" => {
            item.tokens.len() != 3 || expander.is_iri(&item.tokens[0], OWL_TOP_DATA_PROPERTY_IRI)
        }
        _ => true,
    }
}

fn is_owl2_datatype_angle(name: &str) -> bool {
    name.strip_prefix('<')
        .and_then(|s| s.strip_suffix('>'))
        .is_some_and(crate::frontend::free_datatypes::owl2_datatype)
}

fn data_range_has_unknown_datatype(expander: &Expander<'_>, arg: &[Tok<'_>], depth: usize) -> bool {
    if depth > 32 {
        return true;
    }
    if let [tok] = arg {
        return match expander.entity(tok) {
            Ok(name) => !is_owl2_datatype_angle(&name),
            Err(()) => true,
        };
    }
    let Some((head, inner)) = split_call(arg) else { return true };
    match head {
        "DataComplementOf" if inner.len() == 1 => {
            data_range_has_unknown_datatype(expander, inner[0], depth + 1)
        }
        "DataIntersectionOf" | "DataUnionOf" if !inner.is_empty() => {
            inner.iter().any(|d| data_range_has_unknown_datatype(expander, d, depth + 1))
        }
        "DataOneOf" => inner.iter().any(|member| {
            let [Tok::Lit(lit)] = member else { return true };
            let Some((_, suffix)) = split_literal(lit) else { return true };
            if suffix.is_empty() || suffix.starts_with('@') {
                return false;
            }
            let Some(datatype) = suffix.strip_prefix("^^") else { return true };
            let dt_angle = if datatype.starts_with('<') {
                datatype.to_string()
            } else {
                match expander.entity(&Tok::Word(datatype)) {
                    Ok(name) => name,
                    Err(()) => return true,
                }
            };
            !is_owl2_datatype_angle(&dt_angle) || dt_angle == RDFS_LITERAL_ANGLE
        }),
        "DatatypeRestriction" => true,
        _ => true,
    }
}

fn matching_close(tokens: &[Tok<'_>], open_idx: usize) -> Result<usize, ()> {
    let mut depth = 0usize;
    let mut end = open_idx;
    loop {
        match tokens.get(end).ok_or(())? {
            Tok::Open => depth += 1,
            Tok::Close => {
                depth -= 1;
                if depth == 0 {
                    return Ok(end);
                }
            }
            _ => {}
        }
        end += 1;
    }
}
/// Datatypes whose membership of an `xsd:string` value depends on the value.
const STRING_DERIVED: &[&str] = &[
    "normalizedString",
    "token",
    "language",
    "Name",
    "NCName",
    "NMTOKEN",
    "NMTOKENS",
    "ID",
    "IDREF",
    "IDREFS",
    "ENTITY",
    "ENTITIES",
];
/// The integer datatypes, as `'static` class names of the value abstraction.
const INTEGER_CLASSES: &[&str] = &[
    "integer", "nonNegativeInteger", "positiveInteger", "nonPositiveInteger", "negativeInteger",
    "long", "int", "short", "byte", "unsignedLong", "unsignedInt", "unsignedShort", "unsignedByte",
];
const IGNORED_ITEMS: &[&str] = &[
    "Declaration",
    "Annotation",
    "AnnotationAssertion",
    "SubAnnotationPropertyOf",
    "AnnotationPropertyDomain",
    "AnnotationPropertyRange",
];

#[derive(Default)]
struct Screen {
    /// Data properties with a direct count restriction.
    counted_data: HashSet<String>,
    /// Object roles with a direct count restriction (merge effectiveness only).
    counted_roles: HashSet<String>,
    /// (sub, super) data-property edges.
    data_edges: Vec<(String, String)>,
    /// (sub, super) object-property edges, inverse pairs in both directions.
    role_edges: Vec<(String, String)>,
    /// Oriented (sub, super) object-property edges `((r, inv), (s, inv))`
    /// for identifying individuals with asserted incoming/outgoing guarded edges.
    oriented_role_edges: Vec<((String, bool), (String, bool))>,
    /// Oriented object property expressions `(role_iri, is_inv)` subject to an
    /// upper/exact (>=1) or lower (>=2) cardinality restriction or
    /// functionality / inverse-functionality. Every block duplicated by S3
    /// value abstraction receives `∀(r, !is_inv).⊥` so no guarded edge can
    /// enter a duplicated element in any model of the quotient.
    guarded_roles: BTreeSet<(String, bool)>,
    /// Lexical forms of literals outside data-property assertions.
    literals: HashSet<String>,
    /// A data range may distinguish values of one datatype class.
    string_sensitive: bool,
    /// Individuals occurring in TBox nominals (`ObjectOneOf`, `ObjectHasValue`).
    nominal_individuals: HashSet<String>,
    /// A construct that breaks the unguarded copy construction of S3:
    /// inverse roles, symmetric, reflexive or inverse-functional properties,
    /// `ObjectHasSelf`, or disjoint data properties. When false (and no TBox
    /// nominals and at most one asserted successor per counted object role),
    /// S3 runs the unguarded copy-safe mode; otherwise it falls back to
    /// guarded `π`-pullback.
    copy_unsafe: bool,
    /// Datatype names occurring outside data-property assertions.
    datatypes: HashSet<String>,
    /// Object roles under a min cardinality (a `≤` under negation, or a
    /// count read on the left of an inclusion).
    min_card_roles: HashSet<String>,
    /// Data properties declared functional.
    functional_data: HashSet<String>,
    /// Data properties declared disjoint with another data property.
    disjoint_data: HashSet<String>,
    /// Data properties under a non-trivial data cardinality restriction
    /// (max, exact, min >= 2, or qualified min 1 with range != rdfs:Literal).
    cardinality_data: HashSet<String>,
}

impl Screen {
    /// Inspect one non-ABox item, or a class expression of an ABox item.
    fn observe(
        &mut self,
        expander: &Expander<'_>,
        keyword: &str,
        tokens: &[Tok<'_>],
        allow_nominals: bool,
    ) -> Result<(), ()> {
        if DECLINED_KEYWORDS.contains(&keyword) {
            return Err(());
        }
        if keyword == "DatatypeDefinition" {
            self.string_sensitive = true;
        }
        let args = split_args(tokens)?;
        let args: Vec<_> = args.into_iter().filter(|arg| !is_annotation(arg)).collect();
        let entities = |args: &[&[Tok<'_>]]| -> Result<Vec<String>, ()> {
            args.iter()
                .map(|arg| if arg.len() == 1 { expander.entity(&arg[0]) } else { Err(()) })
                .collect()
        };
        if matches!(
            keyword,
            "SymmetricObjectProperty"
                | "ReflexiveObjectProperty"
                | "InverseObjectProperties"
                | "InverseFunctionalObjectProperty"
                | "DisjointDataProperties"
        ) {
            self.copy_unsafe = true;
        }
        match keyword {
            "FunctionalDataProperty" => {
                let names = entities(&args)?;
                self.functional_data.extend(names.iter().cloned());
                self.counted_data.extend(names);
            }
            "DisjointDataProperties" => {
                let names = entities(&args)?;
                self.disjoint_data.extend(names.iter().cloned());
                self.counted_data.extend(names);
            }
            "DataPropertyRange" => {
                if args.len() == 2 && data_range_has_unknown_datatype(expander, args[1], 0) {
                    self.string_sensitive = true;
                }
            }
            "FunctionalObjectProperty" => {
                if let [arg] = args.as_slice() {
                    let (r, is_inv) = parse_ope(expander, arg).ok_or(())?;
                    self.counted_roles.insert(r.clone());
                    self.guarded_roles.insert((r, is_inv));
                } else {
                    return Err(());
                }
            }
            "InverseFunctionalObjectProperty" => {
                if let [arg] = args.as_slice() {
                    let (r, is_inv) = parse_ope(expander, arg).ok_or(())?;
                    self.counted_roles.insert(r.clone());
                    self.guarded_roles.insert((r, !is_inv));
                } else {
                    return Err(());
                }
            }
            "SubDataPropertyOf" => {
                let names = entities(&args)?;
                if names.len() != 2 {
                    return Err(());
                }
                self.data_edges.push((names[0].clone(), names[1].clone()));
            }
            "EquivalentDataProperties" => {
                let names = entities(&args)?;
                for left in &names {
                    for right in &names {
                        self.data_edges.push((left.clone(), right.clone()));
                    }
                }
            }
            "SubObjectPropertyOf" => {
                if args.len() != 2 {
                    return Err(());
                }
                let sup_ope = parse_ope(expander, args[1]).ok_or(())?;
                if !matches!(args[0].first(), Some(Tok::Word("ObjectPropertyChain"))) {
                    let sub_ope = parse_ope(expander, args[0]).ok_or(())?;
                    self.role_edges.push((sub_ope.0.clone(), sup_ope.0.clone()));
                    self.role_edges.push((sup_ope.0.clone(), sub_ope.0.clone()));
                    self.oriented_role_edges
                        .push(((sub_ope.0.clone(), sub_ope.1), (sup_ope.0.clone(), sup_ope.1)));
                    self.oriented_role_edges
                        .push(((sub_ope.0, !sub_ope.1), (sup_ope.0, !sup_ope.1)));
                }
            }
            "EquivalentObjectProperties" => {
                let opes: Vec<(String, bool)> = args
                    .iter()
                    .map(|arg| parse_ope(expander, arg).ok_or(()))
                    .collect::<Result<_, _>>()?;
                for left in &opes {
                    for right in &opes {
                        self.role_edges.push((left.0.clone(), right.0.clone()));
                        if left != right {
                            self.oriented_role_edges.push((left.clone(), right.clone()));
                            self.oriented_role_edges
                                .push(((left.0.clone(), !left.1), (right.0.clone(), !right.1)));
                        }
                    }
                }
            }
            "InverseObjectProperties" => {
                if args.len() != 2 {
                    return Err(());
                }
                let a = parse_ope(expander, args[0]).ok_or(())?;
                let b = parse_ope(expander, args[1]).ok_or(())?;
                self.role_edges.push((a.0.clone(), b.0.clone()));
                self.role_edges.push((b.0.clone(), a.0.clone()));
                self.oriented_role_edges.push((a.clone(), (b.0.clone(), !b.1)));
                self.oriented_role_edges.push(((b.0.clone(), !b.1), a.clone()));
                self.oriented_role_edges.push(((a.0.clone(), !a.1), b.clone()));
                self.oriented_role_edges.push((b, (a.0, !a.1)));
            }
            "SymmetricObjectProperty" => {
                if let [arg] = args.as_slice() {
                    let a = parse_ope(expander, arg).ok_or(())?;
                    self.oriented_role_edges.push((a.clone(), (a.0.clone(), !a.1)));
                    self.oriented_role_edges.push(((a.0.clone(), !a.1), a));
                }
            }
            _ => {}
        }
        // Nested constructors anywhere in the item.
        for (index, tok) in tokens.iter().enumerate() {
            match *tok {
                Tok::Word(word) if tokens.get(index + 1) == Some(&Tok::Open) => {
                    if matches!(word, "ObjectInverseOf" | "ObjectHasSelf") {
                        self.copy_unsafe = true;
                    }
                    if allow_nominals && matches!(word, "ObjectOneOf" | "ObjectHasValue") {
                        // TBox nominal: record its individuals; the caller
                        // pins them and requires the TBox sandwich check.
                        let end = matching_close(tokens, index + 1)?;
                        let inner = split_args(&tokens[index + 2..end])?;
                        let members: &[&[Tok<'_>]] = if word == "ObjectHasValue" {
                            if inner.len() != 2 {
                                return Err(());
                            }
                            &inner[1..]
                        } else {
                            &inner
                        };
                        for member in members {
                            self.nominal_individuals.insert(individual(expander, member)?);
                        }
                        continue;
                    }
                    if DECLINED_KEYWORDS.contains(&word) {
                        return Err(());
                    }
                    match word {
                        "DatatypeRestriction" | "DatatypeDefinition" => self.string_sensitive = true,
                        "DataSomeValuesFrom" | "DataAllValuesFrom" => {
                            let end = matching_close(tokens, index + 1)?;
                            let inner = split_args(&tokens[index + 2..end])?;
                            if inner.len() != 2
                                || data_range_has_unknown_datatype(expander, inner[1], 0)
                            {
                                self.string_sensitive = true;
                            }
                        }
                        "DataMinCardinality" | "DataMaxCardinality" | "DataExactCardinality" => {
                            let end = matching_close(tokens, index + 1)?;
                            let inner = split_args(&tokens[index + 2..end])?;
                            if inner.len() != 2 && inner.len() != 3 {
                                return Err(());
                            }
                            let n = parse_nonneg_int(inner[0]);
                            let name = parse_dpe(expander, inner[1]).ok_or(())?;
                            if inner.len() == 3
                                && data_range_has_unknown_datatype(expander, inner[2], 0)
                            {
                                self.string_sensitive = true;
                            }
                            let unqual_min01 = word == "DataMinCardinality"
                                && matches!(n, Some(0 | 1))
                                && (inner.len() == 2
                                    || is_top_data_range(expander, inner[2], 0));
                            if !unqual_min01 {
                                self.cardinality_data.insert(name.clone());
                                self.counted_data.insert(name);
                            }
                        }
                        "ObjectMinCardinality" => {
                            let end = matching_close(tokens, index + 1)?;
                            let inner = split_args(&tokens[index + 2..end])?;
                            if inner.len() != 2 && inner.len() != 3 {
                                return Err(());
                            }
                            let n = parse_nonneg_int(inner[0]);
                            let (r_iri, is_inv) = parse_ope(expander, inner[1]).ok_or(())?;
                            self.min_card_roles.insert(r_iri.clone());
                            if !matches!(n, Some(0 | 1)) {
                                self.guarded_roles.insert((r_iri, is_inv));
                            }
                        }
                        "ObjectMaxCardinality" | "ObjectExactCardinality" => {
                            let end = matching_close(tokens, index + 1)?;
                            let inner = split_args(&tokens[index + 2..end])?;
                            if inner.len() != 2 && inner.len() != 3 {
                                return Err(());
                            }
                            let n = parse_nonneg_int(inner[0]);
                            let (r_iri, is_inv) = parse_ope(expander, inner[1]).ok_or(())?;
                            self.counted_roles.insert(r_iri.clone());
                            if n != Some(0) {
                                self.guarded_roles.insert((r_iri, is_inv));
                            }
                        }
                        _ => {}
                    }
                }
                Tok::Word(_) | Tok::Iri(_) => {
                    if tokens.get(index + 1) == Some(&Tok::Open) {
                        continue;
                    }
                    if let Tok::Word(word) = tok {
                        if word.bytes().all(|b| b.is_ascii_digit()) {
                            continue;
                        }
                    }
                    let name = expander.entity(tok)?;
                    if UNIVERSAL_ROLES.contains(&name.as_str()) {
                        return Err(());
                    }
                    if is_owl2_datatype_angle(&name) {
                        self.datatypes.insert(name.clone());
                    }
                    if let Some(local) = name
                        .strip_prefix('<')
                        .and_then(|name| name.strip_prefix(XSD))
                        .and_then(|name| name.strip_suffix('>'))
                    {
                        if STRING_DERIVED.contains(&local) {
                            self.string_sensitive = true;
                        }
                    }
                }
                Tok::Lit(lit) => {
                    let (lexical, suffix) = split_literal(lit).ok_or(())?;
                    if let Some(datatype) = suffix.strip_prefix("^^") {
                        let name = if datatype.starts_with('<') {
                            datatype.to_string()
                        } else {
                            expander.entity(&Tok::Word(datatype))?
                        };
                        if let Some(local) = name
                            .strip_prefix('<')
                            .and_then(|name| name.strip_prefix(XSD))
                            .and_then(|name| name.strip_suffix('>'))
                        {
                            if STRING_DERIVED.contains(&local) {
                                self.string_sensitive = true;
                            }
                        }
                    }
                    self.literals.insert(lexical.to_string());
                }
                _ => {}
            }
        }
        Ok(())
    }

    /// Data properties whose own or inherited count restriction makes their
    /// values non-thinnable.
    fn restricted_data(&self) -> HashSet<String> {
        downward_closure(&self.counted_data, &self.data_edges)
    }

    fn restricted_roles(&self) -> HashSet<String> {
        downward_closure(&self.counted_roles, &self.role_edges)
    }

    fn closed_guarded_roles(&self) -> HashSet<(String, bool)> {
        let mut subs: HashMap<(&str, bool), Vec<(&str, bool)>> = HashMap::new();
        for ((sub_r, sub_i), (sup_r, sup_i)) in &self.oriented_role_edges {
            subs.entry((sup_r.as_str(), *sup_i))
                .or_default()
                .push((sub_r.as_str(), *sub_i));
        }
        let mut closed: HashSet<(String, bool)> = self.guarded_roles.iter().cloned().collect();
        let mut stack: Vec<(String, bool)> = self.guarded_roles.iter().cloned().collect();
        while let Some((r, inv)) = stack.pop() {
            if let Some(children) = subs.get(&(r.as_str(), inv)) {
                for &(cr, cinv) in children {
                    let key = (cr.to_string(), cinv);
                    if closed.insert(key.clone()) {
                        stack.push(key);
                    }
                }
            }
        }
        closed
    }
}

fn downward_closure(seeds: &HashSet<String>, edges: &[(String, String)]) -> HashSet<String> {
    let mut subs: HashMap<&str, Vec<&str>> = HashMap::new();
    for (sub, sup) in edges {
        subs.entry(sup.as_str()).or_default().push(sub.as_str());
    }
    let mut closed: HashSet<String> = seeds.clone();
    let mut stack: Vec<&str> = seeds.iter().map(String::as_str).collect();
    while let Some(name) = stack.pop() {
        if let Some(children) = subs.get(name) {
            for child in children {
                if closed.insert((*child).to_string()) {
                    stack.push(child);
                }
            }
        }
    }
    closed
}

// ---------------------------------------------------------------------------
// ABox model.
// ---------------------------------------------------------------------------

#[derive(Default)]
struct Interner {
    ids: HashMap<String, u32>,
    names: Vec<String>,
}

impl Interner {
    fn id(&mut self, name: String) -> u32 {
        if let Some(&id) = self.ids.get(&name) {
            return id;
        }
        let id = self.names.len() as u32;
        self.ids.insert(name.clone(), id);
        self.names.push(name);
        id
    }

    fn id_ref(&mut self, name: &str) -> u32 {
        if let Some(&id) = self.ids.get(name) {
            return id;
        }
        let owned = name.to_string();
        let id = self.names.len() as u32;
        self.ids.insert(owned.clone(), id);
        self.names.push(owned);
        id
    }
}

/// A data value in the (possibly renamed) ABox.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum Value {
    /// Literal text, interned canonical form.
    Exact(u32),
    /// Canonical fresh `xsd:string` value number `n` (S2 renaming).
    Canon(u32),
}

#[derive(Default)]
struct Abox {
    individuals: Interner,
    classes: Interner,
    roles: Interner,
    properties: Interner,
    literals: Interner,
    /// Per interned literal: renamable `xsd:string` value.
    renamable: Vec<bool>,
    class_assertions: Vec<(u32, u32)>,
    role_assertions: Vec<(u32, u32, u32)>,
    data_assertions: Vec<(u32, u32, Value)>,
    /// (is SameIndividual, members).
    identities: Vec<(bool, Vec<u32>)>,
}

impl Abox {
    fn assertion_count(&self) -> usize {
        self.class_assertions.len()
            + self.role_assertions.len()
            + self.data_assertions.len()
            + self.identities.len()
    }

    fn is_renamable(&self, value: Value) -> bool {
        match value {
            Value::Exact(id) => self.renamable[id as usize],
            Value::Canon(_) => true,
        }
    }
}

fn individual(expander: &Expander<'_>, arg: &[Tok<'_>]) -> Result<String, ()> {
    match arg {
        [tok @ (Tok::Iri(_) | Tok::Word(_))] => expander.entity(tok),
        _ => Err(()),
    }
}

fn read_abox_item(
    abox: &mut Abox,
    screen: &mut Screen,
    expander: &Expander<'_>,
    item: &Item<'_>,
    pending_literals: &mut Vec<(String, String)>,
) -> Result<(), ()> {
    // Zero-allocation fast paths for ordinary unannotated ABox items.
    match (item.keyword, item.tokens.as_slice()) {
        (
            "ClassAssertion",
            [c_tok @ (Tok::Iri(_) | Tok::Word(_)), i_tok @ (Tok::Iri(_) | Tok::Word(_))],
        ) => {
            if !matches!(c_tok, Tok::Word(w) if w.bytes().all(|b| b.is_ascii_digit())) {
                let class_name = expander.entity_cow(c_tok)?;
                if UNIVERSAL_ROLES.contains(&class_name.as_ref()) {
                    return Err(());
                }
                if is_owl2_datatype_angle(&class_name) {
                    screen.datatypes.insert(class_name.to_string());
                }
                if let Some(local) = class_name
                    .strip_prefix('<')
                    .and_then(|n| n.strip_prefix(XSD))
                    .and_then(|n| n.strip_suffix('>'))
                {
                    if STRING_DERIVED.contains(&local) {
                        screen.string_sensitive = true;
                    }
                }
                let ind_name = expander.entity_cow(i_tok)?;
                let class = abox.classes.id_ref(&class_name);
                let ind = abox.individuals.id_ref(&ind_name);
                abox.class_assertions.push((ind, class));
                return Ok(());
            }
        }
        (
            "ObjectPropertyAssertion",
            [
                r_tok @ (Tok::Iri(_) | Tok::Word(_)),
                a_tok @ (Tok::Iri(_) | Tok::Word(_)),
                b_tok @ (Tok::Iri(_) | Tok::Word(_)),
            ],
        ) => {
            let a_name = expander.entity_cow(a_tok)?;
            let b_name = expander.entity_cow(b_tok)?;
            let subject = abox.individuals.id_ref(&a_name);
            let object = abox.individuals.id_ref(&b_name);
            let role_name = expander.entity_cow(r_tok)?;
            if UNIVERSAL_ROLES.contains(&role_name.as_ref()) {
                return Err(());
            }
            let role = abox.roles.id_ref(&role_name);
            abox.role_assertions.push((role, subject, object));
            return Ok(());
        }
        (
            "DataPropertyAssertion",
            [
                p_tok @ (Tok::Iri(_) | Tok::Word(_)),
                a_tok @ (Tok::Iri(_) | Tok::Word(_)),
                Tok::Lit(literal),
            ],
        ) => {
            let prop_name = expander.entity_cow(p_tok)?;
            if UNIVERSAL_ROLES.contains(&prop_name.as_ref()) {
                return Err(());
            }
            let canonical = expander.literal(literal)?;
            let (lexical, _) = split_literal(&canonical).ok_or(())?;
            let lexical = lexical.to_string();
            let ind_name = expander.entity_cow(a_tok)?;
            let property = abox.properties.id_ref(&prop_name);
            let ind = abox.individuals.id_ref(&ind_name);
            let literal_id = abox.literals.id(canonical.clone());
            if literal_id as usize == abox.renamable.len() {
                abox.renamable.push(false);
                pending_literals.push((canonical, lexical));
            }
            abox.data_assertions.push((property, ind, Value::Exact(literal_id)));
            return Ok(());
        }
        ("SameIndividual" | "DifferentIndividuals", toks)
            if toks.len() >= 2 && !toks.contains(&Tok::Open) =>
        {
            let mut members = Vec::with_capacity(toks.len());
            for tok in toks {
                let name = match tok {
                    Tok::Iri(_) | Tok::Word(_) => expander.entity_cow(tok)?,
                    _ => return Err(()),
                };
                members.push(abox.individuals.id_ref(&name));
            }
            abox.identities.push((item.keyword == "SameIndividual", members));
            return Ok(());
        }
        _ => {}
    }
    let args: Vec<_> = split_args(&item.tokens)?
        .into_iter()
        .filter(|arg| !is_annotation(arg))
        .collect();
    match item.keyword {
        "ClassAssertion" => {
            let [class, ind] = args.as_slice() else { return Err(()) };
            // A class expression is part of the semantic screen: nominals
            // decline, literals fix the string renaming, counts restrict.
            screen.observe(expander, "", class, false)?;
            let class = abox.classes.id(expander.expression(class)?);
            let ind = abox.individuals.id(individual(expander, ind)?);
            abox.class_assertions.push((ind, class));
        }
        "ObjectPropertyAssertion" => {
            let [role, subject, object] = args.as_slice() else { return Err(()) };
            let subject = abox.individuals.id(individual(expander, subject)?);
            let object = abox.individuals.id(individual(expander, object)?);
            let (role, subject, object) = match role {
                [tok] => (expander.entity(tok)?, subject, object),
                [Tok::Word("ObjectInverseOf"), Tok::Open, tok, Tok::Close] => {
                    (expander.entity(tok)?, object, subject)
                }
                _ => return Err(()),
            };
            if UNIVERSAL_ROLES.contains(&role.as_str()) {
                return Err(());
            }
            let role = abox.roles.id(role);
            abox.role_assertions.push((role, subject, object));
        }
        "DataPropertyAssertion" => {
            let [property, ind, literal] = args.as_slice() else { return Err(()) };
            let property = match property {
                [tok] => expander.entity(tok)?,
                _ => return Err(()),
            };
            if UNIVERSAL_ROLES.contains(&property.as_str()) {
                return Err(());
            }
            let [Tok::Lit(literal)] = literal else { return Err(()) };
            let canonical = expander.literal(literal)?;
            let (lexical, _) = split_literal(&canonical).ok_or(())?;
            let lexical = lexical.to_string();
            let property = abox.properties.id(property);
            let ind = abox.individuals.id(individual(expander, ind)?);
            let literal_id = abox.literals.id(canonical.clone());
            if literal_id as usize == abox.renamable.len() {
                abox.renamable.push(false);
                pending_literals.push((canonical, lexical));
            }
            abox.data_assertions.push((property, ind, Value::Exact(literal_id)));
        }
        "SameIndividual" | "DifferentIndividuals" => {
            if args.len() < 2 {
                return Err(());
            }
            let members = args
                .iter()
                .map(|arg| individual(expander, arg).map(|name| abox.individuals.id(name)))
                .collect::<Result<Vec<_>, _>>()?;
            abox.identities.push((item.keyword == "SameIndividual", members));
        }
        _ => return Err(()),
    }
    Ok(())
}

fn is_abox_keyword(keyword: &str) -> bool {
    matches!(
        keyword,
        "ClassAssertion"
            | "ObjectPropertyAssertion"
            | "DataPropertyAssertion"
            | "SameIndividual"
            | "DifferentIndividuals"
    )
}

// ---------------------------------------------------------------------------
// S2: component canonicalisation.
// ---------------------------------------------------------------------------

struct UnionFind(Vec<u32>);

impl UnionFind {
    fn new(n: usize) -> Self {
        UnionFind((0..n as u32).collect())
    }
    fn find(&mut self, mut x: u32) -> u32 {
        while self.0[x as usize] != x {
            let parent = self.0[self.0[x as usize] as usize];
            self.0[x as usize] = parent;
            x = parent;
        }
        x
    }
    fn union(&mut self, a: u32, b: u32) {
        let (a, b) = (self.find(a), self.find(b));
        if a != b {
            self.0[a.max(b) as usize] = a.min(b);
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum FormItem {
    Class(u32, u32),
    Role(u32, u32, u32),
    Data(u32, u32, Value),
    Identity(bool, Vec<u32>),
}

fn hash64<T: Hash>(value: &T) -> u64 {
    let mut hasher = DefaultHasher::new();
    value.hash(&mut hasher);
    hasher.finish()
}

/// Replace every small component by the representative of its canonical
/// form. Returns the reduced ABox (same interners, new assertion lists) and
/// the isomorphism target `iso_target[x]` of each individual `x`.
fn canonicalize_components(abox: &mut Abox) -> Vec<u32> {
    let n = abox.individuals.names.len();
    let mut iso_target: Vec<u32> = (0..n as u32).collect();
    let mut uf = UnionFind::new(n);
    for &(_, a, b) in &abox.role_assertions {
        uf.union(a, b);
    }
    for (_, members) in &abox.identities {
        for &m in &members[1..] {
            uf.union(members[0], m);
        }
    }
    let mut component: Vec<u32> = (0..n as u32).map(|x| uf.find(x)).collect();
    let mut members: HashMap<u32, Vec<u32>> = HashMap::new();
    for x in 0..n as u32 {
        members.entry(component[x as usize]).or_default().push(x);
    }
    let mut in_small = vec![false; n];
    let mut any_small = false;
    for comp in members.values() {
        if comp.len() <= MAX_CANONICAL_COMPONENT {
            any_small = true;
            for &x in comp {
                in_small[x as usize] = true;
            }
        }
    }
    if !any_small {
        return iso_target;
    }
    // Per-individual adjacency (populated only for small canonicalisable components).
    let mut classes: Vec<Vec<u32>> = vec![Vec::new(); n];
    for &(ind, class) in &abox.class_assertions {
        if in_small[ind as usize] {
            classes[ind as usize].push(class);
        }
    }
    let mut data: Vec<Vec<(u32, Value)>> = vec![Vec::new(); n];
    for &(p, ind, v) in &abox.data_assertions {
        if in_small[ind as usize] {
            data[ind as usize].push((p, v));
        }
    }
    let mut edges: Vec<Vec<(u32, bool, u32)>> = vec![Vec::new(); n];
    for &(r, a, b) in &abox.role_assertions {
        if in_small[a as usize] {
            edges[a as usize].push((r, true, b));
            edges[b as usize].push((r, false, a));
        }
    }
    let mut identities: HashMap<u32, Vec<usize>> = HashMap::new();
    for (index, (_, m)) in abox.identities.iter().enumerate() {
        if in_small[m[0] as usize] {
            identities.entry(component[m[0] as usize]).or_default().push(index);
        }
    }
    let renamable = abox.renamable.clone();
    let value_shape = |v: Value| -> Option<Value> {
        match v {
            Value::Exact(id) if renamable[id as usize] => None,
            other => Some(other),
        }
    };

    let mut seen_forms: HashMap<Vec<FormItem>, Vec<u32>> = HashMap::new();
    let mut keep = vec![true; n];
    let mut renamed: HashMap<(u32, u32, Value), Value> = HashMap::new();
    let mut roots: Vec<u32> = members
        .iter()
        .filter(|(_, comp)| comp.len() <= MAX_CANONICAL_COMPONENT)
        .map(|(&root, _)| root)
        .collect();
    roots.sort_unstable();
    let mut colour: HashMap<u32, u64> = HashMap::new();
    let mut next_colour: HashMap<u32, u64> = HashMap::new();
    let mut index_map: HashMap<u32, u32> = HashMap::new();
    let mut value_numbers: HashMap<u32, u32> = HashMap::new();
    let mut cls_buf: Vec<u32> = Vec::new();
    let mut dat_shape_buf: Vec<(u32, Option<Value>)> = Vec::new();
    let mut dat_buf: Vec<(u32, Value)> = Vec::new();
    let mut adj_buf: Vec<(u32, bool, u64)> = Vec::new();
    let mut renames: Vec<((u32, u32, Value), Value)> = Vec::new();
    for root in roots {
        let comp = &members[&root];
        let mut order: Vec<u32>;
        if comp.len() == 1 {
            order = comp.clone();
            index_map.clear();
            index_map.insert(comp[0], 0);
        } else {
            // Weisfeiler-Leman colours give an isomorphism-invariant order up to
            // ties; ties only reduce sharing, never soundness.
            colour.clear();
            for &x in comp {
                cls_buf.clear();
                cls_buf.extend_from_slice(&classes[x as usize]);
                cls_buf.sort_unstable();
                dat_shape_buf.clear();
                dat_shape_buf.extend(data[x as usize].iter().map(|&(p, v)| (p, value_shape(v))));
                dat_shape_buf.sort_unstable();
                colour.insert(x, hash64(&(&cls_buf, &dat_shape_buf)));
            }
            for _ in 0..3 {
                next_colour.clear();
                for &x in comp {
                    adj_buf.clear();
                    adj_buf.extend(edges[x as usize].iter().map(|&(r, d, y)| (r, d, colour[&y])));
                    adj_buf.sort_unstable();
                    next_colour.insert(x, hash64(&(colour[&x], &adj_buf)));
                }
                std::mem::swap(&mut colour, &mut next_colour);
            }
            order = comp.clone();
            order.sort_by_key(|&x| (colour[&x], x));
            index_map.clear();
            for (i, &x) in order.iter().enumerate() {
                index_map.insert(x, i as u32);
            }
        }
        value_numbers.clear();
        let mut form = Vec::new();
        renames.clear();
        for &x in &order {
            let i = index_map[&x];
            cls_buf.clear();
            cls_buf.extend_from_slice(&classes[x as usize]);
            cls_buf.sort_unstable();
            cls_buf.dedup();
            form.extend(cls_buf.iter().map(|&c| FormItem::Class(i, c)));
            dat_buf.clear();
            dat_buf.extend_from_slice(&data[x as usize]);
            dat_buf.sort_by_key(|&(p, v)| (p, value_shape(v), v));
            dat_buf.dedup();
            for &(p, v) in &dat_buf {
                let canonical = match v {
                    Value::Exact(id) if renamable[id as usize] => {
                        let next = value_numbers.len() as u32;
                        let number = *value_numbers.entry(id).or_insert(next);
                        let canon = Value::Canon(number);
                        renames.push(((p, x, v), canon));
                        canon
                    }
                    other => other,
                };
                form.push(FormItem::Data(i, p, canonical));
            }
            for &(r, out, y) in &edges[x as usize] {
                if out {
                    form.push(FormItem::Role(r, i, index_map[&y]));
                }
            }
        }
        if let Some(list) = identities.get(&root) {
            for &k in list {
                let (same, m) = &abox.identities[k];
                let mut idx: Vec<u32> = m.iter().map(|x| index_map[x]).collect();
                idx.sort_unstable();
                idx.dedup();
                form.push(FormItem::Identity(*same, idx));
            }
        }
        form.sort_unstable();
        form.dedup();
        if let Some(first_order) = seen_forms.get(&form) {
            for (idx, &x) in order.iter().enumerate() {
                keep[x as usize] = false;
                if let Some(&target) = first_order.get(idx) {
                    iso_target[x as usize] = target;
                }
            }
        } else {
            seen_forms.insert(form, order);
            renamed.extend(renames.iter().copied());
        }
    }
    component.clear();
    abox.class_assertions.retain(|&(x, _)| keep[x as usize]);
    abox.role_assertions.retain(|&(_, a, _)| keep[a as usize]);
    abox.identities.retain(|(_, m)| keep[m[0] as usize]);
    abox.data_assertions.retain(|&(_, x, _)| keep[x as usize]);
    for assertion in &mut abox.data_assertions {
        if let Some(&canon) = renamed.get(assertion) {
            assertion.2 = canon;
        }
    }
    iso_target
}

/// Whether a classification marks the full-IRI `class` unsatisfiable, in any
/// of the published representations (unsatisfiable list, a flat or grouped
/// subsumption by `owl:Nothing`).
pub(super) fn marks_unsatisfiable(evidence: &super::ClassificationEvidence, class: &str) -> bool {
    let bottom = |name: &str| name == OWL_NOTHING;
    if evidence.classification.unsatisfiable.iter().any(|name| name == class) {
        return true;
    }
    if evidence
        .classification
        .subsumptions
        .iter()
        .any(|[sub, sup]| sub == class && bottom(sup))
    {
        return true;
    }
    if let Some(grouped) = &evidence.grouped_subsumptions {
        let Some(index) = grouped.iris.iter().position(|iri| iri.as_ref() == class) else {
            return false;
        };
        if let Some(graph) = &grouped.reachability_graph {
            let mut seen = HashSet::new();
            let mut stack = vec![index as u32];
            while let Some(node) = stack.pop() {
                for &next in &graph[node as usize] {
                    if bottom(&grouped.iris[next as usize]) {
                        return true;
                    }
                    if seen.insert(next) {
                        stack.push(next);
                    }
                }
            }
            return false;
        }
        if let Some(row) = grouped.rows.get(&(index as u32)) {
            return row.iter().any(|&sup| bottom(&grouped.iris[sup as usize]));
        }
    }
    false
}

/// Exact comparison of two flat taxonomies modulo representation: reflexive
/// rows, `owl:Thing` superclasses, `owl:Nothing` subclasses, and rows implied
/// by unsatisfiability are ignored; the remaining rows are compared under
/// transitive closure. Returns `false` (decline) on any doubt.
pub(super) fn same_taxonomy(left: &super::Classification, right: &super::Classification) -> bool {
    fn normal(c: &super::Classification) -> Option<(Vec<String>, Vec<(String, String)>)> {
        const THING: &str = "http://www.w3.org/2002/07/owl#Thing";
        const NOTHING: &str = "http://www.w3.org/2002/07/owl#Nothing";
        if !c.consistent || c.dropped != 0 {
            return None;
        }
        let mut unsat: Vec<String> = c
            .unsatisfiable
            .iter()
            .filter(|name| name.as_str() != NOTHING)
            .cloned()
            .collect();
        unsat.sort_unstable();
        unsat.dedup();
        let unsat_set: HashSet<&str> = unsat.iter().map(String::as_str).collect();
        let mut successors: HashMap<&str, Vec<&str>> = HashMap::new();
        for [sub, sup] in &c.subsumptions {
            if sub == sup
                || sup.as_str() == THING
                || sub.as_str() == NOTHING
                || unsat_set.contains(sub.as_str())
            {
                continue;
            }
            successors.entry(sub.as_str()).or_default().push(sup.as_str());
        }
        let mut pairs = Vec::new();
        for (&start, _) in &successors {
            let mut seen: HashSet<&str> = HashSet::new();
            let mut stack = vec![start];
            while let Some(node) = stack.pop() {
                for &next in successors.get(node).map(Vec::as_slice).unwrap_or(&[]) {
                    if next != start && seen.insert(next) {
                        stack.push(next);
                    }
                }
            }
            for sup in seen {
                pairs.push((start.to_string(), sup.to_string()));
            }
            if pairs.len() > 20_000_000 {
                return None;
            }
        }
        pairs.sort_unstable();
        Some((unsat, pairs))
    }
    match (normal(left), normal(right)) {
        (Some(left), Some(right)) => left == right,
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// S1: homomorphic merging; thinning; output.
// ---------------------------------------------------------------------------

/// Value abstraction of count-restricted data properties (S3) via guarded
/// `π`-pullback.
///
/// Given a model `I` of `T ∪ Q_guarded`, define a model `J` of `T ∪ A` with
/// surjective projection `π : Δ^J → Δ^I` that keeps `(e, 0)` for every
/// element `e ∈ Δ^I` and introduces one fresh copy `(q^I, id_x)` (`id_x >= 1`)
/// for each individual `x` belonging to a *duplicated block* `q` (a block
/// merging two or more distinct original values of some abstracted functional
/// data property `p`). Classes and object properties pull back along `π`:
/// `u ∈ A^J ⟺ π(u) ∈ A^I` and `(u, v) ∈ r^J ⟺ (π(u), π(v)) ∈ r^I`. Each
/// copy `(q^I, id_x)` replaces its `p^I(q^I) = {rep^I}` with `{v_x^I}` for
/// its abstracted property `p` (leaving all other data properties unchanged).
///
/// For every duplicated block `q`, `Q_guarded` emits:
/// * `ClassAssertion(ObjectComplementOf(ObjectOneOf(o1 ... ok)) q)` for the
///   TBox nominals (so `q^I != o_j^I` and `|π^{-1}(o_j^I)| = 1`), and
/// * `ClassAssertion(ObjectAllValuesFrom(ObjectInverseOf(r) owl:Nothing) q)`
///   for each forward-counted `(r, false) ∈ screen.guarded_roles`, and
///   `ClassAssertion(ObjectAllValuesFrom(r owl:Nothing) q)` for each
///   inverse-counted `(r, true) ∈ screen.guarded_roles` (so no counted role
///   enters `q^I` in `I`, making `π` a bijection on every counted role's
///   successor set).
///
/// By structural induction, `u ∈ C^J ⟺ π(u) ∈ C^I` for every SROIQ(D) class
/// expression `C` in `T`, every RBox axiom (including inverses, symmetric,
/// reflexive, irreflexive, asymmetric, transitive, chains, disjointness,
/// `ObjectHasSelf`, functionality, and inverse-functionality) holds in `J`,
/// and every ABox assertion in `A` holds in `J`.
///
/// Returns the representative of every `(property, value)` of an abstracted
/// functional data property, or `None` when a condition fails:
///
/// * no `SameIndividual` in the ABox, no anonymous TBox nominals, no literal
///   outside data-property assertions, no facet/derived/unknown datatype or
///   n-ary data restriction (`string_sensitive`), and no TBox datatype splits
///   two values of one class;
/// * every value of an abstracted property is a well-formed `xsd:string`,
///   language-tagged, `xsd:integer` subtype, `xsd:decimal`, `xsd:float`,
///   `xsd:double`, or `xsd:boolean` literal;
/// * the abstracted properties are functional, not in `DisjointDataProperties`,
///   have no sub-/super-property and no non-trivial data cardinality
///   restriction (unqualified `DataMinCardinality(0|1 p)` / `rdfs:Literal`
///   is equivalent to `owl:Thing` / `DataSomeValuesFrom(p rdfs:Literal)`), and
///   no individual has two distinct asserted values of one of them.
struct ValueAbstraction {
    map: HashMap<(u32, Value), Value>,
    /// True when the unguarded copy construction (`docs/DATATYPES.md`,
    /// "Functional data values in the ABox quotient") applies: no TBox
    /// nominals, `!screen.copy_unsafe`, and at most one asserted successor per
    /// individual under every counted / min-card object role family. When
    /// `false`, the quotient uses guarded `π`-pullback (`guard_blocked` +
    /// nominal / guarded-role `ClassAssertion` guards on duplicated blocks).
    copy_safe: bool,
}

fn abstract_counted_values(
    abox: &Abox,
    screen: &Screen,
    restricted_data: &HashSet<u32>,
) -> Option<ValueAbstraction> {
    let trace = std::env::var_os("KM_QUOTIENT_TRACE").is_some();
    if std::env::var_os("KM_QUOTIENT_NO_VALUE_ABSTRACTION").is_some()
        || restricted_data.is_empty()
        || !screen.literals.is_empty()
        || screen.string_sensitive
        || screen.nominal_individuals.iter().any(|n| n.starts_with("_:"))
        || abox.identities.iter().any(|(same, _)| *same)
    {
        if trace {
            eprintln!(
                "KM_QUOTIENT_TRACE abstraction off: nominals={} literals={:?} string_sensitive={}",
                screen.nominal_individuals.len(),
                screen.literals.iter().take(5).collect::<Vec<_>>(),
                screen.string_sensitive,
            );
        }
        return None;
    }
    let local = |name: &str| -> Option<String> {
        name.strip_prefix('<')?.strip_prefix(XSD)?.strip_suffix('>').map(str::to_string)
    };
    let tbox_xsd: HashSet<String> = screen.datatypes.iter().filter_map(|name| local(name)).collect();
    // Integer datatypes as value intervals. A TBox datatype `E` separates two
    // values of a literal datatype `D` exactly when `E` meets `D` without
    // containing it; the decimal tower (`decimal`, `owl:real`,
    // `owl:rational`) contains every integer type.
    let bounds = |name: &str| -> Option<(i128, i128)> {
        let (lo, hi) = match name {
            "integer" => (i128::MIN, i128::MAX),
            "nonNegativeInteger" => (0, i128::MAX),
            "positiveInteger" => (1, i128::MAX),
            "nonPositiveInteger" => (i128::MIN, 0),
            "negativeInteger" => (i128::MIN, -1),
            "long" => (i64::MIN as i128, i64::MAX as i128),
            "int" => (i32::MIN as i128, i32::MAX as i128),
            "short" => (i16::MIN as i128, i16::MAX as i128),
            "byte" => (i8::MIN as i128, i8::MAX as i128),
            "unsignedLong" => (0, u64::MAX as i128),
            "unsignedInt" => (0, u32::MAX as i128),
            "unsignedShort" => (0, u16::MAX as i128),
            "unsignedByte" => (0, u8::MAX as i128),
            _ => return None,
        };
        Some((lo, hi))
    };
    let integer_split = |datatype: &str| -> bool {
        let Some((lo, hi)) = bounds(datatype) else { return true };
        tbox_xsd.iter().filter_map(|e| bounds(e)).any(|(elo, ehi)| {
            let meets = elo <= hi && lo <= ehi;
            let contains = elo <= lo && hi <= ehi;
            meets && !contains
        })
    };
    let decimal_split = tbox_xsd.iter().any(|e| bounds(e).is_some());
    let integer_lexical = |lex: &str| {
        let digits = lex.strip_prefix(['+', '-']).unwrap_or(lex);
        !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit())
    };
    let decimal_lexical = |lex: &str| {
        let body = lex.strip_prefix(['+', '-']).unwrap_or(lex);
        let (whole, fraction) = body.split_once('.').unwrap_or((body, ""));
        !(whole.is_empty() && fraction.is_empty())
            && whole.bytes().all(|b| b.is_ascii_digit())
            && fraction.bytes().all(|b| b.is_ascii_digit())
    };
    let class = |value: Value| -> Option<&'static str> {
        let Value::Exact(id) = value else { return Some("string") };
        let text = &abox.literals.names[id as usize];
        let (lexical, suffix) = split_literal(text)?;
        if suffix.starts_with('@') {
            return Some("lang");
        }
        let datatype = local(suffix.strip_prefix("^^")?)?;
        match datatype.as_str() {
            "string" => Some("string"),
            other if bounds(other).is_some() => {
                let text = lexical.trim();
                if !integer_lexical(text) {
                    return None;
                }
                let value: i128 = text.parse().ok()?;
                let (lo, hi) = bounds(other)?;
                // One class per datatype: all its values lie in the same
                // TBox datatypes when none splits it.
                (lo <= value && value <= hi && !integer_split(other)).then(|| {
                    INTEGER_CLASSES.iter().find(|name| **name == other).copied()
                }).flatten()
            }
            "decimal" if !decimal_split && decimal_lexical(lexical.trim()) => Some("decimal"),
            "float" if crate::frontend::conformance::lexical::ieee_float(lexical) => Some("float"),
            "double" if crate::frontend::conformance::lexical::ieee_float(lexical) => Some("double"),
            "boolean" if matches!(lexical, "true" | "false" | "1" | "0") => Some("boolean"),
            _ => None,
        }
    };
    // Abstracted: functional data properties without disjointness, without a
    // sub- or super-property, and without a non-trivial data cardinality
    // restriction.
    let abstracted: HashSet<u32> = abox.properties.names.iter().enumerate()
        .filter(|(_, name)| screen.functional_data.contains(*name)
            && !screen.cardinality_data.contains(*name)
            && !screen.disjoint_data.contains(*name)
            && !screen.data_edges.iter().any(|(sub, sup)| sub == *name || sup == *name))
        .map(|(i, _)| i as u32)
        .filter(|p| restricted_data.contains(p))
        .collect();
    if abstracted.is_empty() {
        return None;
    }
    let mut seen_value: HashMap<(u32, u32), Value> = HashMap::new();
    for &(p, x, v) in &abox.data_assertions {
        if !abstracted.contains(&p) {
            continue;
        }
        match seen_value.get(&(p, x)) {
            Some(previous) if *previous != v => {
                if trace { eprintln!("KM_QUOTIENT_TRACE abstraction off: two values of one functional property"); }
                return None;
            }
            Some(_) => {}
            None => { seen_value.insert((p, x), v); }
        }
    }
    let mut representative: HashMap<(u32, &'static str), Value> = HashMap::new();
    let mut map: HashMap<(u32, Value), Value> = HashMap::new();
    for &(p, _, v) in &abox.data_assertions {
        if !abstracted.contains(&p) {
            continue;
        }
        let Some(class) = class(v) else {
            if trace { eprintln!("KM_QUOTIENT_TRACE abstraction off: a value without a class: {v:?}"); }
            return None;
        };
        let rep = *representative.entry((p, class)).or_insert(v);
        map.insert((p, v), rep);
    }
    let mut copy_safe = !screen.copy_unsafe && screen.nominal_individuals.is_empty();
    if copy_safe {
        let closure = |edges: &[(String, String)], root: &str| -> HashSet<String> {
            let mut one = HashSet::new();
            one.insert(root.to_string());
            downward_closure(&one, edges)
        };
        let mut seen_object: HashMap<(u32, u32), u32> = HashMap::new();
        'check_copy: for (root_index, root) in screen
            .counted_roles
            .iter()
            .chain(&screen.min_card_roles)
            .enumerate()
        {
            let family = closure(&screen.role_edges, root);
            for &(r, a, b) in &abox.role_assertions {
                if !family.contains(&abox.roles.names[r as usize]) {
                    continue;
                }
                match seen_object.get(&(root_index as u32, a)) {
                    Some(previous) if *previous != b => {
                        copy_safe = false;
                        break 'check_copy;
                    }
                    Some(_) => {}
                    None => {
                        seen_object.insert((root_index as u32, a), b);
                    }
                }
            }
        }
    }
    Some(ValueAbstraction { map, copy_safe })
}

fn merge_blocks(
    abox: &Abox,
    restricted_data: &HashSet<u32>,
    restricted_roles: &HashSet<u32>,
    mut pinned: Vec<bool>,
    guard_blocked: &[bool],
    split_guarded: bool,
    abstraction: Option<&HashMap<(u32, Value), Value>>,
) -> Vec<u32> {
    let n = abox.individuals.names.len();
    for (_, members) in &abox.identities {
        for &m in members {
            pinned[m as usize] = true;
        }
    }
    let mut present = vec![false; n];
    let mut classes: Vec<Vec<u32>> = vec![Vec::new(); n];
    for &(x, c) in &abox.class_assertions {
        classes[x as usize].push(c);
        present[x as usize] = true;
    }
    let mut counted: Vec<Vec<(u32, Value)>> = vec![Vec::new(); n];
    for &(p, x, v) in &abox.data_assertions {
        present[x as usize] = true;
        if restricted_data.contains(&p) {
            let v = if !split_guarded || (!pinned[x as usize] && !guard_blocked[x as usize]) {
                abstraction.and_then(|map| map.get(&(p, v)).copied()).unwrap_or(v)
            } else {
                v
            };
            counted[x as usize].push((p, v));
        }
    }
    let mut edges: Vec<Vec<(u32, bool, u32)>> = vec![Vec::new(); n];
    for &(r, a, b) in &abox.role_assertions {
        present[a as usize] = true;
        present[b as usize] = true;
        if restricted_roles.contains(&r) {
            edges[a as usize].push((r, true, b));
            edges[b as usize].push((r, false, a));
        }
    }
    for (_, members) in &abox.identities {
        for &m in members {
            present[m as usize] = true;
        }
    }
    let mut keys: HashMap<(Vec<u32>, Vec<(u32, Value)>, Option<u32>, bool), u32> = HashMap::new();
    let mut block = vec![u32::MAX; n];
    for x in 0..n {
        if !present[x] {
            continue;
        }
        let mut cls = classes[x].clone();
        cls.sort_unstable();
        cls.dedup();
        let mut dat = counted[x].clone();
        dat.sort_unstable();
        dat.dedup();
        let pin = pinned[x].then_some(x as u32);
        let gb = split_guarded && guard_blocked[x];
        let next = keys.len() as u32;
        block[x] = *keys.entry((cls, dat, pin, gb)).or_insert(next);
    }
    let mut blocks = keys.len();
    for _ in 0..64 {
        let mut refined: HashMap<(u32, Vec<(u32, bool, u32)>), u32> = HashMap::new();
        let mut next_block = vec![u32::MAX; n];
        for x in 0..n {
            if !present[x] {
                continue;
            }
            let mut adj: Vec<(u32, bool, u32)> = edges[x]
                .iter()
                .map(|&(r, d, y)| (r, d, block[y as usize]))
                .collect();
            adj.sort_unstable();
            adj.dedup();
            let next = refined.len() as u32;
            next_block[x] = *refined.entry((block[x], adj)).or_insert(next);
        }
        block = next_block;
        if refined.len() == blocks {
            break;
        }
        blocks = refined.len();
    }
    block
}

fn render_value(abox: &Abox, value: Value) -> String {
    match value {
        Value::Exact(id) => abox.literals.names[id as usize].clone(),
        Value::Canon(n) => format!("\"{CANON_PREFIX}{n}\"^^{XSD_STRING}"),
    }
}

/// Occurrences of each of `tokens` in the whole file. The file is read once
/// in fixed chunks; an occurrence that straddles two chunks is counted once.
/// Reading stops as soon as `enough` holds for the counts so far.
///
/// The counts are a property of the text as a multiset of axioms: they do not
/// change when top-level axioms are reordered. The gates of both ABox
/// quotients use them for that reason (issue #16: they used to look at fixed
/// windows of the file, so the position of the assertions decided the route).
pub(super) fn count_tokens(
    path: &Path,
    tokens: &[&[u8]],
    enough: &dyn Fn(&[usize]) -> bool,
) -> std::io::Result<Vec<usize>> {
    count_tokens_chunked(path, tokens, enough, 1 << 20)
}

fn count_tokens_chunked(
    path: &Path,
    tokens: &[&[u8]],
    enough: &dyn Fn(&[usize]) -> bool,
    chunk: usize,
) -> std::io::Result<Vec<usize>> {
    let longest = tokens.iter().map(|token| token.len()).max().unwrap_or(1).max(1);
    let overlap = longest - 1;
    let mut file = std::fs::File::open(path)?;
    let mut buffer = vec![0u8; chunk.max(1) + overlap];
    let mut carried = 0usize;
    let mut hits = vec![0usize; tokens.len()];
    loop {
        let read = file.read(&mut buffer[carried..])?;
        if read == 0 {
            return Ok(hits);
        }
        let available = carried + read;
        let window = &buffer[..available];
        for (start, &byte) in window.iter().enumerate() {
            for (index, token) in tokens.iter().enumerate() {
                // Only occurrences that end in the bytes read this round:
                // one that lies inside the carried bytes was counted before.
                if byte == token[0]
                    && start + token.len() > carried
                    && window[start..].starts_with(token)
                {
                    hits[index] += 1;
                }
            }
        }
        if enough(&hits) {
            return Ok(hits);
        }
        carried = overlap.min(available);
        buffer.copy_within(available - carried..available, 0);
    }
}

/// `Assertion` and `Individual`, and the two keywords that end in them
/// without being ABox axioms. Every ABox axiom the builder reads
/// (`ClassAssertion`, `ObjectPropertyAssertion`, `DataPropertyAssertion`,
/// `SameIndividual`, `DifferentIndividuals`) is one occurrence of the first
/// two that is not an occurrence of the last two.
const ABOX_GATE_TOKENS: &[&[u8]] =
    &[b"Assertion", b"Individual", b"AnnotationAssertion", b"NamedIndividual"];

/// Occurrences of `Assertion` or `Individual` that are not the end of
/// `AnnotationAssertion` or `NamedIndividual`. A longer keyword ends at the
/// same byte as the shorter one inside it, so both are counted in the same
/// round and the difference never decreases while reading.
fn abox_keywords(hits: &[usize]) -> usize {
    (hits[0] + hits[1]).saturating_sub(hits[2] + hits[3])
}

/// Cheap rejection of sources whose ABox is too small for the quotient: the
/// builder declines below `MIN_ABOX_ASSERTIONS` ABox axioms, and each of them
/// is counted by `abox_keywords`, so a source with a smaller count cannot be
/// built. The gate therefore never turns away a source the builder would
/// take, and it is a count over the text: the same for every order of the
/// axioms and for every spelling of the IRIs (see `count_tokens`).
///
/// Until 2.1.5 the gate was "4 MB of text and 1,000 occurrences in three
/// windows of it" (issue #16): the Intelligence Task Ontology was answered in
/// 5 s or not within the hour depending on where its 37,269 class assertions
/// stood in the file, and not at all when written with prefix names (3.6 MB).
fn looks_like_abox(path: &Path) -> std::io::Result<bool> {
    let enough = |hits: &[usize]| abox_keywords(hits) >= MIN_ABOX_ASSERTIONS;
    Ok(enough(&count_tokens(path, ABOX_GATE_TOKENS, &enough)?))
}

/// The gate of 2.1.5 and earlier, kept only to report under `KM_TIMING`
/// where the present gate decides differently.
fn gate_of_2_1_5(path: &Path, bytes: u64) -> std::io::Result<bool> {
    if bytes < 4_000_000 {
        return Ok(false);
    }
    let mut file = std::fs::File::open(path)?;
    let len = SAMPLE_BYTES.min(bytes as usize);
    let mut hits = 0usize;
    for start in [0, bytes.saturating_sub(len as u64) / 2, bytes.saturating_sub(len as u64)] {
        file.seek(SeekFrom::Start(start))?;
        let mut sample = vec![0; len];
        file.read_exact(&mut sample)?;
        for token in [&b"Assertion("[..], &b"Individual"[..]] {
            hits += sample.windows(token.len()).filter(|w| *w == token).count();
        }
    }
    Ok(hits >= 1000)
}

/// Build the quotient source or return `None` (unchanged semantics).
fn decline_trace(site: u32) {
    if std::env::var_os("KM_TIMING").is_some() {
        eprintln!("KM_TIMING ABox quotient not built: site {site}");
    }
}

pub(super) fn try_build(path: &Path) -> Result<Option<Quotient>, OrchestrateError> {
    let admitted = looks_like_abox(path)?;
    if std::env::var_os("KM_TIMING").is_some() {
        eprintln!(
            "KM_TIMING ABox quotient gate: admitted={admitted} gate-of-2.1.5={}",
            gate_of_2_1_5(path, path.metadata()?.len())?
        );
    }
    if !admitted {
        return { decline_trace(1); Ok(None) };
    }
    let text = match std::fs::read_to_string(path) {
        Ok(text) => text,
        Err(_) => return { decline_trace(2); Ok(None) },
    };
    let Some(built) = build_from_text(&text, MIN_ABOX_ASSERTIONS, MIN_REDUCTION)? else {
        return { decline_trace(3); Ok(None) };
    };
    drop(text);
    let output = TempPath::new(".abox-quotient.ofn");
    std::fs::write(output.path(), &built.source)?;
    let tbox = match &built.tbox {
        Some(tbox) => {
            let path = TempPath::new(".abox-quotient-tbox.ofn");
            std::fs::write(path.path(), tbox)?;
            Some(path)
        }
        None => None,
    };
    Ok(Some(Quotient {
        path: output,
        tbox,
        atomic_classes: built.atomic_classes,
        subset_of_source: built.subset_of_source,
        individuals: built.stats.0,
        blocks: built.stats.1,
        assertions: built.stats.2,
        quotient_assertions: built.stats.3,
    }))
}

type Stats = (usize, usize, usize, usize);

struct Built {
    source: String,
    /// The source without its ABox, present when the TBox has nominals.
    tbox: Option<String>,
    /// Atomic mode: `source` is the TBox alone; these classes must be
    /// satisfiable.
    atomic_classes: Option<Vec<String>>,
    subset_of_source: bool,
    stats: Stats,
}

fn build_from_text(
    text: &str,
    min_assertions: usize,
    min_reduction: usize,
) -> Result<Option<Built>, OrchestrateError> {
    let Ok(document) = parse_document(text) else { return { decline_trace(4); Ok(None) } };
    let expander = Expander { prefixes: document.prefixes.clone() };
    let mut screen = Screen::default();
    let mut abox = Abox::default();
    let mut pending = Vec::new();
    let mut abox_spans = Vec::new();
    for item in &document.items {
        if !IGNORED_ITEMS.contains(&item.keyword)
            && may_be_tautology_item(&expander, item)
            && is_tautology_item(&expander, item)
        {
            abox_spans.push((item.start, item.end));
            continue;
        }
        let result = if is_abox_keyword(item.keyword) {
            abox_spans.push((item.start, item.end));
            read_abox_item(&mut abox, &mut screen, &expander, item, &mut pending)
        } else if IGNORED_ITEMS.contains(&item.keyword) {
            Ok(())
        } else {
            screen.observe(&expander, item.keyword, &item.tokens, true)
        };
        if result.is_err() {
            if std::env::var_os("KM_TIMING").is_some() {
                let shown: Vec<String> = item.tokens.iter().take(12).map(|t| format!("{t:?}")).collect();
                eprintln!("KM_TIMING ABox quotient item declined: {} {}", item.keyword, shown.join(" "));
            }
            return { decline_trace(5); Ok(None) };
        }
    }
    let assertions = abox.assertion_count();
    if assertions < min_assertions {
        return { decline_trace(6); Ok(None) };
    }
    // Exact lower bound: every asserted class, role, and data property appears
    // at least once in the reduced quotient (S2 only drops components isomorphic
    // to a kept component, S1 is surjective on present individuals, and thinning
    // keeps at least one assertion per (node, p)). Decline early before running
    // canonicalisation or block merging when reduction cannot meet `min_reduction`.
    let min_distinct_lines = abox.classes.names.len()
        + abox.roles.names.len()
        + abox.properties.names.len();
    if min_distinct_lines.saturating_mul(min_reduction) > assertions {
        if std::env::var_os("KM_TIMING").is_some() {
            eprintln!(
                "KM_TIMING ABox quotient reduction too small (early): assertions={} min_distinct_lines={}",
                assertions, min_distinct_lines
            );
        }
        return { decline_trace(7); Ok(None) };
    }
    // Renamability of every ABox literal against the complete literal set.
    let export_active = std::env::var_os("KM_EXPORT_MODEL_ACTIVE").is_some();
    let canon_clash = screen.literals.iter().any(|l| l.starts_with(CANON_PREFIX))
        || pending.iter().any(|(_, lexical)| lexical.starts_with(CANON_PREFIX));
    let renaming = !export_active && !screen.string_sensitive && !canon_clash;
    for (index, (canonical, lexical)) in pending.iter().enumerate() {
        abox.renamable[index] = renaming
            && canonical.ends_with(&format!("^^{XSD_STRING}"))
            && !screen.literals.contains(lexical);
    }
    let individuals = abox.individuals.names.len();
    // Component canonicalisation relies on closure of the TBox under disjoint
    // unions, which TBox nominals break. Homomorphic merging that fixes every
    // nominal individual remains sound for consistency; publication then
    // additionally requires the TBox sandwich check (see `Quotient::tbox`).
    let sandwich = !screen.nominal_individuals.is_empty();
    // Cheap snapshots of pre-canonicalisation assertions; hash sets for
    // `subset_of_source` are built only if the quotient passes `min_reduction`.
    let orig_classes = abox.class_assertions.clone();
    let orig_roles = abox.role_assertions.clone();
    let orig_data = abox.data_assertions.clone();
    let iso_target = if !sandwich {
        canonicalize_components(&mut abox)
    } else {
        (0..individuals as u32).collect()
    };
    let mut pinned = vec![false; abox.individuals.names.len()];
    for name in &screen.nominal_individuals {
        if let Some(&id) = abox.individuals.ids.get(name) {
            pinned[id as usize] = true;
        }
    }

    let restricted_data_names = screen.restricted_data();
    let restricted_roles_names = screen.restricted_roles();
    let restricted_data: HashSet<u32> = abox
        .properties
        .names
        .iter()
        .enumerate()
        .filter(|(_, name)| restricted_data_names.contains(*name))
        .map(|(i, _)| i as u32)
        .collect();
    let restricted_roles: HashSet<u32> = abox
        .roles
        .names
        .iter()
        .enumerate()
        .filter(|(_, name)| restricted_roles_names.contains(*name))
        .map(|(i, _)| i as u32)
        .collect();
    let abstraction = if export_active {
        None
    } else {
        abstract_counted_values(&abox, &screen, &restricted_data)
    };
    if std::env::var_os("KM_TIMING").is_some() && abstraction.is_some() {
        eprintln!("KM_TIMING ABox quotient: count-restricted data values abstracted to their datatype class");
    }
    let guarded_pullback = abstraction.as_ref().is_some_and(|a| !a.copy_safe);
    let abstraction_map = abstraction.as_ref().map(|a| &a.map);
    let mut guard_blocked = vec![false; abox.individuals.names.len()];
    if guarded_pullback && !screen.guarded_roles.is_empty() {
        let closed_guarded = screen.closed_guarded_roles();
        for &(r, a, b) in &abox.role_assertions {
            let r_name = &abox.roles.names[r as usize];
            if closed_guarded.contains(&(r_name.clone(), false)) {
                guard_blocked[b as usize] = true;
            }
            if closed_guarded.contains(&(r_name.clone(), true)) {
                guard_blocked[a as usize] = true;
            }
        }
    }
    let block = merge_blocks(
        &abox,
        &restricted_data,
        &restricted_roles,
        pinned,
        &guard_blocked,
        guarded_pullback,
        abstraction_map,
    );
    // Representative: first individual (in source order) of each dense block id.
    let mut max_block = 0usize;
    let mut has_block = false;
    for &b in &block {
        if b != u32::MAX {
            has_block = true;
            max_block = max_block.max(b as usize);
        }
    }
    let mut rep_of_block = if has_block { vec![u32::MAX; max_block + 1] } else { Vec::new() };
    let mut blocks = 0usize;
    for (x, &b) in block.iter().enumerate() {
        if b != u32::MAX && rep_of_block[b as usize] == u32::MAX {
            rep_of_block[b as usize] = x as u32;
            blocks += 1;
        }
    }
    // In guarded `π`-pullback mode, only blocks that actually merge >= 2
    // distinct original values of some abstracted functional data property
    // require `π`-pullback duplication and guards; every other block retains
    // its exact original value. In copy-safe mode, every abstracted value is
    // replaced by its datatype-class representative with no extra guards
    // (matching BASE's exact reduction on ontologies like ore_ont_4572 and DERMLEX).
    let mut block_prop_values: HashMap<(u32, u32), HashSet<Value>> = HashMap::new();
    if guarded_pullback {
        if let Some(map) = abstraction_map {
            for &(p, x, v) in &abox.data_assertions {
                if map.contains_key(&(p, v)) {
                    let b = block[x as usize];
                    if b != u32::MAX {
                        block_prop_values.entry((b, p)).or_default().insert(v);
                    }
                }
            }
        }
    }
    let merged_block_props: HashSet<(u32, u32)> = block_prop_values
        .into_iter()
        .filter(|(_, vals)| vals.len() >= 2)
        .map(|(k, _)| k)
        .collect();
    let duplicated_blocks: BTreeSet<u32> = merged_block_props.iter().map(|&(b, _)| b).collect();
    let rep_id = |x: u32| -> u32 { rep_of_block[block[x as usize] as usize] };

    // Deduplicate quotient assertions as integer tuples and abort early at
    // `site 7` before formatting any `String` lines or building `source_*` sets.
    let too_many = |count: usize| -> bool {
        count.saturating_mul(min_reduction) > assertions
            || (sandwich && blocks > 64 && count.saturating_mul(64) > assertions)
    };
    let mut unique_count = 0usize;
    let mut seen_classes: HashSet<(u32, u32)> = HashSet::new();
    let mut ordered_classes: Vec<(u32, u32)> = Vec::new();
    for &(x, c) in &abox.class_assertions {
        let pair = (rep_id(x), c);
        if seen_classes.insert(pair) {
            ordered_classes.push(pair);
            unique_count += 1;
            if too_many(unique_count) {
                return { decline_trace(7); Ok(None) };
            }
        }
    }
    let mut seen_roles: HashSet<(u32, u32, u32)> = HashSet::new();
    let mut ordered_roles: Vec<(u32, u32, u32)> = Vec::new();
    for &(r, a, b) in &abox.role_assertions {
        let triple = (r, rep_id(a), rep_id(b));
        if seen_roles.insert(triple) {
            ordered_roles.push(triple);
            unique_count += 1;
            if too_many(unique_count) {
                return { decline_trace(7); Ok(None) };
            }
        }
    }
    // Thinning: keep one renamable value per (node, unrestricted property).
    let mut thinned: HashMap<(u32, u32), Value> = HashMap::new();
    let mut seen_data: HashSet<(u32, u32, Value)> = HashSet::new();
    let mut ordered_data: Vec<(u32, u32, Value)> = Vec::new();
    for &(p, x, v) in &abox.data_assertions {
        let b = block[x as usize];
        let node = rep_of_block[b as usize];
        if !export_active && !restricted_data.contains(&p) && abox.is_renamable(v) {
            let slot = thinned.entry((node, p)).or_insert(v);
            if v < *slot {
                *slot = v;
            }
            continue;
        }
        let v = if !guarded_pullback || merged_block_props.contains(&(b, p)) {
            abstraction_map.and_then(|map| map.get(&(p, v)).copied()).unwrap_or(v)
        } else {
            v
        };
        let triple = (p, node, v);
        if seen_data.insert(triple) {
            ordered_data.push(triple);
            unique_count += 1;
            if too_many(unique_count) {
                return { decline_trace(7); Ok(None) };
            }
        }
    }
    let mut thinned: Vec<_> = thinned.into_iter().collect();
    thinned.sort_unstable();
    for ((node, p), v) in thinned {
        let triple = (p, node, v);
        if seen_data.insert(triple) {
            ordered_data.push(triple);
            unique_count += 1;
            if too_many(unique_count) {
                return { decline_trace(7); Ok(None) };
            }
        }
    }
    let mut seen_identities: HashSet<(bool, Vec<u32>)> = HashSet::new();
    let mut ordered_identities: Vec<(bool, Vec<u32>)> = Vec::new();
    let mut identities_subset = true;
    for (same, members) in &abox.identities {
        // An identity axiom is a source axiom only if no member was renamed
        // to its block representative.
        identities_subset &= members.iter().all(|&m| rep_id(m) == m);
        let mapped: Vec<u32> = members.iter().map(|&m| rep_id(m)).collect();
        let key = (*same, mapped);
        if seen_identities.insert(key.clone()) {
            ordered_identities.push(key);
            unique_count += 1;
            if too_many(unique_count) {
                return { decline_trace(7); Ok(None) };
            }
        }
    }

    let source_classes: HashSet<(u32, u32)> = orig_classes.into_iter().collect();
    let source_roles: HashSet<(u32, u32, u32)> = orig_roles.into_iter().collect();
    let source_data: HashSet<(u32, u32, Value)> = orig_data.into_iter().collect();
    let mut subset_of_source = duplicated_blocks.is_empty() && identities_subset;

    let mut lines: Vec<String> = Vec::with_capacity(unique_count + duplicated_blocks.len() * (screen.guarded_roles.len() + 1));
    let mut seen: HashSet<String> = HashSet::new();
    let mut push = |line: String, lines: &mut Vec<String>| {
        if seen.insert(line.clone()) {
            lines.push(line);
        }
    };
    for &(rep, c) in &ordered_classes {
        subset_of_source &= source_classes.contains(&(rep, c));
        push(
            format!(
                "ClassAssertion({} {})",
                abox.classes.names[c as usize], abox.individuals.names[rep as usize]
            ),
            &mut lines,
        );
    }
    for &(r, rep_a, rep_b) in &ordered_roles {
        subset_of_source &= source_roles.contains(&(r, rep_a, rep_b));
        push(
            format!(
                "ObjectPropertyAssertion({} {} {})",
                abox.roles.names[r as usize],
                abox.individuals.names[rep_a as usize],
                abox.individuals.names[rep_b as usize]
            ),
            &mut lines,
        );
    }
    for &(p, node, v) in &ordered_data {
        subset_of_source &= source_data.contains(&(p, node, v));
        push(
            format!(
                "DataPropertyAssertion({} {} {})",
                abox.properties.names[p as usize],
                abox.individuals.names[node as usize],
                render_value(&abox, v)
            ),
            &mut lines,
        );
    }
    for (same, mapped) in &ordered_identities {
        let names: Vec<&str> = mapped.iter().map(|&m| abox.individuals.names[m as usize].as_str()).collect();
        push(
            format!(
                "{}({})",
                if *same { "SameIndividual" } else { "DifferentIndividuals" },
                names.join(" ")
            ),
            &mut lines,
        );
    }
    if !duplicated_blocks.is_empty() {
        let mut sorted_nominals: Vec<&str> =
            screen.nominal_individuals.iter().map(String::as_str).collect();
        sorted_nominals.sort_unstable();
        for &b in &duplicated_blocks {
            let q = &abox.individuals.names[rep_of_block[b as usize] as usize];
            if !sorted_nominals.is_empty() {
                push(
                    format!(
                        "ClassAssertion(ObjectComplementOf(ObjectOneOf({})) {q})",
                        sorted_nominals.join(" ")
                    ),
                    &mut lines,
                );
            }
            for (role_iri, is_inv) in &screen.guarded_roles {
                if !*is_inv {
                    push(
                        format!(
                            "ClassAssertion(ObjectAllValuesFrom(ObjectInverseOf({role_iri}) {OWL_NOTHING_ANGLE}) {q})"
                        ),
                        &mut lines,
                    );
                } else {
                    push(
                        format!(
                            "ClassAssertion(ObjectAllValuesFrom({role_iri} {OWL_NOTHING_ANGLE}) {q})"
                        ),
                        &mut lines,
                    );
                }
            }
        }
    }
    if sandwich && blocks > 64 && lines.len().saturating_mul(64) > assertions {
        return { decline_trace(7); Ok(None) };
    }
    if lines.len().saturating_mul(min_reduction) > assertions {
        if std::env::var_os("KM_TIMING").is_some() {
            eprintln!(
                "KM_TIMING ABox quotient reduction too small: individuals={} blocks={} assertions={} lines={} roles={} classes={} data={} restricted_roles={} restricted_data={}",
                individuals, blocks, assertions, lines.len(),
                abox.role_assertions.len(), abox.class_assertions.len(), abox.data_assertions.len(),
                restricted_roles.len(), restricted_data.len()
            );
        }
        return { decline_trace(7); Ok(None) };
    }
    // Atomic mode: the quotient asserts exactly one named class per node and
    // nothing else. Over a TBox closed under disjoint unions the ontology is
    // then consistent iff every asserted class is satisfiable in the TBox, so
    // the TBox alone is classified (without any individual) and the asserted
    // classes are checked against its unsatisfiable set.
    let atomic = (!sandwich
        && abox.role_assertions.is_empty()
        && abox.data_assertions.is_empty()
        && abox.identities.is_empty())
    .then(|| {
        let mut per_node: HashMap<u32, HashSet<u32>> = HashMap::new();
        for &(x, c) in &abox.class_assertions {
            per_node.entry(rep_of_block[block[x as usize] as usize]).or_default().insert(c);
        }
        let mut classes = Vec::new();
        for set in per_node.values() {
            if set.len() != 1 {
                return None;
            }
            let name = &abox.classes.names[*set.iter().next()? as usize];
            let iri = name.strip_prefix('<')?.strip_suffix('>')?;
            if iri == OWL_NOTHING {
                return None;
            }
            if iri != OWL_THING {
                classes.push(iri.to_string());
            }
        }
        classes.sort_unstable();
        classes.dedup();
        Some(classes)
    })
    .flatten();
    // Source with every ABox item removed, quotient inserted before the
    // closing parenthesis of the ontology.
    let mut tbox = String::with_capacity(text.len() / 4);
    let mut cursor = 0;
    for (start, end) in abox_spans {
        tbox.push_str(&text[cursor..start]);
        cursor = end;
    }
    tbox.push_str(&text[cursor..document.close]);
    let mut out = tbox.clone();
    if atomic.is_none() {
        out.push('\n');
        for line in &lines {
            out.push_str(line);
            out.push('\n');
        }
    }
    out.push_str(&text[document.close..]);
    tbox.push_str(&text[document.close..]);
    if export_active {
        let strip_angle = |s: &str| s.trim_start_matches('<').trim_end_matches('>').to_string();
        if atomic.is_some() {
            let mut pairs: Vec<(String, String)> = source_classes
                .iter()
                .map(|&(x, c)| {
                    (
                        strip_angle(&abox.individuals.names[x as usize]),
                        strip_angle(&abox.classes.names[c as usize]),
                    )
                })
                .collect();
            pairs.sort();
            pairs.dedup();
            super::model_export::record_abox_quotient_atomic(pairs);
        } else {
            let mut by_rep: std::collections::BTreeMap<String, Vec<String>> =
                std::collections::BTreeMap::new();
            for x in 0..individuals {
                let target = iso_target[x] as usize;
                let b = block[target];
                if b == u32::MAX {
                    continue;
                }
                if let Some(&rep) = rep_of_block.get(b as usize).filter(|&&r| r != u32::MAX) {
                    let rep_iri = strip_angle(&abox.individuals.names[rep as usize]);
                    let ind_iri = strip_angle(&abox.individuals.names[x]);
                    by_rep.entry(rep_iri).or_default().push(ind_iri);
                }
            }
            for members in by_rep.values_mut() {
                members.sort();
                members.dedup();
            }
            super::model_export::record_abox_quotient_blocks(by_rep.into_iter().collect());
        }
    }
    Ok(Some(Built {
        source: out,
        tbox: sandwich.then_some(tbox),
        atomic_classes: atomic,
        subset_of_source,
        stats: (individuals, blocks, assertions, lines.len()),
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn build(text: &str) -> Option<String> {
        build_from_text(text, 1, 1).unwrap().map(|b| b.source)
    }

    fn quotient_lines(text: &str) -> Vec<String> {
        build_from_text(text, 1, 1)
            .unwrap()
            .map(|b| {
                b.source
                    .lines()
                    .filter(|l| l.contains("Assertion(") || l.contains("Individual"))
                    .map(str::to_string)
                    .collect()
            })
            .unwrap_or_default()
    }

    const HEAD: &str = "Prefix(:=<http://e/>)\nPrefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\nOntology(<http://e/o>\n";

    fn many(body: &str, n: usize) -> String {
        (0..n).map(|i| body.replace("{i}", &i.to_string())).collect::<Vec<_>>().join("\n")
    }

    /// Issue #16: the gate counts over the whole file. The counts must not
    /// depend on the chunk size (occurrences across chunk borders, a short
    /// token inside the carried bytes) nor on the order of the lines.
    #[test]
    fn token_counts_are_exact_for_every_chunk_size_and_line_order() {
        let _test_env = crate::test_env::read();
        let lines: Vec<String> = (0..120)
            .map(|i| match i % 4 {
                0 => format!("ClassAssertion(:C{i} :a{i})"),
                1 => format!("Declaration(NamedIndividual(:a{i}))"),
                2 => format!("SameIndividual(:a{i} :b{i})"),
                _ => format!("AnnotationAssertion(rdfs:label :C{i} \"Individual Individual\")"),
            })
            .collect();
        let tokens: &[&[u8]] = &[b"Assertion", b"Individual", b"AnnotationAssertion", b"NamedIndividual", b"al"];
        let never = |_: &[usize]| false;
        let mut expected: Option<Vec<usize>> = None;
        for rotation in [0usize, 1, 7, 59] {
            let mut order = lines.clone();
            order.rotate_left(rotation);
            if rotation == 7 {
                order.reverse();
            }
            let text = order.join("\n") + "\n";
            let naive: Vec<usize> = tokens
                .iter()
                .map(|token| text.as_bytes().windows(token.len()).filter(|w| w == token).count())
                .collect();
            assert_eq!(expected.get_or_insert_with(|| naive.clone()), &naive, "the naive count depends on the order");
            // 30 class assertions and 30 identity axioms; 60 further
            // occurrences of Individual in the annotation values.
            assert_eq!(abox_keywords(&naive), 30 + 30 + 60);
            let file = TempPath::new(".count-tokens.ofn");
            std::fs::write(file.path(), &text).unwrap();
            for chunk in [1usize, 2, 3, 5, 9, 10, 11, 19, 20, 64, 1 << 20] {
                assert_eq!(
                    count_tokens_chunked(file.path(), tokens, &never, chunk).unwrap(),
                    naive,
                    "chunk {chunk} rotation {rotation}"
                );
                // Early stop: the difference never passes the bound unseen
                // and is never above the final value.
                let stop = |hits: &[usize]| abox_keywords(hits) >= 50;
                let hits = count_tokens_chunked(file.path(), tokens, &stop, chunk).unwrap();
                assert!((50..=120).contains(&abox_keywords(&hits)), "early stop, chunk {chunk}: {hits:?}");
            }
        }
    }

    /// Issue #16: assertions that none of the three windows of the earlier
    /// gate touches (start, middle, end of the file) are still seen, and so
    /// are those of a source below the earlier size bound.
    #[test]
    fn gate_sees_assertions_wherever_they_stand() {
        let _test_env = crate::test_env::read();
        let filler = |n: usize| -> String {
            (0..n).map(|i| format!("SubClassOf(:C{i} :D{i})\n")).collect()
        };
        let assertions = |n: usize| -> String {
            (0..n).map(|i| format!("ClassAssertion(:C :a{i})\n")).collect()
        };
        let quarter = filler(40_000);
        assert!(quarter.len() > 2 * SAMPLE_BYTES);
        let enough = assertions(MIN_ABOX_ASSERTIONS);
        let file = TempPath::new(".gate-order.ofn");
        // Start window: filler. Middle window: filler. End window: filler.
        let text = format!("{quarter}{enough}{quarter}{quarter}{quarter}{quarter}");
        std::fs::write(file.path(), &text).unwrap();
        assert!(!gate_of_2_1_5(file.path(), text.len() as u64).unwrap());
        assert!(looks_like_abox(file.path()).unwrap());
        // The same assertions in a short text.
        assert!(enough.len() < 4_000_000);
        std::fs::write(file.path(), &enough).unwrap();
        assert!(!gate_of_2_1_5(file.path(), enough.len() as u64).unwrap());
        assert!(looks_like_abox(file.path()).unwrap());
        // One assertion fewer than the builder's bound: declined in every order.
        let fewer = assertions(MIN_ABOX_ASSERTIONS - 1);
        for text in [format!("{fewer}{quarter}"), format!("{quarter}{fewer}"), format!("{quarter}{fewer}{quarter}")] {
            std::fs::write(file.path(), &text).unwrap();
            assert!(!looks_like_abox(file.path()).unwrap());
        }
    }

    /// The gate may only turn away what the builder declines: a text the
    /// builder takes has at least `MIN_ABOX_ASSERTIONS` gate tokens.
    #[test]
    fn gate_admits_every_source_the_builder_takes() {
        let _test_env = crate::test_env::read();
        let mut body = String::from("Prefix(:=<http://e/>)\nOntology(<http://e/o>\nSubClassOf(:C :D)\n");
        for i in 0..MIN_ABOX_ASSERTIONS {
            body.push_str(&format!("ClassAssertion(:C :a{i})\n"));
        }
        body.push_str(")\n");
        assert!(build_from_text(&body, MIN_ABOX_ASSERTIONS, MIN_REDUCTION).unwrap().is_some());
        let file = TempPath::new(".gate-builder.ofn");
        std::fs::write(file.path(), &body).unwrap();
        assert!(looks_like_abox(file.path()).unwrap());
        let fewer = body.replacen("ClassAssertion(:C :a0)\n", "", 1);
        assert!(build_from_text(&fewer, MIN_ABOX_ASSERTIONS, MIN_REDUCTION).unwrap().is_none());
        std::fs::write(file.path(), &fewer).unwrap();
        assert!(!looks_like_abox(file.path()).unwrap());
    }

    /// OWL API banner comments (the Protégé plugin's source) do not stop the
    /// quotient; `#` inside IRIs and literals stays text.
    #[test]
    fn comments_are_skipped_like_the_main_parser() {
        let _test_env = crate::test_env::write();
        let plain = format!(
            "{HEAD}SubClassOf(:A :B)\n{}\nAnnotationAssertion(<http://www.w3.org/2000/01/rdf-schema#label> :A \"x\n# not a comment\")\n)\n",
            many("ClassAssertion(:A :a{i})", 20)
        );
        let commented = plain
            .replacen("SubClassOf", "############################\n#   Classes\n############################\n\n# Class: <http://e/A> (\"A\")\nSubClassOf", 1)
            .replacen(")\n)\n", ") # trailing comment\n)\n", 1);
        assert_ne!(plain, commented);
        let a = build(&plain).expect("plain source builds");
        let b = build(&commented).expect("commented source builds");
        assert_eq!(quotient_lines(&plain), quotient_lines(&commented));
        assert!(b.contains("# not a comment"), "{b}");
        assert!(a.contains("# not a comment"));
    }

    #[test]
    fn source_subset_flag_is_exact() {
        let _test_env = crate::test_env::write();
        // Equal-key individuals merge onto the first one; every emitted
        // assertion is then a source assertion of that representative.
        let subset = format!("{HEAD}SubClassOf(:A :B)\n{}\n)\n", many("ClassAssertion(:A :a{i})", 20));
        assert!(build_from_text(&subset, 1, 1).unwrap().unwrap().subset_of_source);
        // a1 and a2 merge; s(a2, c) is emitted as s(a1, c), which the source
        // does not contain.
        let merged = format!(
            "{HEAD}SubClassOf(:A :B)\nClassAssertion(:A :a1)\nClassAssertion(:A :a2)\n\
             ObjectPropertyAssertion(:r :a1 :c)\nObjectPropertyAssertion(:s :a2 :c)\n)\n"
        );
        let built = build_from_text(&merged, 1, 1).unwrap().unwrap();
        assert!(built.source.contains("ObjectPropertyAssertion(<http://e/s> <http://e/a1> <http://e/c>)"), "{}", built.source);
        assert!(!built.subset_of_source);
    }

    #[test]
    fn merges_individuals_with_equal_keys_and_expands_prefixes() {
        let _test_env = crate::test_env::write();
        let text = format!(
            "{HEAD}SubClassOf(:A :B)\n{}\n{}\n)\n",
            many("ClassAssertion(:A :a{i})", 20),
            many("ObjectPropertyAssertion(:r :a{i} <http://e/b{i}>)", 20)
        );
        let lines = quotient_lines(&text);
        assert_eq!(lines.len(), 2, "{lines:?}");
        assert!(lines.contains(&"ClassAssertion(<http://e/A> <http://e/a0>)".to_string()), "{lines:?}");
    }

    #[test]
    fn declines_nominals_keys_rules_and_universal_role() {
        let _test_env = crate::test_env::write();
        for axiom in [
            "HasKey(:A () (:p))",
            "SubObjectPropertyOf(owl:topObjectProperty :r)",
            "SubObjectPropertyOf(:r owl:bottomObjectProperty)",
            "SubClassOf(:A ObjectSomeValuesFrom(owl:topObjectProperty :B))",
            "ReflexiveObjectProperty(owl:bottomObjectProperty)",
            "FunctionalObjectProperty(owl:topObjectProperty)",
            "FunctionalDataProperty(owl:topDataProperty)",
            "NegativeObjectPropertyAssertion(:r :a0 :a1)",
        ] {
            let text = format!(
                "Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n{HEAD}{axiom}\n{}\n)\n",
                many("ClassAssertion(:A :a{i})", 20)
            );
            assert!(build(&text).is_none(), "{axiom}");
        }
        // Comments are skipped since 1.9.0 (OWL API banners, see
        // `comments_are_skipped_like_the_main_parser`): same quotient.
        let comment = format!("{HEAD}# comment\n{}\n)\n", many("ClassAssertion(:A :a{i})", 20));
        let plain = format!("{HEAD}{}\n)\n", many("ClassAssertion(:A :a{i})", 20));
        assert!(build(&comment).is_some());
        assert_eq!(quotient_lines(&comment), quotient_lines(&plain));
        let abox_nominal = format!(
            "{HEAD}{}\nClassAssertion(ObjectHasValue(:r :x) :y)\n)\n",
            many("ClassAssertion(:A :a{i})", 20)
        );
        assert!(build(&abox_nominal).is_none());
    }

    #[test]
    fn tautologies_are_excised_from_quotient_and_tbox() {
        let _test_env = crate::test_env::write();
        for tautology in [
            "SubObjectPropertyOf(:r owl:topObjectProperty)",
            "SubObjectPropertyOf(ObjectPropertyChain(:r :s) owl:topObjectProperty)",
            "SubObjectPropertyOf(owl:bottomObjectProperty :r)",
            "SubObjectPropertyOf(ObjectPropertyChain(:r owl:bottomObjectProperty) :s)",
            "SubObjectPropertyOf(owl:topObjectProperty ObjectInverseOf(owl:topObjectProperty))",
            "EquivalentObjectProperties(owl:topObjectProperty ObjectInverseOf(owl:topObjectProperty))",
            "InverseObjectProperties(owl:topObjectProperty owl:topObjectProperty)",
            "InverseObjectProperties(owl:bottomObjectProperty owl:bottomObjectProperty)",
            "DisjointObjectProperties(:r owl:bottomObjectProperty)",
            "ReflexiveObjectProperty(owl:topObjectProperty)",
            "SymmetricObjectProperty(owl:topObjectProperty)",
            "TransitiveObjectProperty(owl:bottomObjectProperty)",
            "FunctionalObjectProperty(owl:bottomObjectProperty)",
            "InverseFunctionalObjectProperty(owl:bottomObjectProperty)",
            "IrreflexiveObjectProperty(owl:bottomObjectProperty)",
            "AsymmetricObjectProperty(owl:bottomObjectProperty)",
            "ObjectPropertyDomain(owl:bottomObjectProperty :A)",
            "ObjectPropertyRange(owl:topObjectProperty owl:Thing)",
            "SubDataPropertyOf(:p owl:topDataProperty)",
            "SubDataPropertyOf(owl:bottomDataProperty :p)",
            "DisjointDataProperties(:p owl:bottomDataProperty)",
            "FunctionalDataProperty(owl:bottomDataProperty)",
            "DataPropertyDomain(owl:bottomDataProperty :A)",
            "DataPropertyRange(owl:topDataProperty <http://www.w3.org/2000/01/rdf-schema#Literal>)",
            "SubClassOf(:A ObjectSomeValuesFrom(owl:topObjectProperty :A))",
            "SubClassOf(ObjectAllValuesFrom(owl:topObjectProperty :A) :A)",
            "SubClassOf(ObjectSomeValuesFrom(owl:bottomObjectProperty :A) :B)",
            "SubClassOf(:A ObjectAllValuesFrom(owl:bottomObjectProperty :B))",
            "HasKey(owl:Nothing (:r) ())",
            "HasKey(:A (owl:bottomObjectProperty) ())",
            "ObjectPropertyAssertion(owl:topObjectProperty :a0 :a1)",
            "NegativeObjectPropertyAssertion(owl:bottomObjectProperty :a0 :a1)",
            "DataPropertyAssertion(owl:topDataProperty :a0 \"x\"^^xsd:string)",
            "NegativeDataPropertyAssertion(owl:bottomDataProperty :a0 \"x\"^^xsd:string)",
        ] {
            let text = format!(
                "Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n{HEAD}{tautology}\n{}\n)\n",
                many("ClassAssertion(:A :a{i})", 20)
            );
            let out = build(&text).unwrap_or_else(|| panic!("tautology declined: {tautology}"));
            assert!(
                !out.contains("topObjectProperty")
                    && !out.contains("bottomObjectProperty")
                    && !out.contains("topDataProperty")
                    && !out.contains("bottomDataProperty"),
                "tautology survived in quotient for {tautology}:\n{out}"
            );
        }
    }

    #[test]
    fn tbox_nominals_pin_their_individuals_and_request_the_sandwich() {
        let _test_env = crate::test_env::write();
        let text = format!(
            "{HEAD}EquivalentClasses(:C ObjectSomeValuesFrom(:r ObjectOneOf(:a0 :a1)))\n{}\n)\n",
            many("ClassAssertion(:A :a{i})", 20)
        );
        let built = build_from_text(&text, 1, 1).unwrap().expect("quotient");
        let tbox = built.tbox.expect("sandwich TBox");
        assert!(!tbox.contains("ClassAssertion"));
        assert!(tbox.contains("ObjectOneOf"));
        let lines: Vec<_> = built.source.lines().filter(|l| l.starts_with("ClassAssertion")).collect();
        // a0 and a1 are fixed; all other individuals merge into one.
        assert_eq!(lines.len(), 3, "{lines:?}");
        assert!(lines.contains(&"ClassAssertion(<http://e/A> <http://e/a1>)"), "{lines:?}");
        let plain = format!("{HEAD}{}\n)\n", many("ClassAssertion(:A :a{i})", 20));
        assert!(build_from_text(&plain, 1, 1).unwrap().unwrap().tbox.is_none());
    }

    /// Diagnostic admission survey: `KM_ABOX_QUOTIENT_SURVEY=<file of paths>
    /// cargo test --release --lib abox_quotient_survey -- --ignored --nocapture`.
    #[test]
    #[ignore]
    fn abox_quotient_survey() {
        let _test_env = crate::test_env::write();
        let Some(list) = std::env::var_os("KM_ABOX_QUOTIENT_SURVEY") else { return };
        for path in std::fs::read_to_string(list).unwrap().lines() {
            let started = std::time::Instant::now();
            let result = try_build(Path::new(path)).unwrap();
            match result {
                Some(q) => println!(
                    "ADMIT {path} individuals={} blocks={} assertions={} quotient={} sandwich={} secs={:.2}",
                    q.individuals,
                    q.blocks,
                    q.assertions,
                    q.quotient_assertions,
                    q.tbox.is_some(),
                    started.elapsed().as_secs_f64()
                ),
                None => println!("DECLINE {path} secs={:.2}", started.elapsed().as_secs_f64()),
            }
        }
    }

    #[test]
    fn taxonomy_comparison_ignores_representation_only() {
        let _test_env = crate::test_env::write();
        let c = |rows: &[(&str, &str)], unsat: &[&str]| super::super::Classification {
            approximate: None,
            consistent: true,
            subsumptions: rows.iter().map(|(a, b)| [a.to_string(), b.to_string()]).collect(),
            unsatisfiable: unsat.iter().map(|u| u.to_string()).collect(),
            dropped: 0,
        };
        let reduced = c(&[("A", "B"), ("B", "C")], &[]);
        let closed = c(
            &[
                ("A", "B"),
                ("B", "C"),
                ("A", "C"),
                ("A", "http://www.w3.org/2002/07/owl#Thing"),
                ("A", "A"),
            ],
            &[],
        );
        assert!(same_taxonomy(&reduced, &closed));
        let user_owl_thing = c(&[("A", "B"), ("B", "C"), ("A", "owl:Thing")], &[]);
        assert!(!same_taxonomy(&reduced, &user_owl_thing));
        let more = c(&[("A", "B"), ("B", "C"), ("C", "A")], &[]);
        assert!(!same_taxonomy(&reduced, &more));
        let unsat = c(&[("A", "B"), ("B", "C"), ("D", "A")], &["D"]);
        let unsat_alone = c(&[("A", "B"), ("B", "C")], &["D"]);
        assert!(same_taxonomy(&unsat, &unsat_alone));
        assert!(!same_taxonomy(&unsat_alone, &reduced));
    }

    #[test]
    fn single_class_abox_becomes_a_tbox_with_asserted_class_checks() {
        let _test_env = crate::test_env::write();
        let text = format!(
            "{HEAD}SubClassOf(:A :B)\n{}\n{}\nClassAssertion(owl:Thing :t)\n)\n",
            many("ClassAssertion(:A :a{i})", 20),
            many("ClassAssertion(:B :b{i})", 20)
        );
        let built = build_from_text(&text, 1, 1).unwrap().expect("quotient");
        assert!(!built.source.contains("ClassAssertion"));
        assert_eq!(
            built.atomic_classes.unwrap(),
            vec!["http://e/A".to_string(), "http://e/B".to_string()]
        );
        // Two classes on one individual need a joint check: keep the ABox.
        let joint = format!("{HEAD}{}\nClassAssertion(:B :a0)\n)\n", many("ClassAssertion(:A :a{i})", 20));
        let built = build_from_text(&joint, 1, 1).unwrap().expect("quotient");
        assert!(built.atomic_classes.is_none());
        assert!(built.source.contains("ClassAssertion"));
    }

    #[test]
    fn multiline_literals_and_annotations_are_read() {
        let _test_env = crate::test_env::write();
        let text = format!(
            "{HEAD}{}\nDataPropertyAssertion(Annotation(:c \"x\") :p :a0 \"line one\nline two\"^^xsd:string)\n)\n",
            many("ClassAssertion(:A :a{i})", 20)
        );
        let out = build(&text).expect("quotient");
        assert!(!out.contains("Annotation(:c"));
    }

    #[test]
    fn functional_data_values_keep_individuals_apart() {
        let _test_env = crate::test_env::write();
        let text = format!(
            "{HEAD}FunctionalDataProperty(:f)\nSubDataPropertyOf(:g :f)\n{}\n{}\n)\n",
            many("ClassAssertion(:A :a{i})", 20),
            many("DataPropertyAssertion(:g :a{i} \"{i}\"^^xsd:integer)", 20)
        );
        let lines = quotient_lines(&text);
        // :g inherits the count restriction of :f; integer values are never
        // renamed, so all 20 individuals stay apart.
        assert_eq!(lines.iter().filter(|l| l.starts_with("ClassAssertion")).count(), 20);
    }

    #[test]
    fn isolated_functional_values_are_abstracted_to_their_class() {
        let _test_env = crate::test_env::write();
        let base = |extra: &str| format!(
            "{HEAD}FunctionalDataProperty(:f)\nDataPropertyRange(:f xsd:integer)\n{extra}{}\n{}\n)\n",
            many("ClassAssertion(:A :a{i})", 20),
            many("DataPropertyAssertion(:f :a{i} \"{i}\"^^xsd:integer)", 20)
        );
        let a_classes = |text: &str| {
            quotient_lines(text)
                .iter()
                .filter(|l| l.starts_with("ClassAssertion(<http://e/A> "))
                .count()
        };
        // No construct can make two individuals coincide or tell two integers
        // apart: copy-safe mode merges all 20 into one block with one value
        // and no extra guards (quotient is a literal subset of source).
        assert_eq!(a_classes(&base("")), 1);
        let lines = quotient_lines(&base(""));
        assert_eq!(lines.iter().filter(|l| l.starts_with("DataPropertyAssertion")).count(), 1, "{lines:?}");
        assert!(build_from_text(&base(""), 1, 1).unwrap().unwrap().subset_of_source);
        // Copy-safe mode with one asserted functional-role successor per source
        // individual (ore_ont_4572 / DERMLEX pattern) must merge `:a1`, `:a2`,
        // `:a3` into one block rather than guard-blocking each target apart.
        let one_succ = "FunctionalObjectProperty(:r)\n\
            ObjectPropertyAssertion(:r :s1 :a1)\n\
            ObjectPropertyAssertion(:r :s2 :a2)\n\
            ObjectPropertyAssertion(:r :s3 :a3)\n";
        assert_eq!(a_classes(&base(one_succ)), 2);
        assert!(
            !quotient_lines(&base(one_succ))
                .iter()
                .any(|l| l.contains("ObjectAllValuesFrom")),
            "copy-safe mode must not emit pi-pullback guards"
        );
        // An integer subtype separates integers.
        assert_eq!(a_classes(&base("SubClassOf(:A DataSomeValuesFrom(:f xsd:nonNegativeInteger))\n")), 20);
        // Disjoint data properties block abstraction of :f.
        assert_eq!(a_classes(&base("DisjointDataProperties(:f :g)\n")), 20);
        // `DataMinCardinality` qualified by a concrete datatype records `:f` in `cardinality_data` (A49_M13).
        assert_eq!(a_classes(&base("SubClassOf(:A DataMinCardinality(1 :f xsd:integer))\n")), 20);
        // Unqualified `DataMinCardinality(1 :f)` is equivalent to `DataSomeValuesFrom(:f rdfs:Literal)`.
        assert_eq!(a_classes(&base("SubClassOf(:A DataMinCardinality(1 :f))\n")), 1);
        // A TBox literal names one value.
        assert_eq!(a_classes(&base("SubClassOf(:B DataHasValue(:f \"3\"^^xsd:integer))\n")), 20);
        // Inverse roles fall back to guarded π-pullback without needing extra role guards.
        assert_eq!(a_classes(&base("SubClassOf(:A ObjectSomeValuesFrom(ObjectInverseOf(:r) :B))\n")), 1);
        assert!(!build_from_text(&base("SubClassOf(:A ObjectSomeValuesFrom(ObjectInverseOf(:r) :B))\n"), 1, 1).unwrap().unwrap().subset_of_source);
        // `Functional(r⁻)` (= `InverseFunctional(r)`) falls back to guarded π-pullback and emits `∀r.⊥`.
        let inv_func = base("FunctionalObjectProperty(ObjectInverseOf(:r))\n");
        assert_eq!(a_classes(&inv_func), 1);
        assert!(!build_from_text(&inv_func, 1, 1).unwrap().unwrap().subset_of_source);
        let inv_func_lines = quotient_lines(&inv_func);
        assert!(
            inv_func_lines.iter().any(|l| l.contains("ObjectAllValuesFrom(<http://e/r> <http://www.w3.org/2002/07/owl#Nothing>)")),
            "expected ∀r.⊥ guard: {inv_func_lines:?}"
        );
        // Two asserted successors of a functional role fail copy-safe `seen_object`,
        // falling back to guarded π-pullback where `:a1` and `:a2` stay unabstracted.
        let two = "FunctionalObjectProperty(:r)\nObjectPropertyAssertion(:r :s :a1)\nObjectPropertyAssertion(:r :s :a2)\n";
        let two_lines = quotient_lines(&base(two));
        assert!(two_lines.iter().any(|l| l.contains("DataPropertyAssertion(<http://e/f> <http://e/a1> \"1\"^^")));
        assert!(two_lines.iter().any(|l| l.contains("DataPropertyAssertion(<http://e/f> <http://e/a2> \"2\"^^")));
        assert!(
            two_lines.iter().any(|l| l.contains("ObjectAllValuesFrom(ObjectInverseOf(<http://e/r>) <http://www.w3.org/2002/07/owl#Nothing>) <http://e/a0>")),
            "duplicated block :a0 must carry ∀r⁻.⊥ guard: {two_lines:?}"
        );
        assert!(
            !two_lines.iter().any(|l| l.contains("ObjectInverseOf(<http://e/r>)") && (l.contains("<http://e/a1>") || l.contains("<http://e/a2>"))),
            "unabstracted individuals must not receive guards: {two_lines:?}"
        );
    }

    #[test]
    fn non_owl2_datatypes_in_standard_namespaces_disable_abstraction() {
        let _test_env = crate::test_env::write();
        // Regression test for a99 Defect #2: non-OWL-2 datatypes in xsd:/rdf:
        // namespaces (`xsd:date`, `xsd:time`, `xsd:gYear`, `xsd:duration`,
        // `rdf:HTML`, `xsd:customType`) MUST set `string_sensitive = true` so
        // `abox_quotient` never abstracts `:f` across `:x1` and `:x2`.
        for dt in [
            "xsd:date",
            "xsd:time",
            "xsd:gYear",
            "xsd:duration",
            "rdf:HTML",
            "xsd:customType",
        ] {
            let src = format!(
                "Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)\n{HEAD}\
                 FunctionalDataProperty(:f)\n\
                 SubClassOf(:A DataSomeValuesFrom(:f {dt}))\n\
                 SubClassOf(:B DataAllValuesFrom(:f DataComplementOf({dt})))\n\
                 ClassAssertion(:A :x1)\n\
                 DataPropertyAssertion(:f :x1 \"1.5\"^^xsd:double)\n\
                 ClassAssertion(:A :x2)\n\
                 DataPropertyAssertion(:f :x2 \"2.5\"^^xsd:double)\n\
                 ClassAssertion(:B :z)\n\
                 DataPropertyAssertion(:f :z \"2.5\"^^xsd:double)\n)\n"
            );
            let lines = quotient_lines(&src);
            assert!(
                lines.iter().any(|l| l.contains("<http://e/x1>") && l.contains("\"1.5\"")),
                "non-OWL-2 datatype {dt} must not abstract :x1: {lines:?}"
            );
            assert!(
                lines.iter().any(|l| l.contains("<http://e/x2>") && l.contains("\"2.5\"")),
                "non-OWL-2 datatype {dt} must not merge :x2 into :x1: {lines:?}"
            );
        }
    }

    #[test]
    fn empty_haskey_is_not_excised_as_tautology() {
        let _test_env = crate::test_env::write();
        // Kills M07_aq_haskey_empty_lists_taut directly on `build_from_text`.
        let src = format!(
            "{HEAD}HasKey(:A () ())\n{}\n)\n",
            many("ClassAssertion(:A :a{i})", 20)
        );
        assert!(
            build(&src).is_none(),
            "HasKey(:A () ()) is not a tautology and must cause abox_quotient to decline"
        );
    }

    #[test]
    fn guarded_double_and_float_abstraction_with_nominals_and_blank_nodes_passes_conformance() {
        let _test_env = crate::test_env::write();
        let src = format!(
            "{HEAD}\
             Declaration(Class(:A))\n\
             Declaration(ObjectProperty(:r))\n\
             Declaration(ObjectProperty(:u))\n\
             Declaration(DataProperty(:val))\n\
             Declaration(NamedIndividual(:unit))\n\
             FunctionalObjectProperty(:u)\n\
             InverseFunctionalObjectProperty(:r)\n\
             FunctionalDataProperty(:val)\n\
             DataPropertyRange(:val xsd:double)\n\
             SubClassOf(:A DataMinCardinality(1 :val))\n\
             SubClassOf(:A ObjectHasValue(:u :unit))\n\
             {}\n{}\n{}\n)\n",
            many("ClassAssertion(:A _:b{i})", 20),
            many("ObjectPropertyAssertion(:u _:b{i} :unit)", 20),
            many("DataPropertyAssertion(:val _:b{i} \"{i}.5\"^^xsd:double)", 20),
        );
        crate::frontend::conformance::check_source(&src).expect("fixture valid");
        let built = build_from_text(&src, 1, 1).unwrap().expect("quotient built");
        assert!(!built.subset_of_source);
        assert!(built.tbox.is_some());
        crate::frontend::conformance::check_source(&built.source)
            .unwrap_or_else(|e| panic!("guarded quotient rejected: {e}\n{}", built.source));
        let dpa_count = built
            .source
            .lines()
            .filter(|l| l.starts_with("DataPropertyAssertion("))
            .count();
        assert_eq!(dpa_count, 1, "{}", built.source);
        assert!(
            built.source.contains("ClassAssertion(ObjectComplementOf(ObjectOneOf(<http://e/unit>)) _:b0)"),
            "{}",
            built.source
        );
        assert!(
            built.source.contains("ClassAssertion(ObjectAllValuesFrom(ObjectInverseOf(<http://e/u>) <http://www.w3.org/2002/07/owl#Nothing>) _:b0)"),
            "{}",
            built.source
        );
        assert!(
            built.source.contains("ClassAssertion(ObjectAllValuesFrom(<http://e/r> <http://www.w3.org/2002/07/owl#Nothing>) _:b0)"),
            "{}",
            built.source
        );
    }

    #[test]
    fn data_min_cardinality_blocks_string_value_thinning() {
        let _test_env = crate::test_env::write();
        let text = format!(
            "{HEAD}SubClassOf(DataMinCardinality(2 :p) owl:Nothing)\n\
             DataPropertyAssertion(:p :a0 \"v0\"^^xsd:string)\n\
             DataPropertyAssertion(:p :a0 \"w0\"^^xsd:string)\n\
             {}\n{}\n)\n",
            many("ClassAssertion(:A :a{i})", 20),
            many("DataPropertyAssertion(:p :a{i} \"s{i}\"^^xsd:string)", 20)
        );
        let lines = quotient_lines(&text);
        let a0_data: Vec<&String> = lines
            .iter()
            .filter(|l| l.starts_with("DataPropertyAssertion(<http://e/p> <http://e/a0> "))
            .collect();
        assert!(
            a0_data.len() >= 2,
            "DataMinCardinality must prevent thinning two distinct values on :a0 into one: {a0_data:?}"
        );
    }

    #[test]
    fn unrestricted_string_values_are_thinned() {
        let _test_env = crate::test_env::write();
        let text = format!(
            "{HEAD}DataPropertyRange(:p xsd:string)\n{}\n{}\n)\n",
            many("ClassAssertion(:A :a{i})", 20),
            many("DataPropertyAssertion(:p :a{i} \"v{i}\")", 20)
        );
        let lines = quotient_lines(&text);
        assert_eq!(lines.iter().filter(|l| l.starts_with("DataPropertyAssertion")).count(), 1, "{lines:?}");
    }

    #[test]
    fn isomorphic_components_with_renamed_strings_collapse() {
        let _test_env = crate::test_env::write();
        let text = format!(
            "{HEAD}FunctionalDataProperty(:id)\nDataPropertyRange(:kind DataOneOf(\"x\" \"y\"))\n{}\n{}\n{}\n{}\n)\n",
            many("ClassAssertion(:A :a{i})", 20),
            many("ObjectPropertyAssertion(:r :a{i} :b{i})", 20),
            many("DataPropertyAssertion(:id :a{i} \"id{i}\")", 20),
            many("DataPropertyAssertion(:kind :b{i} \"x\")", 20)
        );
        let lines = quotient_lines(&text);
        assert_eq!(lines.iter().filter(|l| l.starts_with("ClassAssertion")).count(), 1, "{lines:?}");
        assert!(lines.iter().any(|l| l.contains(CANON_PREFIX)), "{lines:?}");
        // TBox literals are never renamed.
        assert!(lines.iter().any(|l| l.contains("\"x\"^^")), "{lines:?}");
    }

    #[test]
    fn facet_restrictions_disable_string_renaming() {
        let _test_env = crate::test_env::write();
        let text = format!(
            "{HEAD}FunctionalDataProperty(:id)\nDataPropertyRange(:id DatatypeRestriction(xsd:string xsd:maxLength \"3\"^^xsd:integer))\n{}\n{}\n)\n",
            many("ClassAssertion(:A :a{i})", 20),
            many("DataPropertyAssertion(:id :a{i} \"id{i}\")", 20)
        );
        let lines = quotient_lines(&text);
        assert!(!lines.iter().any(|l| l.contains(CANON_PREFIX)), "{lines:?}");
        assert_eq!(lines.iter().filter(|l| l.starts_with("ClassAssertion")).count(), 20);
    }

    #[test]
    fn identity_participants_are_never_merged() {
        let _test_env = crate::test_env::write();
        let text = format!(
            "{HEAD}{}\nDifferentIndividuals(:a0 :a1)\n)\n",
            many("ClassAssertion(:A :a{i})", 20)
        );
        let lines = quotient_lines(&text);
        assert!(lines.contains(&"DifferentIndividuals(<http://e/a0> <http://e/a1>)".to_string()), "{lines:?}");
    }

    /// Re-validation of a quotient is skipped for the orchestrator's own
    /// rewrites (`TrustedRewrite`). Every rewrite of a valid source must
    /// therefore stay valid: TBox and declarations are copied verbatim, every
    /// emitted assertion reuses a source class, property, individual, and
    /// literal spelling (prefixed names expanded to the full IRI they denote),
    /// and the only new token is a canonical `xsd:string` literal. This test
    /// fails if a rewrite ever emits a document `check_source` rejects.
    #[test]
    fn quotients_of_valid_sources_pass_conformance() {
        let _test_env = crate::test_env::write();
        let sources = [
            // class + role assertions, merged blocks, expanded prefixes
            format!(
                "{HEAD}Declaration(Class(:A))\nSubClassOf(:A :B)\n{}\n{}\n)\n",
                many("ClassAssertion(:A :a{i})", 20),
                many("ObjectPropertyAssertion(:r :a{i} <http://e/b{i}>)", 20)
            ),
            // thinned and canonically renamed strings, TBox literal kept
            format!(
                "{HEAD}DataPropertyRange(:p xsd:string)\nSubClassOf(:A DataHasValue(:q \"x\"))\n{}\n{}\n{}\n)\n",
                many("ClassAssertion(:A :a{i})", 20),
                many("DataPropertyAssertion(:p :a{i} \"v{i}\")", 20),
                many("DataPropertyAssertion(:q :a{i} \"w{i}\"^^xsd:string)", 20)
            ),
            // typed literals under a count-restricted property, identities
            format!(
                "{HEAD}FunctionalDataProperty(:f)\n{}\n{}\nSameIndividual(:a0 :a1)\nDifferentIndividuals(:a2 :a3)\n)\n",
                many("ClassAssertion(:A :a{i})", 20),
                many("DataPropertyAssertion(:f :a{i} \"{i}\"^^xsd:integer)", 20)
            ),
            // isomorphic components over two roles
            format!(
                "{HEAD}SubClassOf(:A ObjectSomeValuesFrom(:r :B))\n{}\n{}\n{}\n)\n",
                many("ClassAssertion(:A :x{i})", 20),
                many("ObjectPropertyAssertion(:r :x{i} :y{i})", 20),
                many("DataPropertyAssertion(:p :y{i} \"s{i}\")", 20)
            ),
        ];
        let mut built_any = false;
        for source in &sources {
            crate::frontend::conformance::check_source(source)
                .unwrap_or_else(|e| panic!("fixture must be valid: {e}\n{source}"));
            let Some(built) = build_from_text(source, 1, 1).unwrap() else { continue };
            built_any = true;
            crate::frontend::conformance::check_source(&built.source)
                .unwrap_or_else(|e| panic!("quotient rejected: {e}\n{}", built.source));
            if let Some(tbox) = &built.tbox {
                crate::frontend::conformance::check_source(tbox)
                    .unwrap_or_else(|e| panic!("TBox document rejected: {e}\n{tbox}"));
            }
        }
        assert!(built_any, "no fixture produced a quotient");
    }
}

/// The source minus every axiom that mentions a data property, a datatype,
/// a literal, or a `Data*` constructor; `None` when nothing is removed.
///
/// A subset of an ontology has every model of the ontology, so its
/// inconsistency is the ontology's inconsistency. The caller publishes only
/// a certified inconsistent answer from it. Removing the data part lets the
/// native bridge decide object-level inconsistency that its datatype
/// admission would otherwise defer (ore_ont_1123: the quotient's TBox makes
/// `owl:Thing` unsatisfiable through universally satisfied `∀` definitions,
/// independently of its data properties).
pub(super) fn data_free_subset(path: &Path) -> Result<Option<TempPath>, OrchestrateError> {
    use crate::frontend::sexpr::Node;
    let text = std::fs::read_to_string(path)?;
    let Some(ontology_start) = text.find("Ontology(") else {
        return Ok(None);
    };
    let mut data_properties: HashSet<String> = HashSet::new();
    let parse = |text: &str, f: &mut dyn FnMut(&Node<'_>)| {
        crate::frontend::parse::for_each_ontology_child(text, |node| {
            f(node);
            Ok(())
        })
    };
    if parse(&text, &mut |node| {
        if let Node::List("Declaration", args) = node {
            if let [Node::List("DataProperty", inner)] = args.as_slice() {
                if let [Node::Atom(name)] = inner.as_slice() {
                    data_properties.insert(name.to_string());
                }
            }
        }
    })
    .is_err()
    {
        return Ok(None);
    }
    fn mentions_data(node: &Node<'_>, data_properties: &HashSet<String>) -> bool {
        match node {
            Node::Atom(atom) => {
                atom.starts_with('"') || atom.contains("^^") || data_properties.contains(*atom)
            }
            Node::List(head, args) => {
                head.starts_with("Data")
                    || *head == "Datatype"
                    || *head == "DatatypeDefinition"
                    || *head == "HasKey"
                    || args.iter().any(|arg| mentions_data(arg, data_properties))
            }
        }
    }
    fn write(node: &Node<'_>, out: &mut String) {
        match node {
            Node::Atom(atom) => out.push_str(atom),
            Node::List(head, args) => {
                out.push_str(head);
                out.push('(');
                for (index, arg) in args.iter().enumerate() {
                    if index > 0 {
                        out.push(' ');
                    }
                    write(arg, out);
                }
                out.push(')');
            }
        }
    }
    let mut body = String::new();
    let mut removed = 0usize;
    if parse(&text, &mut |node| {
        if mentions_data(node, &data_properties) {
            removed += 1;
        } else {
            write(node, &mut body);
            body.push('\n');
        }
    })
    .is_err()
    {
        return Ok(None);
    }
    if removed == 0 {
        return Ok(None);
    }
    let output = TempPath::new(".data-free-subset.ofn");
    let mut content = String::with_capacity(text.len());
    content.push_str(&text[..ontology_start]);
    content.push_str("Ontology(\n");
    content.push_str(&body);
    content.push_str(")\n");
    std::fs::write(output.path(), content)?;
    Ok(Some(output))
}

#[cfg(test)]
mod data_free_subset_tests {
    use super::data_free_subset;

    fn subset(text: &str) -> Option<String> {
        let input = super::TempPath::new(".data-free-input.ofn");
        std::fs::write(input.path(), text).unwrap();
        data_free_subset(input.path())
            .unwrap()
            .map(|output| std::fs::read_to_string(output.path()).unwrap())
    }

    #[test]
    fn data_axioms_are_removed_and_object_axioms_kept() {
        let _test_env = crate::test_env::write();
        let text = "Prefix(:=<http://f/>)\nPrefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n\
            Ontology(<http://f/o>\n\
            Declaration(Class(:A)) Declaration(Class(:B)) Declaration(DataProperty(:p))\n\
            SubClassOf(:A :B)\n\
            SubClassOf(:A DataSomeValuesFrom(:p xsd:string))\n\
            FunctionalDataProperty(:p)\n\
            DataPropertyRange(:p xsd:integer)\n\
            ClassAssertion(:A :a)\n\
            DataPropertyAssertion(:p :a \"1\"^^xsd:integer)\n\
            )\n";
        let out = subset(text).expect("data content is removed");
        assert!(out.starts_with("Prefix(:=<http://f/>)"));
        assert!(out.contains("SubClassOf(:A :B)"));
        assert!(out.contains("ClassAssertion(:A :a)"));
        assert!(out.contains("Declaration(Class(:A))"));
        for removed in ["DataSomeValuesFrom", "FunctionalDataProperty", "DataPropertyRange", "DataPropertyAssertion", "DataProperty(:p)"] {
            assert!(!out.contains(removed), "{removed} survived: {out}");
        }
    }

    #[test]
    fn data_free_input_has_no_subset() {
        let _test_env = crate::test_env::write();
        let text = "Prefix(:=<http://f/>)\nOntology(<http://f/o>\nDeclaration(Class(:A))\nSubClassOf(:A :A)\n)\n";
        assert!(subset(text).is_none());
    }
}
