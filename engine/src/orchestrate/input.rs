//! Standard OWL syntax input adapter.
//!
//! KM's trusted frontend consumes OWL functional syntax. Other concrete
//! syntaxes are parsed into Horned-OWL's structural model and serialized back
//! to functional syntax before clausification. This keeps one normalization,
//! profiling, routing, and reasoning path for every accepted syntax.

use std::collections::BTreeSet;
use std::fs::File;
use std::io::{BufRead, BufReader, Read};
use std::path::Path;

use horned_owl::io::ParserConfiguration;
use horned_owl::model::{
    AnnotatedComponent, Annotation, AnnotationSubject, AnnotationValue, AnonymousIndividual, Atom,
    Build, ClassExpression, Component, IArgument, Individual, IRI, Literal, RcAnnotatedComponent,
    RcStr, Variable,
};
use horned_owl::ontology::component_mapped::ComponentMappedOntology;
use horned_owl::ontology::set::SetOntology;
use horned_owl::visitor::immutable::{Visit, Walk};

use super::tmpfile::TempPath;
use super::OrchestrateError;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum InputFormat {
    Functional,
    OwlXml,
    RdfXml,
    Turtle,
}

impl InputFormat {
    pub fn parse(value: &str) -> Result<Self, OrchestrateError> {
        match value.to_ascii_lowercase().as_str() {
            "ofn" | "functional" | "functional-syntax" => Ok(Self::Functional),
            "owx" | "owlxml" | "owl-xml" => Ok(Self::OwlXml),
            "rdf" | "rdfxml" | "rdf-xml" | "xml" => Ok(Self::RdfXml),
            "ttl" | "turtle" => Ok(Self::Turtle),
            other => Err(OrchestrateError::OutOfFragment(format!(
                "unknown OWL input format '{other}'; expected auto, functional, owlxml, rdfxml, or turtle"
            ))),
        }
    }
}

pub struct PreparedInput<'a> {
    original: &'a Path,
    converted: Option<TempPath>,
    dropped_annotations: usize,
    source_format: InputFormat,
}

impl PreparedInput<'_> {
    /// The functional-syntax copy, when the input was converted or BOM-stripped.
    pub fn converted_path(&self) -> Option<&Path> {
        self.converted.as_ref().map(TempPath::path)
    }

    /// True when the original input syntax was OWL Functional Syntax (even if
    /// a leading UTF-8 BOM was stripped into a temporary copy).
    pub fn source_was_functional(&self) -> bool {
        self.source_format == InputFormat::Functional
    }

    pub fn path(&self) -> &Path {
        self.converted
            .as_ref()
            .map(TempPath::path)
            .unwrap_or(self.original)
    }

    /// Number of non-logical annotations omitted during external-syntax
    /// conversion under `--lenient` because they contained an invalid language
    /// tag or blank-node ID that cannot be safely serialized to OFN.
    pub fn dropped_annotations(&self) -> usize {
        self.dropped_annotations
    }
}

/// Scan past an optional UTF-8 BOM, leading whitespace, and any leading `#`
/// comment lines (up to 1 MiB) and return `(sample, saw_hash_comment)` where
/// `sample` holds up to 8 KiB starting at the first significant byte.
fn read_sniff_sample(path: &Path) -> Result<(String, bool), OrchestrateError> {
    const MAX_SCAN_BYTES: usize = 1024 * 1024;
    const SAMPLE_BYTES: usize = 8192;
    let mut reader = BufReader::new(File::open(path)?);
    let mut scanned = 0usize;
    let mut checked_bom = false;
    let mut saw_hash_comment = false;
    let mut in_comment = false;
    let mut sample: Vec<u8> = Vec::new();
    let mut started = false;

    while scanned < MAX_SCAN_BYTES && sample.len() < SAMPLE_BYTES {
        let chunk = reader.fill_buf()?;
        if chunk.is_empty() {
            break;
        }
        let mut idx = 0usize;
        if !checked_bom {
            checked_bom = true;
            if chunk.starts_with(&[0xEF, 0xBB, 0xBF]) {
                idx = 3;
            }
        }
        if started {
            let take = (chunk.len() - idx).min(SAMPLE_BYTES - sample.len());
            sample.extend_from_slice(&chunk[idx..idx + take]);
            let consumed = idx + take;
            reader.consume(consumed);
            scanned += consumed;
            continue;
        }
        while idx < chunk.len() && scanned + idx < MAX_SCAN_BYTES {
            let b = chunk[idx];
            if in_comment {
                idx += 1;
                if b == b'\n' || b == b'\r' {
                    in_comment = false;
                }
                continue;
            }
            if matches!(b, b' ' | b'\t' | b'\r' | b'\n') {
                idx += 1;
                continue;
            }
            if b == b'#' {
                saw_hash_comment = true;
                in_comment = true;
                idx += 1;
                continue;
            }
            started = true;
            let take = (chunk.len() - idx).min(SAMPLE_BYTES - sample.len());
            sample.extend_from_slice(&chunk[idx..idx + take]);
            idx += take;
            break;
        }
        reader.consume(idx);
        scanned += idx;
    }

    Ok((
        String::from_utf8_lossy(&sample).into_owned(),
        saw_hash_comment,
    ))
}

fn starts_with_turtle_directive(trimmed: &str) -> bool {
    if let Some(rest) = trimmed
        .strip_prefix("@prefix")
        .or_else(|| trimmed.strip_prefix("@base"))
    {
        return rest
            .as_bytes()
            .first()
            .is_none_or(|b| matches!(b, b' ' | b'\t' | b'\r' | b'\n' | b':' | b'<'));
    }
    let prefix_match = trimmed
        .get(..6)
        .is_some_and(|w| w.eq_ignore_ascii_case("prefix"))
        && trimmed
            .as_bytes()
            .get(6)
            .is_some_and(|b| matches!(b, b' ' | b'\t' | b'\r' | b'\n'));
    let base_match = trimmed
        .get(..4)
        .is_some_and(|w| w.eq_ignore_ascii_case("base"))
        && trimmed
            .as_bytes()
            .get(4)
            .is_some_and(|b| matches!(b, b' ' | b'\t' | b'\r' | b'\n'));
    prefix_match || base_match
}

fn looks_like_turtle_iri_start(trimmed: &str) -> bool {
    let Some(rest) = trimmed.strip_prefix('<') else {
        return false;
    };
    let Some(close) = rest.find('>') else {
        return false;
    };
    let inner = &rest[..close];
    !inner
        .bytes()
        .any(|b| matches!(b, b' ' | b'\t' | b'\r' | b'\n' | b'<'))
        && (inner.is_empty() || inner.contains([':', '/', '#']))
}

fn is_xml_qname(name: &[u8]) -> bool {
    let Some(&first) = name.first() else {
        return false;
    };
    if !(first.is_ascii_alphabetic() || first == b'_' || first >= 0x80) {
        return false;
    }
    let mut colons = 0usize;
    for &b in name {
        if b == b':' {
            colons += 1;
            if colons > 1 {
                return false;
            }
        } else if b.is_ascii_whitespace()
            || matches!(b, b'/' | b'#' | b'?' | b';' | b'@' | b'<' | b'>' | b'"' | b'\'')
        {
            return false;
        }
    }
    name.last() != Some(&b':')
}

pub(super) fn sniff(path: &Path) -> Result<InputFormat, OrchestrateError> {
    if let Ok(value) = std::env::var("KM_INPUT_FORMAT") {
        if !value.eq_ignore_ascii_case("auto") {
            return InputFormat::parse(&value);
        }
    }

    let (sample, saw_hash_comment) = read_sniff_sample(path)?;
    let trimmed = sample.as_str();

    if crate::frontend::sexpr::starts_with_keyword_call(trimmed, "Prefix")
        || crate::frontend::sexpr::starts_with_keyword_call(trimmed, "Ontology")
    {
        return Ok(InputFormat::Functional);
    }
    if starts_with_turtle_directive(trimmed) {
        return Ok(InputFormat::Turtle);
    }
    if trimmed.starts_with('<') {
        if saw_hash_comment {
            return Ok(InputFormat::Turtle);
        }
        if let Some(format) = sniff_xml_root(path)? {
            return Ok(format);
        }
        if trimmed.starts_with("<?xml") || trimmed.starts_with("<!") {
            return Ok(match path.extension().and_then(|s| s.to_str()) {
                Some("owx") => InputFormat::OwlXml,
                _ => InputFormat::RdfXml,
            });
        }
        if looks_like_turtle_iri_start(trimmed) {
            return Ok(InputFormat::Turtle);
        }
    }
    if trimmed.starts_with("_:") || trimmed.starts_with('[') {
        return Ok(InputFormat::Turtle);
    }

    match path
        .extension()
        .and_then(|s| s.to_str())
        .unwrap_or_default()
    {
        "ofn" | "func" => Ok(InputFormat::Functional),
        "owx" => Ok(InputFormat::OwlXml),
        "ttl" => Ok(InputFormat::Turtle),
        "rdf" | "owl" | "xml" => Ok(InputFormat::RdfXml),
        _ => Err(OrchestrateError::OutOfFragment(
            "cannot detect OWL syntax; use --format functional|owlxml|rdfxml|turtle".into(),
        )),
    }
}

const MAX_SNIFF_XML_BYTES: u64 = 4 * 1024 * 1024;

fn sniff_xml_root(path: &Path) -> Result<Option<InputFormat>, OrchestrateError> {
    let file = File::open(path)?;
    // Cap prolog sniffing so an adversarial multi-gigabyte DOCTYPE or comment
    // cannot exhaust memory before the format-specific reader runs its budgets.
    let mut reader = quick_xml::NsReader::from_reader(BufReader::new(file.take(MAX_SNIFF_XML_BYTES)));
    reader.config_mut().check_comments = true;
    let mut buf = Vec::new();
    let mut saw_xml_prolog = false;
    loop {
        buf.clear();
        match reader.read_resolved_event_into(&mut buf) {
            Ok((_, quick_xml::events::Event::Decl(_)))
            | Ok((_, quick_xml::events::Event::DocType(_)))
            | Ok((_, quick_xml::events::Event::Comment(_)))
            | Ok((_, quick_xml::events::Event::PI(_))) => {
                saw_xml_prolog = true;
            }
            Ok((ns, quick_xml::events::Event::Start(ref e)))
            | Ok((ns, quick_xml::events::Event::Empty(ref e))) => {
                let local = e.local_name();
                let ns_bytes = match ns {
                    quick_xml::name::ResolveResult::Bound(n) => Some(n.into_inner()),
                    _ => None,
                };
                if local.as_ref() == b"Ontology"
                    && ns_bytes == Some(b"http://www.w3.org/2002/07/owl#".as_slice())
                {
                    let has_rdf_about = e.attributes().flatten().any(|attr| {
                        let (ans, alocal) = reader.resolve_attribute(attr.key);
                        alocal.as_ref() == b"about"
                            && matches!(
                                ans,
                                quick_xml::name::ResolveResult::Bound(n)
                                    if n.into_inner() == b"http://www.w3.org/1999/02/22-rdf-syntax-ns#"
                            )
                    });
                    return Ok(Some(if has_rdf_about {
                        InputFormat::RdfXml
                    } else {
                        InputFormat::OwlXml
                    }));
                }
                if local.as_ref() == b"RDF"
                    && ns_bytes
                        == Some(b"http://www.w3.org/1999/02/22-rdf-syntax-ns#".as_slice())
                {
                    return Ok(Some(InputFormat::RdfXml));
                }
                let has_xmlns = e.attributes().flatten().any(|attr| {
                    let key = attr.key.as_ref();
                    key == b"xmlns" || key.starts_with(b"xmlns:")
                });
                if is_xml_qname(e.name().as_ref()) && (saw_xml_prolog || has_xmlns) {
                    return Ok(Some(InputFormat::RdfXml));
                }
                return Ok(None);
            }
            Ok((_, quick_xml::events::Event::Eof)) => return Ok(None),
            Ok(_) => continue,
            Err(_) => return Ok(None),
        }
    }
}

fn is_pn_chars_base(c: char) -> bool {
    c.is_ascii_alphabetic()
        || ('\u{00C0}'..='\u{00D6}').contains(&c)
        || ('\u{00D8}'..='\u{00F6}').contains(&c)
        || ('\u{00F8}'..='\u{02FF}').contains(&c)
        || ('\u{0370}'..='\u{037D}').contains(&c)
        || ('\u{037F}'..='\u{1FFF}').contains(&c)
        || ('\u{200C}'..='\u{200D}').contains(&c)
        || ('\u{2070}'..='\u{218F}').contains(&c)
        || ('\u{2C00}'..='\u{2FEF}').contains(&c)
        || ('\u{3001}'..='\u{D7FF}').contains(&c)
        || ('\u{F900}'..='\u{FDCF}').contains(&c)
        || ('\u{FDF0}'..='\u{FFFD}').contains(&c)
        || ('\u{10000}'..='\u{EFFFF}').contains(&c)
}

fn is_pn_chars_u(c: char) -> bool {
    is_pn_chars_base(c) || c == '_'
}

fn is_pn_chars(c: char) -> bool {
    is_pn_chars_u(c)
        || c == '-'
        || c.is_ascii_digit()
        || c == '\u{00B7}'
        || ('\u{0300}'..='\u{036F}').contains(&c)
        || ('\u{203F}'..='\u{2040}').contains(&c)
}

fn is_sparql_pn_local(local: &str) -> bool {
    let mut chars = local.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    if !(is_pn_chars_u(first) || first.is_ascii_digit()) {
        return false;
    }
    let mut last_was_dot = false;
    for c in chars {
        if c == '.' {
            last_was_dot = true;
        } else if is_pn_chars(c) {
            last_was_dot = false;
        } else {
            return false;
        }
    }
    !last_was_dot
}

fn has_ofn_strict_forbidden_iri_char(iri: &str) -> bool {
    iri.chars().any(|c| {
        c.is_control()
            || matches!(
                c,
                ' ' | '<' | '>' | '"' | '{' | '}' | '|' | '^' | '`' | '\\'
            )
    })
}

fn has_ofn_lenient_forbidden_iri_char(iri: &str) -> bool {
    // Inside `<...>` in OFN lenient mode, only `>` (which would close the IRI
    // token and allow syntax injection) and control characters (including CR/LF)
    // break single-line `<[^>]*>` tokenization. Spaces, `{`, `}`, `|`, `^`, `\`,
    // `` ` ``, `"`, and `<` serialize losslessly and match `.ofn` lenient mode.
    iri.chars().any(|c| c.is_control() || c == '>')
}

fn is_safe_iri_for_ofn(iri: &str, lenient: bool) -> bool {
    if iri.is_empty() {
        return false;
    }
    if lenient {
        // In lenient mode, refuse any IRI with `>` or control characters that
        // could break single-line `<...>` tokenization or inject syntax. Other
        // non-RFC3987 characters (spaces, `{`, `}`, `<`, `_:genid...`, etc.)
        // serialize losslessly as one `<...>` atom so downstream lenient
        // handling matches `.ofn` identically.
        !has_ofn_lenient_forbidden_iri_char(iri)
    } else {
        let bracketed = format!("<{iri}>");
        !has_ofn_strict_forbidden_iri_char(iri)
            && km_owl_functional_syntax::full_iri_valid(&bracketed)
    }
}

fn is_safe_lang_for_ofn(lang: &str) -> bool {
    !lang.is_empty()
        && lang.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-')
        && oxilangtag::LanguageTag::parse(lang).is_ok()
}

fn is_safe_anon_id_for_ofn(node_id: &str, lenient: bool) -> bool {
    let Some(local) = node_id.strip_prefix("_:") else {
        return false;
    };
    if local.is_empty() {
        return false;
    }
    if lenient {
        // Must serialize as a single unbroken OFN atom (no delimiters, spaces,
        // quotes, or control chars). `#` is allowed ONLY inside OWLAPI-style
        // URI blank nodes (`_:scheme:...#genid1`) where `:` appears before `#`,
        // matching `sexpr::Tokens::next` so `#` can never start a comment that
        // eats the rest of the line.
        let hash_ok = local
            .split_once('#')
            .is_none_or(|(before, _)| before.contains(':'));
        hash_ok
            && !node_id.chars().any(|c| {
                c.is_control()
                    || matches!(
                        c,
                        ' ' | '\t' | '\r' | '\n' | '(' | ')' | '<' | '>' | '"' | '=' | '^'
                    )
            })
    } else {
        is_sparql_pn_local(local)
    }
}

struct OfnLeafChecker<'a> {
    lenient: bool,
    seen_iris: &'a mut crate::fxhash::FxHashSet<RcStr>,
    bad_iri: Option<String>,
    bad_lang: Option<String>,
    bad_anons: Vec<RcStr>,
}

impl OfnLeafChecker<'_> {
    fn check_iri(&mut self, iri: &IRI<RcStr>) {
        if self.bad_iri.is_some() {
            return;
        }
        let s: &str = iri.as_ref();
        if self.seen_iris.contains(s) {
            return;
        }
        if is_safe_iri_for_ofn(s, self.lenient) {
            self.seen_iris.insert(iri.underlying());
        } else {
            self.bad_iri = Some(s.to_string());
        }
    }
}

impl Visit<RcStr> for OfnLeafChecker<'_> {
    fn visit_iri(&mut self, iri: &IRI<RcStr>) {
        self.check_iri(iri);
    }

    fn visit_variable(&mut self, v: &Variable<RcStr>) {
        self.check_iri(&v.0);
    }

    fn visit_literal(&mut self, lit: &Literal<RcStr>) {
        if self.bad_lang.is_none() {
            if let Literal::Language { lang, .. } = lit {
                if !is_safe_lang_for_ofn(lang) {
                    self.bad_lang = Some(lang.clone());
                }
            }
        }
    }

    fn visit_anonymous_individual(&mut self, anon: &AnonymousIndividual<RcStr>) {
        let id: &str = anon.as_ref();
        if !is_safe_anon_id_for_ofn(id, self.lenient) {
            self.bad_anons.push(anon.0.clone());
        }
    }
}

struct AnonCollector<'a> {
    anons: &'a mut crate::fxhash::FxHashSet<RcStr>,
}

impl Visit<RcStr> for AnonCollector<'_> {
    fn visit_anonymous_individual(&mut self, anon: &AnonymousIndividual<RcStr>) {
        self.anons.insert(anon.0.clone());
    }
}

fn check_component_leaves(
    component: &Component<RcStr>,
    lenient: bool,
    seen_iris: &mut crate::fxhash::FxHashSet<RcStr>,
) -> (Option<String>, Option<String>, Vec<RcStr>) {
    let mut walk = Walk::new(OfnLeafChecker {
        lenient,
        seen_iris,
        bad_iri: None,
        bad_lang: None,
        bad_anons: Vec::new(),
    });
    walk.component(component);
    let v = walk.into_visit();
    (v.bad_iri, v.bad_lang, v.bad_anons)
}

fn check_annotation_leaves(
    ann: &Annotation<RcStr>,
    lenient: bool,
    seen_iris: &mut crate::fxhash::FxHashSet<RcStr>,
) -> (Option<String>, Option<String>, Vec<RcStr>) {
    let mut walk = Walk::new(OfnLeafChecker {
        lenient,
        seen_iris,
        bad_iri: None,
        bad_lang: None,
        bad_anons: Vec::new(),
    });
    walk.annotation(ann);
    let v = walk.into_visit();
    (v.bad_iri, v.bad_lang, v.bad_anons)
}

fn is_pure_annotation_component(component: &Component<RcStr>) -> bool {
    matches!(
        component,
        Component::AnnotationAssertion(_)
            | Component::OntologyAnnotation(_)
            | Component::SubAnnotationPropertyOf(_)
            | Component::AnnotationPropertyDomain(_)
            | Component::AnnotationPropertyRange(_)
            | Component::DeclareAnnotationProperty(_)
    )
}

fn remap_anon(
    anon: &mut AnonymousIndividual<RcStr>,
    remap: &crate::fxhash::FxHashMap<RcStr, AnonymousIndividual<RcStr>>,
) {
    if let Some(replacement) = remap.get(&anon.0) {
        *anon = replacement.clone();
    }
}

fn remap_individual(
    ind: &mut Individual<RcStr>,
    remap: &crate::fxhash::FxHashMap<RcStr, AnonymousIndividual<RcStr>>,
) {
    match ind {
        Individual::Named(_) => {}
        Individual::Anonymous(anon) => remap_anon(anon, remap),
    }
}

fn remap_iargument(
    arg: &mut IArgument<RcStr>,
    remap: &crate::fxhash::FxHashMap<RcStr, AnonymousIndividual<RcStr>>,
) {
    match arg {
        IArgument::Individual(ind) => remap_individual(ind, remap),
        IArgument::Variable(_) => {}
    }
}

fn remap_class_expression(
    ce: &mut ClassExpression<RcStr>,
    remap: &crate::fxhash::FxHashMap<RcStr, AnonymousIndividual<RcStr>>,
) {
    match ce {
        ClassExpression::Class(_)
        | ClassExpression::ObjectHasSelf(_)
        | ClassExpression::DataSomeValuesFrom { .. }
        | ClassExpression::DataAllValuesFrom { .. }
        | ClassExpression::DataHasValue { .. }
        | ClassExpression::DataMinCardinality { .. }
        | ClassExpression::DataMaxCardinality { .. }
        | ClassExpression::DataExactCardinality { .. } => {}
        ClassExpression::ObjectIntersectionOf(ces) | ClassExpression::ObjectUnionOf(ces) => {
            for c in ces {
                remap_class_expression(c, remap);
            }
        }
        ClassExpression::ObjectComplementOf(inner)
        | ClassExpression::ObjectSomeValuesFrom { bce: inner, .. }
        | ClassExpression::ObjectAllValuesFrom { bce: inner, .. }
        | ClassExpression::ObjectMinCardinality { bce: inner, .. }
        | ClassExpression::ObjectMaxCardinality { bce: inner, .. }
        | ClassExpression::ObjectExactCardinality { bce: inner, .. } => {
            remap_class_expression(inner, remap);
        }
        ClassExpression::ObjectOneOf(inds) => {
            for ind in inds {
                remap_individual(ind, remap);
            }
        }
        ClassExpression::ObjectHasValue { i, .. } => remap_individual(i, remap),
    }
}

fn remap_atom(
    atom: &mut Atom<RcStr>,
    remap: &crate::fxhash::FxHashMap<RcStr, AnonymousIndividual<RcStr>>,
) {
    match atom {
        Atom::BuiltInAtom { .. }
        | Atom::DataPropertyAtom { .. }
        | Atom::DataRangeAtom { .. } => {}
        Atom::ClassAtom { pred, arg } => {
            remap_class_expression(pred, remap);
            remap_iargument(arg, remap);
        }
        Atom::ObjectPropertyAtom { args: (a, b), .. }
        | Atom::SameIndividualAtom(a, b)
        | Atom::DifferentIndividualsAtom(a, b) => {
            remap_iargument(a, remap);
            remap_iargument(b, remap);
        }
    }
}

fn remap_annotation(
    ann: &mut Annotation<RcStr>,
    remap: &crate::fxhash::FxHashMap<RcStr, AnonymousIndividual<RcStr>>,
) {
    match &mut ann.av {
        AnnotationValue::Literal(_) | AnnotationValue::IRI(_) => {}
        AnnotationValue::AnonymousIndividual(anon) => remap_anon(anon, remap),
    }
}

fn remap_component_anons(
    component: &mut Component<RcStr>,
    remap: &crate::fxhash::FxHashMap<RcStr, AnonymousIndividual<RcStr>>,
) {
    match component {
        Component::OntologyID(_)
        | Component::DocIRI(_)
        | Component::Import(_)
        | Component::DeclareClass(_)
        | Component::DeclareObjectProperty(_)
        | Component::DeclareAnnotationProperty(_)
        | Component::DeclareDataProperty(_)
        | Component::DeclareNamedIndividual(_)
        | Component::DeclareDatatype(_)
        | Component::SubObjectPropertyOf(_)
        | Component::EquivalentObjectProperties(_)
        | Component::DisjointObjectProperties(_)
        | Component::InverseObjectProperties(_)
        | Component::FunctionalObjectProperty(_)
        | Component::InverseFunctionalObjectProperty(_)
        | Component::ReflexiveObjectProperty(_)
        | Component::IrreflexiveObjectProperty(_)
        | Component::SymmetricObjectProperty(_)
        | Component::AsymmetricObjectProperty(_)
        | Component::TransitiveObjectProperty(_)
        | Component::SubDataPropertyOf(_)
        | Component::EquivalentDataProperties(_)
        | Component::DisjointDataProperties(_)
        | Component::DataPropertyRange(_)
        | Component::FunctionalDataProperty(_)
        | Component::DatatypeDefinition(_)
        | Component::SubAnnotationPropertyOf(_)
        | Component::AnnotationPropertyDomain(_)
        | Component::AnnotationPropertyRange(_) => {}
        Component::OntologyAnnotation(oa) => remap_annotation(&mut oa.0, remap),
        Component::SubClassOf(ax) => {
            remap_class_expression(&mut ax.sup, remap);
            remap_class_expression(&mut ax.sub, remap);
        }
        Component::EquivalentClasses(ax) => {
            for ce in &mut ax.0 {
                remap_class_expression(ce, remap);
            }
        }
        Component::DisjointClasses(ax) => {
            for ce in &mut ax.0 {
                remap_class_expression(ce, remap);
            }
        }
        Component::DisjointUnion(ax) => {
            for ce in &mut ax.1 {
                remap_class_expression(ce, remap);
            }
        }
        Component::ObjectPropertyDomain(ax) => remap_class_expression(&mut ax.ce, remap),
        Component::ObjectPropertyRange(ax) => remap_class_expression(&mut ax.ce, remap),
        Component::DataPropertyDomain(ax) => remap_class_expression(&mut ax.ce, remap),
        Component::HasKey(ax) => remap_class_expression(&mut ax.ce, remap),
        Component::SameIndividual(ax) => {
            for ind in &mut ax.0 {
                remap_individual(ind, remap);
            }
        }
        Component::DifferentIndividuals(ax) => {
            for ind in &mut ax.0 {
                remap_individual(ind, remap);
            }
        }
        Component::ClassAssertion(ax) => {
            remap_class_expression(&mut ax.ce, remap);
            remap_individual(&mut ax.i, remap);
        }
        Component::ObjectPropertyAssertion(ax) => {
            remap_individual(&mut ax.from, remap);
            remap_individual(&mut ax.to, remap);
        }
        Component::NegativeObjectPropertyAssertion(ax) => {
            remap_individual(&mut ax.from, remap);
            remap_individual(&mut ax.to, remap);
        }
        Component::DataPropertyAssertion(ax) => remap_individual(&mut ax.from, remap),
        Component::NegativeDataPropertyAssertion(ax) => remap_individual(&mut ax.from, remap),
        Component::AnnotationAssertion(ax) => {
            match &mut ax.subject {
                AnnotationSubject::IRI(_) => {}
                AnnotationSubject::AnonymousIndividual(anon) => remap_anon(anon, remap),
            }
            remap_annotation(&mut ax.ann, remap);
        }
        Component::Rule(rule) => {
            for atom in &mut rule.head {
                remap_atom(atom, remap);
            }
            for atom in &mut rule.body {
                remap_atom(atom, remap);
            }
        }
    }
}

/// Validate every `IRI`, `Variable`, `Literal::Language`, and
/// `AnonymousIndividual` before handing an ontology to Horned-OWL's functional
/// syntax writer so unescaped tokens can never inject OFN syntax.
///
/// - In strict mode, any invalid IRI, invalid BCP 47 language tag, or
///   non-SPARQL blank-node ID is refused immediately (`InvalidOntology`, never
///   written).
/// - In lenient mode:
///   - Invalid IRIs, language tags, or blank-node IDs in non-logical positions
///     (pure annotation components and axiom-level `Annotation`s) are dropped
///     before serialization so no OFN injection can occur and the file is not
///     rejected for bad annotation metadata.
///   - Unsafe non-empty blank-node IDs (`_:...`) in logical axioms are
///     deterministically alpha-renamed to collision-free SPARQL blank-node
///     labels (`_:km_bnode_00000001`, ...), preserving co-reference across all
///     logical axioms and linked annotations.
///   - Forbidden IRIs (`>` or control characters), invalid language tags, and
///     empty blank-node IDs in logical axioms are still refused immediately.
fn validate_and_sanitize_for_ofn(
    ontology: ComponentMappedOntology<RcStr, RcAnnotatedComponent>,
) -> Result<(ComponentMappedOntology<RcStr, RcAnnotatedComponent>, usize), OrchestrateError> {
    let lenient = crate::frontend::lenient::enabled();
    let mut seen_iris: crate::fxhash::FxHashSet<RcStr> = crate::fxhash::FxHashSet::default();
    let mut needs_sanitize = false;
    let mut logical_bad_anons: BTreeSet<RcStr> = BTreeSet::new();

    for ac in ontology.i().iter() {
        let is_pure_ann = is_pure_annotation_component(&ac.component);
        let (bad_iri, bad_lang, bad_anons) =
            check_component_leaves(&ac.component, lenient, &mut seen_iris);
        if is_pure_ann {
            if bad_iri.is_some() || bad_lang.is_some() || !bad_anons.is_empty() {
                if lenient {
                    needs_sanitize = true;
                } else if let Some(iri) = bad_iri {
                    return Err(OrchestrateError::InvalidOntology(format!(
                        "invalid OWL 2 DL input: IRI <{iri}> is not valid for OWL functional syntax"
                    )));
                } else if let Some(lang) = bad_lang {
                    return Err(OrchestrateError::InvalidOntology(format!(
                        "invalid OWL 2 DL input: malformed language tag @{lang}"
                    )));
                } else if let Some(anon) = bad_anons.into_iter().next() {
                    return Err(OrchestrateError::InvalidOntology(format!(
                        "invalid OWL 2 DL input: malformed anonymous individual nodeID `{anon}`"
                    )));
                }
            }
        } else {
            if let Some(iri) = bad_iri {
                return Err(OrchestrateError::InvalidOntology(format!(
                    "invalid OWL 2 DL input: IRI <{iri}> is not valid for OWL functional syntax"
                )));
            }
            if let Some(lang) = bad_lang {
                return Err(OrchestrateError::InvalidOntology(format!(
                    "invalid OWL 2 DL input: malformed language tag @{lang}"
                )));
            }
            for anon in bad_anons {
                let can_rename = lenient
                    && anon
                        .as_ref()
                        .strip_prefix("_:")
                        .is_some_and(|local| !local.is_empty());
                if can_rename {
                    logical_bad_anons.insert(anon);
                    needs_sanitize = true;
                } else {
                    return Err(OrchestrateError::InvalidOntology(format!(
                        "invalid OWL 2 DL input: malformed anonymous individual nodeID `{anon}`"
                    )));
                }
            }
        }
        for ann in &ac.ann {
            let (bad_iri, bad_lang, bad_anons) =
                check_annotation_leaves(ann, lenient, &mut seen_iris);
            if bad_iri.is_some() || bad_lang.is_some() || !bad_anons.is_empty() {
                if lenient {
                    needs_sanitize = true;
                } else if let Some(iri) = bad_iri {
                    return Err(OrchestrateError::InvalidOntology(format!(
                        "invalid OWL 2 DL input: IRI <{iri}> is not valid for OWL functional syntax"
                    )));
                } else if let Some(lang) = bad_lang {
                    return Err(OrchestrateError::InvalidOntology(format!(
                        "invalid OWL 2 DL input: malformed language tag @{lang}"
                    )));
                } else if let Some(anon) = bad_anons.into_iter().next() {
                    return Err(OrchestrateError::InvalidOntology(format!(
                        "invalid OWL 2 DL input: malformed anonymous individual nodeID `{anon}`"
                    )));
                }
            }
        }
    }

    if !needs_sanitize {
        return Ok((ontology, 0));
    }

    let mut anon_remap: crate::fxhash::FxHashMap<RcStr, AnonymousIndividual<RcStr>> =
        crate::fxhash::FxHashMap::default();
    if !logical_bad_anons.is_empty() {
        let mut existing_anons: crate::fxhash::FxHashSet<RcStr> =
            crate::fxhash::FxHashSet::default();
        {
            let mut walk = Walk::new(AnonCollector {
                anons: &mut existing_anons,
            });
            for ac in ontology.i().iter() {
                walk.component(&ac.component);
                for ann in &ac.ann {
                    walk.annotation(ann);
                }
            }
        }
        let build = Build::new_rc();
        let mut counter = 1usize;
        for old in logical_bad_anons {
            let fresh = loop {
                let candidate = format!("_:km_bnode_{counter:08}");
                counter += 1;
                if !existing_anons.contains(candidate.as_str()) {
                    break candidate;
                }
            };
            let fresh_ai = build.anon(fresh);
            existing_anons.insert(fresh_ai.0.clone());
            anon_remap.insert(old, fresh_ai);
        }
    }

    let mut dropped_annotations = 0usize;
    let mut cleaned = Vec::new();
    for mut ac in ontology.into_iter() {
        let is_pure_ann = is_pure_annotation_component(&ac.component);
        if is_pure_ann {
            let (bad_iri, bad_lang, bad_anons) =
                check_component_leaves(&ac.component, lenient, &mut seen_iris);
            if bad_iri.is_some()
                || bad_lang.is_some()
                || bad_anons.iter().any(|a| !anon_remap.contains_key(a))
            {
                dropped_annotations += 1;
                continue;
            }
            if !anon_remap.is_empty() {
                remap_component_anons(&mut ac.component, &anon_remap);
            }
        } else if !anon_remap.is_empty() {
            remap_component_anons(&mut ac.component, &anon_remap);
        }
        let mut kept_ann = BTreeSet::new();
        for mut ann in ac.ann {
            let (bad_iri, bad_lang, bad_anons) =
                check_annotation_leaves(&ann, lenient, &mut seen_iris);
            if bad_iri.is_some()
                || bad_lang.is_some()
                || bad_anons.iter().any(|a| !anon_remap.contains_key(a))
            {
                dropped_annotations += 1;
            } else {
                if !anon_remap.is_empty() {
                    remap_annotation(&mut ann, &anon_remap);
                }
                kept_ann.insert(ann);
            }
        }
        cleaned.push(AnnotatedComponent {
            component: ac.component,
            ann: kept_ann,
        });
    }
    let rebuilt: ComponentMappedOntology<RcStr, RcAnnotatedComponent> =
        cleaned.into_iter().collect();
    Ok((rebuilt, dropped_annotations))
}

fn write_functional(
    ontology: ComponentMappedOntology<RcStr, RcAnnotatedComponent>,
    mapping: Option<&horned_owl::curie::PrefixMapping>,
) -> Result<(TempPath, usize), OrchestrateError> {
    let (ontology, dropped_annotations) = validate_and_sanitize_for_ofn(ontology)?;
    let output = TempPath::new(".input.ofn");
    let file = File::create(output.path())?;
    horned_owl::io::ofn::writer::write(file, &ontology, mapping)
        .map_err(|error| OrchestrateError::OutOfFragment(format!("OWL serialization: {error}")))?;
    Ok((output, dropped_annotations))
}

fn prepare_with_format(
    path: &Path,
    format: InputFormat,
) -> Result<PreparedInput<'_>, OrchestrateError> {
    if format == InputFormat::Functional {
        let mut file = File::open(path)?;
        let mut bom = [0u8; 3];
        let n = file.read(&mut bom)?;
        if n == 3 && bom == [0xEF, 0xBB, 0xBF] {
            let output = TempPath::new(".input.ofn");
            let mut dst = File::create(output.path())?;
            std::io::copy(&mut file, &mut dst)?;
            return Ok(PreparedInput {
                original: path,
                converted: Some(output),
                dropped_annotations: 0,
                source_format: format,
            });
        }
        return Ok(PreparedInput {
            original: path,
            converted: None,
            dropped_annotations: 0,
            source_format: format,
        });
    }

    let file = File::open(path)?;
    let mut reader = BufReader::new(file);
    let (converted, dropped_annotations) = match format {
        InputFormat::OwlXml => {
            let (ontology, prefixes): (SetOntology<RcStr>, _) =
                horned_owl::io::owx::reader::read(&mut reader, ParserConfiguration::default())
                    .map_err(|error| {
                        OrchestrateError::OutOfFragment(format!("OWL/XML parse: {error}"))
                    })?;
            let mapped: ComponentMappedOntology<RcStr, RcAnnotatedComponent> = ontology.into();
            // Write full IRIs. The reader's mapping has the ontology IRI as its
            // default prefix, and the writer would abbreviate every IRI under
            // it to a relative form such as `/A`, which is not functional
            // syntax (issue #6).
            let _ = prefixes;
            write_functional(mapped, None)?
        }
        InputFormat::RdfXml | InputFormat::Turtle => {
            if format == InputFormat::Turtle && reader.fill_buf()?.starts_with(&[0xEF, 0xBB, 0xBF])
            {
                reader.consume(3);
            }
            let rdf_format = match format {
                InputFormat::RdfXml => oxrdfio::RdfFormat::RdfXml,
                InputFormat::Turtle => oxrdfio::RdfFormat::Turtle,
                _ => unreachable!(),
            };
            let config = ParserConfiguration {
                rdf: horned_owl::io::RDFParserConfiguration {
                    lax: false,
                    format: Some(rdf_format),
                },
                ..ParserConfiguration::default()
            };
            let (ontology, incomplete) = horned_owl::io::rdf::reader::read(&mut reader, config)
                .map_err(|error| {
                    OrchestrateError::OutOfFragment(format!("OWL/RDF parse: {error}"))
                })?;
            if !incomplete.is_complete() {
                if std::env::var_os("KM_RDF_DEBUG").is_some() {
                    eprintln!("KM_RDF_DEBUG remaining: {incomplete:?}");
                }
                return Err(OrchestrateError::OutOfFragment(format!(
                    "OWL/RDF mapping was incomplete: {} simple triples, {} blank-node triples, {} lists, {} class expressions, {} property expressions, {} data ranges, {} atoms, {} annotations remained",
                    incomplete.simple.len(),
                    incomplete.bnode.len(),
                    incomplete.bnode_seq.len(),
                    incomplete.class_expression.len(),
                    incomplete.object_property_expression.len(),
                    incomplete.data_range.len(),
                    incomplete.atom.len(),
                    incomplete.ann_map.len(),
                )));
            }
            let mapped: ComponentMappedOntology<RcStr, RcAnnotatedComponent> = ontology.into();
            write_functional(mapped, None)?
        }
        InputFormat::Functional => unreachable!(),
    };

    Ok(PreparedInput {
        original: path,
        converted: Some(converted),
        dropped_annotations,
        source_format: format,
    })
}

/// The part of a Functional-Syntax input before its `Ontology` keyword (its
/// `Prefix` declarations), or an empty string for any other syntax, whose
/// conversion writes full IRIs. Used for `--iris full` output
/// (`output_names`). Reads the file only up to that keyword.
pub fn functional_prefix_head(path: &Path) -> Result<String, OrchestrateError> {
    if sniff(path)? != InputFormat::Functional {
        return Ok(String::new());
    }
    let mut reader = BufReader::new(File::open(path)?);
    let mut head: Vec<u8> = Vec::new();
    loop {
        let chunk = reader.fill_buf()?;
        if chunk.is_empty() {
            break;
        }
        let taken = chunk.len();
        head.extend_from_slice(chunk);
        reader.consume(taken);
        let text = String::from_utf8_lossy(&head);
        let stripped = text.trim_start_matches('\u{feff}');
        if let Some(at) = ontology_keyword(stripped) {
            return Ok(stripped[..at].to_string());
        }
    }
    Ok(String::from_utf8_lossy(&head)
        .trim_start_matches('\u{feff}')
        .to_string())
}

/// Byte offset of the first `Ontology(` token outside IRIs, literals, and comments.
fn ontology_keyword(text: &str) -> Option<usize> {
    let base = text.as_ptr() as usize;
    let mut toks = crate::frontend::sexpr::tokens(text).peekable();
    while let Some(tok) = toks.next() {
        if tok == "Ontology" && toks.peek() == Some(&"(") {
            return Some(tok.as_ptr() as usize - base);
        }
    }
    None
}

pub fn prepare(path: &Path) -> Result<PreparedInput<'_>, OrchestrateError> {
    prepare_with_format(path, sniff(path)?)
}

/// Internal reasoning paths may receive a registered generated OFN document.
/// Its format is established by the producer, independently of whether source
/// re-validation is enabled. Public input format selection remains in prepare.
pub(crate) fn prepare_for_reasoning(path: &Path) -> Result<PreparedInput<'_>, OrchestrateError> {
    if super::is_registered_functional_rewrite(path) {
        prepare_with_format(path, InputFormat::Functional)
    } else {
        prepare(path)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn convert(source: &str, suffix: &str, format: &str) -> crate::frontend::FrontendResult {
        let path = TempPath::new(suffix);
        std::fs::write(path.path(), source).unwrap();
        let prepared =
            prepare_with_format(path.path(), InputFormat::parse(format).unwrap()).unwrap();
        let functional = std::fs::read_to_string(prepared.path()).unwrap();
        crate::frontend::ofn_to_clauses(&functional).unwrap()
    }

    #[test]
    fn registered_functional_input_keeps_format_when_validation_bypass_is_disabled() {
        let _test_env = crate::test_env::write();
        const CHILD: &str = "KM_TEST_REGISTERED_FUNCTIONAL_INPUT_CHILD";
        if std::env::var_os(CHILD).is_some() {
            let source = "Ontology(Declaration(Class(<urn:A>)) Declaration(Class(<urn:B>)) SubClassOf(<urn:A> <urn:B>))";
            crate::frontend::conformance::check_user_source(source).unwrap();
            let file = TempPath::new("-registered-functional.ofn");
            std::fs::write(file.path(), source).unwrap();
            let _registered = super::super::TrustedRewrite::register(file.path());
            assert!(super::super::is_registered_functional_rewrite(file.path()));
            assert_eq!(super::super::is_trusted_rewrite(file.path()),
                std::env::var_os("KM_NO_TRUSTED_REWRITES").is_none());
            let prepared = prepare_for_reasoning(file.path()).unwrap();
            assert_eq!(prepared.path(), file.path());
            assert_eq!(std::fs::read_to_string(prepared.path()).unwrap(), source);
            // Public format selection remains user-configured even for a
            // generated-looking OFN path; do not feed that deliberately wrong
            // syntax into the upstream RDF reader's unchecked error path.
            let configured = std::env::var("KM_INPUT_FORMAT").unwrap();
            assert_eq!(sniff(file.path()).unwrap(), InputFormat::parse(&configured).unwrap());
            let external_source = match configured.as_str() {
                "rdfxml" => r#"<rdf:RDF xmlns:rdf="http://www.w3.org/1999/02/22-rdf-syntax-ns#" xmlns:rdfs="http://www.w3.org/2000/01/rdf-schema#" xmlns:owl="http://www.w3.org/2002/07/owl#"><owl:Class rdf:about="urn:A"><rdfs:subClassOf rdf:resource="urn:B"/></owl:Class><owl:Class rdf:about="urn:B"/></rdf:RDF>"#,
                "turtle" => "@prefix owl: <http://www.w3.org/2002/07/owl#> . @prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> . <urn:A> a owl:Class ; rdfs:subClassOf <urn:B> . <urn:B> a owl:Class .",
                other => panic!("unexpected child format {other}"),
            };
            let external = TempPath::new("-public-external-format.ofn");
            std::fs::write(external.path(), external_source).unwrap();
            let converted = prepare(external.path()).unwrap();
            assert_ne!(converted.path(), external.path());
            let functional = std::fs::read_to_string(converted.path()).unwrap();
            assert!(functional.contains("Ontology("));
            crate::frontend::ofn_to_clauses(&functional).unwrap();
            return;
        }
        for format in ["rdfxml", "turtle"] {
            for no_trust in [false, true] {
                let mut command = std::process::Command::new(std::env::current_exe().unwrap());
                command.args(["--exact", "orchestrate::input::tests::registered_functional_input_keeps_format_when_validation_bypass_is_disabled", "--nocapture", "--test-threads=1"]);
                for (key, _) in std::env::vars_os() {
                    if key.to_string_lossy().starts_with("KM_") { command.env_remove(key); }
                }
                command.env(CHILD, "1").env("KM_INPUT_FORMAT", format);
                if no_trust { command.env("KM_NO_TRUSTED_REWRITES", "1"); }
                let output = command.output().unwrap();
                assert!(output.status.success(), "{format}, no_trust={no_trust}: {} {}",
                    String::from_utf8_lossy(&output.stdout), String::from_utf8_lossy(&output.stderr));
                assert!(String::from_utf8_lossy(&output.stdout).contains("1 passed"),
                    "child exact filter must execute its test, not pass zero tests");
            }
        }
    }

    #[test]
    fn format_aliases_are_explicit() {
        let _test_env = crate::test_env::write();
        assert_eq!(InputFormat::parse("ofn").unwrap(), InputFormat::Functional);
        assert_eq!(InputFormat::parse("OWL-XML").unwrap(), InputFormat::OwlXml);
        assert_eq!(InputFormat::parse("rdfxml").unwrap(), InputFormat::RdfXml);
        assert_eq!(InputFormat::parse("ttl").unwrap(), InputFormat::Turtle);
        assert!(InputFormat::parse("manchester").is_err());
    }

    /// Issue #6: entity IRIs and a version IRI under the ontology IRI stay
    /// absolute, with and without `versionIRI`.
    #[test]
    fn owlxml_iris_under_the_ontology_iri_stay_absolute() {
        let _test_env = crate::test_env::write();
        for version in [" versionIRI=\"http://example.org/onto/2.0.0\"", ""] {
            let owlxml = format!(
                r#"<?xml version="1.0"?>
<Ontology xmlns="http://www.w3.org/2002/07/owl#"
 ontologyIRI="http://example.org/onto"{version}>
 <Declaration><Class IRI="http://example.org/onto/A"/></Declaration>
 <Declaration><Class IRI="http://example.org/onto/B"/></Declaration>
 <SubClassOf>
  <Class IRI="http://example.org/onto/A"/>
  <Class IRI="http://example.org/onto/B"/>
 </SubClassOf>
</Ontology>"#
            );
            let result = convert(&owlxml, ".owx", "owlxml");
            for full in ["http://example.org/onto/A", "http://example.org/onto/B"] {
                assert!(
                    result.iri_map.iter().any(|(_, iri)| iri == full),
                    "{full} missing from {:?}",
                    result.iri_map
                );
            }
            assert!(result.iri_map.iter().all(|(_, iri)| !iri.starts_with('/')));
        }
    }

    #[test]
    fn owlxml_rdfxml_and_turtle_share_the_functional_frontend() {
        let _test_env = crate::test_env::write();
        let owlxml = r#"<?xml version="1.0"?>
<Ontology xmlns="http://www.w3.org/2002/07/owl#"
 ontologyIRI="http://example.org/test">
 <Declaration><Class IRI="http://example.org/A"/></Declaration>
 <Declaration><Class IRI="http://example.org/B"/></Declaration>
 <SubClassOf>
  <Class IRI="http://example.org/A"/>
  <Class IRI="http://example.org/B"/>
 </SubClassOf>
</Ontology>"#;
        let rdfxml = r#"<?xml version="1.0"?>
<rdf:RDF xmlns:rdf="http://www.w3.org/1999/02/22-rdf-syntax-ns#"
 xmlns:rdfs="http://www.w3.org/2000/01/rdf-schema#"
 xmlns:owl="http://www.w3.org/2002/07/owl#">
 <owl:Ontology rdf:about="http://example.org/test"/>
 <owl:Class rdf:about="http://example.org/A">
  <rdfs:subClassOf rdf:resource="http://example.org/B"/>
 </owl:Class>
 <owl:Class rdf:about="http://example.org/B"/>
</rdf:RDF>"#;
        let turtle = r#"@prefix ex: <http://example.org/> .
@prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
ex:test a owl:Ontology .
ex:A a owl:Class ; rdfs:subClassOf ex:B .
ex:B a owl:Class .
"#;

        for result in [
            convert(owlxml, ".owx", "owlxml"),
            convert(rdfxml, ".rdf", "rdfxml"),
            convert(turtle, ".ttl", "turtle"),
        ] {
            let a = result
                .iri_map
                .iter()
                .find_map(|(short, full)| (full == "http://example.org/A").then_some(short))
                .unwrap();
            let b = result
                .iri_map
                .iter()
                .find_map(|(short, full)| (full == "http://example.org/B").then_some(short))
                .unwrap();
            assert!(result.named.contains(a));
            assert!(result.named.contains(b));
            assert!(result.clauses.iter().any(|clause| {
                use crate::json_io::JAtom;
                matches!(
                    (clause.body.as_slice(), clause.head.as_slice()),
                    (
                        [JAtom::Concept { concept: body, .. }],
                        [JAtom::Concept { concept: head, .. }]
                    ) if body == a && head == b
                )
            }));
        }
    }

    /// A24-6: OWL/XML `IRI="..."` attributes hold full (or xml:base-relative)
    /// IRIs per W3C OWL 2 XML Section 2.1 and must never be CURIE-expanded via
    /// `<Prefix>` declarations; only `abbreviatedIRI="..."` expands prefixes.
    #[test]
    fn owlxml_iri_attr_is_never_prefix_expanded() {
        let _test_env = crate::test_env::write();
        let owx = r##"<?xml version="1.0"?>
<Ontology xmlns="http://www.w3.org/2002/07/owl#"
     xml:base="http://ex.org/w27"
     ontologyIRI="http://ex.org/w27">
    <Prefix name="" IRI="http://ex.org/w27#"/>
    <Prefix name="owl" IRI="http://www.w3.org/2002/07/owl#"/>
    <Prefix name="tag" IRI="http://ex.org/w27#"/>
    <Declaration><Class IRI="http://ex.org/w27#P"/></Declaration>
    <Declaration><Class IRI="tag:P"/></Declaration>
    <Declaration><Class IRI="owl:Thing"/></Declaration>
    <Declaration><Class IRI="#Rel"/></Declaration>
    <Declaration><Class abbreviatedIRI="tag:Q"/></Declaration>
    <SubClassOf><Class IRI="tag:P"/><Class abbreviatedIRI="owl:Nothing"/></SubClassOf>
</Ontology>"##;
        let result = convert(owx, ".owx", "owlxml");
        let fulls: std::collections::BTreeSet<&str> =
            result.iri_map.values().map(String::as_str).collect();
        for expected in [
            "http://ex.org/w27#P",
            "tag:P",
            "owl:Thing",
            "http://ex.org/w27#Rel",
            "http://ex.org/w27#Q",
        ] {
            assert!(fulls.contains(expected), "missing {expected} in {fulls:?}");
        }
    }

    #[test]
    fn owlxml_unescapes_standard_entities_and_honours_child_xml_base() {
        let _test_env = crate::test_env::write();
        // D5a + D5b + D5d + D9a/D9b combined check (predefined entities & numeric char-refs,
        // nested xml:base, and self-closing / empty <IRI>).
        let owx = r##"<?xml version="1.0"?>
<Ontology xmlns="http://www.w3.org/2002/07/owl#"
     xml:base="http://ex.org/base1"
     ontologyIRI="http://ex.org/base1">
  <Prefix name="p" IRI="http://ex.org/d05b?a=1&amp;b="/>
  <Declaration><Class IRI="http://ex.org/d05a#a&amp;b"/></Declaration>
  <Declaration><Class IRI="http://ex.org/d05a#a&#38;b"/></Declaration>
  <Declaration><Class IRI="http://ex.org/d05a#a&#x26;b"/></Declaration>
  <Declaration><Class abbreviatedIRI="p:C"/></Declaration>
  <Declaration xml:base="http://ex.org/base2"><Class IRI="#Child"/></Declaration>
  <Declaration xml:base="sub/"><Class xml:base="inner/" IRI="Leaf"/></Declaration>
  <Declaration><Class IRI="#BackToBase1"/></Declaration>
  <AnnotationAssertion>
    <AnnotationProperty abbreviatedIRI="rdfs:seeAlso"/>
    <IRI xml:base="http://ex.org/d09a#A"/>
    <IRI xml:base="http://ex.org/d09b#B"></IRI>
  </AnnotationAssertion>
</Ontology>"##;
        let result = convert(owx, ".owx", "owlxml");
        let fulls: std::collections::BTreeSet<&str> =
            result.iri_map.values().map(String::as_str).collect();
        for expected in [
            "http://ex.org/d05a#a&b",
            "http://ex.org/d05b?a=1&b=C",
            "http://ex.org/base2#Child",
            "http://ex.org/sub/inner/Leaf",
            "http://ex.org/base1#BackToBase1",
        ] {
            assert!(fulls.contains(expected), "missing {expected} in {fulls:?}");
        }
        assert!(
            !fulls.iter().any(|s| s.contains("&amp;") || s.contains("&#38;")),
            "raw XML entity leaked into IRI: {fulls:?}"
        );
    }

    #[test]
    fn owlxml_expands_internal_dtd_entities_and_refuses_undefined_external_recursive_and_malformed_charrefs() {
        let _test_env = crate::test_env::write();
        // Internal general DTD entity (R8: XML 1.0 §4.4-4.6) expands cleanly.
        let valid_internal = r##"<?xml version="1.0"?>
<!DOCTYPE Ontology [
  <!ENTITY obo "http://purl.obolibrary.org/obo/">
]>
<Ontology xmlns="http://www.w3.org/2002/07/owl#" ontologyIRI="http://ex.org/u">
  <Declaration><Class IRI="&obo;GO_0001"/></Declaration>
</Ontology>"##;
        let result = convert(valid_internal, ".owx", "owlxml");
        assert!(
            result
                .iri_map
                .values()
                .any(|iri| iri == "http://purl.obolibrary.org/obo/GO_0001"),
            "expected expanded &obo; IRI in {:?}",
            result.iri_map
        );

        let cases = [
            // Undefined general entity in attribute
            r##"<?xml version="1.0"?>
<Ontology xmlns="http://www.w3.org/2002/07/owl#" ontologyIRI="http://ex.org/u">
  <Declaration><Class IRI="&missing;A"/></Declaration>
</Ontology>"##,
            // External entity referenced in attribute
            r##"<?xml version="1.0"?>
<!DOCTYPE Ontology [
  <!ENTITY ext SYSTEM "http://example.invalid/ext.ent">
]>
<Ontology xmlns="http://www.w3.org/2002/07/owl#" ontologyIRI="http://ex.org/u">
  <Declaration><Class IRI="&ext;A"/></Declaration>
</Ontology>"##,
            // Recursive internal general entities
            r##"<?xml version="1.0"?>
<!DOCTYPE Ontology [
  <!ENTITY a "&b;">
  <!ENTITY b "&a;">
]>
<Ontology xmlns="http://www.w3.org/2002/07/owl#" ontologyIRI="http://ex.org/u">
  <Declaration><Class IRI="http://ex.org/u#&a;"/></Declaration>
</Ontology>"##,
            // Parameter entity reference in DOCTYPE internal subset
            r##"<?xml version="1.0"?>
<!DOCTYPE Ontology [
  <!ENTITY % pe "<!ENTITY foo 'http://ex.org/'>">
  %pe;
]>
<Ontology xmlns="http://www.w3.org/2002/07/owl#" ontologyIRI="http://ex.org/u">
  <Declaration><Class IRI="&foo;A"/></Declaration>
</Ontology>"##,
            // Malformed XML 1.0 §4.1 char-refs (D7a) and illegal XML 1.0 §2.2 control chars (D7b)
            r##"<?xml version="1.0"?>
<Ontology xmlns="http://www.w3.org/2002/07/owl#" ontologyIRI="http://ex.org/u">
  <Declaration><Class IRI="http://ex.org/u#&#X41;"/></Declaration>
</Ontology>"##,
            r##"<?xml version="1.0"?>
<Ontology xmlns="http://www.w3.org/2002/07/owl#" ontologyIRI="http://ex.org/u">
  <Declaration><Class IRI="http://ex.org/u#&#+66;"/></Declaration>
</Ontology>"##,
            r##"<?xml version="1.0"?>
<Ontology xmlns="http://www.w3.org/2002/07/owl#" ontologyIRI="http://ex.org/u">
  <AnnotationAssertion>
    <AnnotationProperty IRI="http://www.w3.org/2000/01/rdf-schema#label"/>
    <IRI>http://ex.org/u#A</IRI>
    <Literal>a&#1;b</Literal>
  </AnnotationAssertion>
</Ontology>"##,
        ];
        for (i, src) in cases.iter().enumerate() {
            let path = TempPath::new(".owx");
            std::fs::write(path.path(), src).unwrap();
            let err = prepare_with_format(path.path(), InputFormat::OwlXml)
                .err()
                .unwrap_or_else(|| panic!("case {i} must be refused cleanly"));
            let msg = err.to_string();
            assert!(
                msg.contains("entity")
                    || msg.contains("ENTITY")
                    || msg.contains("character"),
                "case {i} error should name the entity/charref problem: {msg}"
            );
        }
    }

    #[test]
    fn owlxml_blocks_iri_lang_and_nodeid_ofn_injection() {
        let _test_env = crate::test_env::write();
        let iri_inj = r##"<?xml version="1.0"?>
<Ontology xmlns="http://www.w3.org/2002/07/owl#" ontologyIRI="http://ex.org/d01a">
  <Declaration><Class IRI="http://ex.org/d01a#A"/></Declaration>
  <Declaration><Class IRI="http://ex.org/d01a#B"/></Declaration>
  <AnnotationAssertion>
    <AnnotationProperty IRI="http://ex.org/d01a#p&gt; &lt;http://ex.org/d01a#A&gt; &quot;x&quot;) SubClassOf(&lt;http://ex.org/d01a#A&gt; &lt;http://ex.org/d01a#B&gt;) AnnotationAssertion(&lt;http://ex.org/d01a#p"/>
    <IRI>http://ex.org/d01a#A</IRI>
    <Literal>note</Literal>
  </AnnotationAssertion>
</Ontology>"##;
        let lang_inj = r##"<?xml version="1.0"?>
<Ontology xmlns="http://www.w3.org/2002/07/owl#" ontologyIRI="http://ex.org/d01c">
  <Declaration><Class IRI="http://ex.org/d01c#A"/></Declaration>
  <Declaration><Class IRI="http://ex.org/d01c#B"/></Declaration>
  <AnnotationAssertion>
    <AnnotationProperty IRI="http://www.w3.org/2000/01/rdf-schema#label"/>
    <IRI>http://ex.org/d01c#A</IRI>
    <Literal xml:lang="en) SubClassOf(&lt;http://ex.org/d01c#A&gt; &lt;http://ex.org/d01c#B&gt;) AnnotationAssertion(&lt;http://www.w3.org/2000/01/rdf-schema#label&gt; &lt;http://ex.org/d01c#A&gt; &quot;y&quot;@en">hi</Literal>
  </AnnotationAssertion>
</Ontology>"##;
        let node_inj = r##"<?xml version="1.0"?>
<Ontology xmlns="http://www.w3.org/2002/07/owl#" ontologyIRI="http://ex.org/d01n">
  <Declaration><Class IRI="http://ex.org/d01n#A"/></Declaration>
  <Declaration><Class IRI="http://ex.org/d01n#B"/></Declaration>
  <AnnotationAssertion>
    <AnnotationProperty IRI="http://www.w3.org/2000/01/rdf-schema#label"/>
    <AnonymousIndividual nodeID="_:a _:b) SubClassOf(owl:Thing owl:Nothing) AnnotationAssertion(rdfs:label _:c"/>
    <Literal>hi</Literal>
  </AnnotationAssertion>
</Ontology>"##;
        let iri_inj_logical = r##"<?xml version="1.0"?>
<Ontology xmlns="http://www.w3.org/2002/07/owl#" ontologyIRI="http://ex.org/d01l">
  <Declaration><Class IRI="http://ex.org/d01l#A"/></Declaration>
  <SubClassOf>
    <Class IRI="http://ex.org/d01l#A&gt; &lt;http://ex.org/d01l#B"/>
    <Class IRI="http://ex.org/d01l#A"/>
  </SubClassOf>
</Ontology>"##;
        for (label, src) in [
            ("iri", iri_inj),
            ("iri_logical", iri_inj_logical),
            ("lang", lang_inj),
            ("node", node_inj),
        ] {
            let path = TempPath::new(".owx");
            std::fs::write(path.path(), src).unwrap();
            let err = prepare_with_format(path.path(), InputFormat::OwlXml)
                .err()
                .unwrap_or_else(|| panic!("strict {label} injection must be refused"));
            assert_eq!(err.exit_code(), 2, "strict {label} exit code: {err}");
        }
        // In lenient mode, forbidden IRI injection in a logical axiom is still
        // refused, while invalid IRI/lang/nodeID inside non-logical annotations
        // is dropped before OFN serialization with zero injected syntax.
        let _len = crate::test_env::EnvVar::set("KM_LENIENT", "1");
        let path_iri_logical = TempPath::new(".owx");
        std::fs::write(path_iri_logical.path(), iri_inj_logical).unwrap();
        let err_logical = prepare_with_format(path_iri_logical.path(), InputFormat::OwlXml)
            .err()
            .expect("lenient logical IRI injection must be refused");
        assert_eq!(err_logical.exit_code(), 2, "lenient logical IRI exit code: {err_logical}");

        for (label, src) in [("iri", iri_inj), ("lang", lang_inj), ("node", node_inj)] {
            let path = TempPath::new(".owx");
            std::fs::write(path.path(), src).unwrap();
            let prep = prepare_with_format(path.path(), InputFormat::OwlXml)
                .unwrap_or_else(|e| panic!("lenient {label}: {e}"));
            assert_eq!(prep.dropped_annotations(), 1, "lenient {label} should drop bad annotation");
            let ofn = std::fs::read_to_string(prep.path()).unwrap();
            assert!(!ofn.contains("SubClassOf"), "lenient {label} leaked SubClassOf into OFN: {ofn}");
        }
    }

    #[test]
    fn owlxml_lenient_renames_unsafe_logical_nodeid_and_preserves_coreference() {
        let _test_env = crate::test_env::write();
        let src = r##"<?xml version="1.0"?>
<Ontology xmlns="http://www.w3.org/2002/07/owl#" ontologyIRI="http://ex.org/r4">
  <Declaration><Class IRI="http://ex.org/r4#A"/></Declaration>
  <Declaration><Class IRI="http://ex.org/r4#B"/></Declaration>
  <ClassAssertion>
    <Class IRI="http://ex.org/r4#A"/>
    <AnonymousIndividual nodeID="a#b"/>
  </ClassAssertion>
  <ClassAssertion>
    <Class IRI="http://ex.org/r4#B"/>
    <AnonymousIndividual nodeID="a#b"/>
  </ClassAssertion>
</Ontology>"##;
        let path = TempPath::new(".owx");
        std::fs::write(path.path(), src).unwrap();
        let err = prepare_with_format(path.path(), InputFormat::OwlXml)
            .err()
            .expect("strict mode must refuse non-SPARQL nodeID");
        assert_eq!(err.exit_code(), 2, "strict nodeID exit code: {err}");

        let _len = crate::test_env::EnvVar::set("KM_LENIENT", "1");
        let prep = prepare_with_format(path.path(), InputFormat::OwlXml)
            .expect("lenient mode must rename unsafe logical nodeID");
        assert_eq!(prep.dropped_annotations(), 0);
        let ofn = std::fs::read_to_string(prep.path()).unwrap();
        assert!(!ofn.contains("a#b"), "raw unsafe nodeID leaked into OFN: {ofn}");
        assert_eq!(
            ofn.matches("_:km_bnode_00000001").count(),
            2,
            "co-reference across both logical axioms must be preserved: {ofn}"
        );
    }

    #[test]
    fn xml_sniffer_handles_comments_custom_rdf_prefix_and_malformed_rdf_without_panic() {
        let _test_env = crate::test_env::write();
        let owx_comment = r##"<?xml version="1.0"?>
<!-- This OWL/XML ontology is not rdf:RDF -->
<Ontology xmlns="http://www.w3.org/2002/07/owl#" ontologyIRI="http://ex.org/d11a">
  <Declaration><Class IRI="http://ex.org/d11a#A"/></Declaration>
</Ontology>"##;
        let p1 = TempPath::new(".owx");
        std::fs::write(p1.path(), owx_comment).unwrap();
        assert_eq!(sniff(p1.path()).unwrap(), InputFormat::OwlXml);

        let rdf_custom = r##"<?xml version="1.0"?>
<r:RDF xmlns:r="http://www.w3.org/1999/02/22-rdf-syntax-ns#"
       xmlns:owl="http://www.w3.org/2002/07/owl#">
  <owl:Ontology r:about="http://ex.org/d11b"/>
</r:RDF>"##;
        let p2 = TempPath::new(".rdf");
        std::fs::write(p2.path(), rdf_custom).unwrap();
        assert_eq!(sniff(p2.path()).unwrap(), InputFormat::RdfXml);

        // Feeding OWL/XML explicitly to the RDF/XML reader must return Err, never panic.
        let err = prepare_with_format(p1.path(), InputFormat::RdfXml).err().unwrap();
        assert_eq!(err.exit_code(), 3, "malformed RDF must return exit code 3: {err}");
    }

    #[test]
    fn owlxml_lenient_allows_delimiter_safe_schemeless_iris() {
        let _test_env = crate::test_env::write();
        let src = r##"<?xml version="1.0"?>
<Ontology xmlns="http://www.w3.org/2002/07/owl#" ontologyIRI="http://ex.org/genid">
  <Declaration><Class IRI="http://ex.org/genid#A"/></Declaration>
  <Declaration><DataProperty IRI="_:genid-nodeid-1"/></Declaration>
  <AnnotationPropertyDomain>
    <AnnotationProperty IRI="http://www.w3.org/2000/01/rdf-schema#comment"/>
    <IRI>_:genid12140</IRI>
  </AnnotationPropertyDomain>
</Ontology>"##;
        let path = TempPath::new(".owx");
        std::fs::write(path.path(), src).unwrap();
        let err = prepare_with_format(path.path(), InputFormat::OwlXml)
            .err()
            .expect("strict mode must refuse schemeless IRI");
        assert_eq!(err.exit_code(), 2, "strict schemeless IRI exit code: {err}");

        let _len = crate::test_env::EnvVar::set("KM_LENIENT", "1");
        let prep = prepare_with_format(path.path(), InputFormat::OwlXml)
            .expect("lenient mode must serialize delimiter-safe schemeless IRIs cleanly");
        let ofn = std::fs::read_to_string(prep.path()).unwrap();
        assert!(ofn.contains("<_:genid-nodeid-1>"), "expected serialized IRI in {ofn}");
        assert!(ofn.contains("<_:genid12140>"), "expected serialized IRI in {ofn}");
    }
}
