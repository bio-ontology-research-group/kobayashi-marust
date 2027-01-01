use curie::PrefixMapping;
use quick_xml::name::ResolveResult;
use quick_xml::name::ResolveResult::Bound;

use crate::error::*;
use crate::io::ParserConfiguration;
use crate::io::xml_dtd::{
    XmlGuardReader, expand_xml_value_linear, is_xml_ncname_bytes, is_xml_qname_bytes, is_xml_space,
};
use crate::model::*;
use crate::vocab::Facet;
use crate::vocab::Namespace::*;
use crate::vocab::OWL;
use crate::vocab::OWL2Datatype;

use std::borrow::Cow;
use std::collections::BTreeSet;
use std::io::BufRead;

use quick_xml::NsReader;
use quick_xml::events::BytesEnd;
use quick_xml::events::BytesStart;
use quick_xml::events::Event;

#[derive(Clone, Copy, PartialEq, Eq)]
enum NsKind {
    Owl,
    ForeignBound,
    Unbound,
}

#[inline]
fn may_have_xml_base(e: &BytesStart<'_>) -> bool {
    let raw = e.attributes_raw();
    raw.len() >= 11 && raw.windows(8).any(|w| w == b"xml:base")
}

struct Read<'a, A: ForIRI, R>
where
    R: BufRead,
{
    build: &'a Build<A>,
    mapping: PrefixMapping,
    depth: usize,
    base_stack: Vec<(usize, oxiri::Iri<String>)>,
    empty_base: Option<oxiri::Iri<String>>,
    last_was_empty: bool,
    reader: NsReader<XmlGuardReader<R>>,
}

impl<'a, A: ForIRI, R: BufRead> Read<'a, A, R> {
    #[inline]
    fn stack_base(&self) -> Option<&oxiri::Iri<String>> {
        self.base_stack.last().map(|(_, b)| b)
    }

    #[inline]
    fn current_base(&self) -> Option<&oxiri::Iri<String>> {
        self.empty_base.as_ref().or_else(|| self.stack_base())
    }

    fn set_current_base(&mut self, base: oxiri::Iri<String>) {
        if self.last_was_empty {
            self.empty_base = Some(base);
        } else if let Some((d, top)) = self.base_stack.last_mut() {
            if *d == self.depth {
                *top = base;
            } else {
                self.base_stack.push((self.depth, base));
            }
        } else {
            self.base_stack.push((self.depth, base));
        }
    }

    #[inline]
    fn expand_text<'b>(&self, raw: &'b str) -> Result<Cow<'b, str>, HornedError> {
        let pos = self.reader.buffer_position();
        expand_xml_value_linear(raw, false, self.reader.get_ref().entities(), pos)
    }

    #[inline]
    fn expand_attr<'b>(&self, raw: &'b str) -> Result<Cow<'b, str>, HornedError> {
        let pos = self.reader.buffer_position();
        expand_xml_value_linear(raw, true, self.reader.get_ref().entities(), pos)
    }

    fn get_attr_value_cow<'b>(
        &self,
        event: &'b BytesStart<'b>,
        attr_key: &[u8],
    ) -> Result<Option<Cow<'b, str>>, HornedError> {
        let Some(raw_bytes) = get_attr_value_bytes(event, attr_key)? else {
            return Ok(None);
        };
        match raw_bytes {
            Cow::Borrowed(slice) => {
                let s = std::str::from_utf8(slice).map_err(|_| {
                    invalid!("Invalid UTF-8 in XML attribute at {}", self.reader.buffer_position())
                })?;
                self.expand_attr(s).map(Some)
            }
            Cow::Owned(vec) => {
                let s = String::from_utf8(vec).map_err(|_| {
                    invalid!("Invalid UTF-8 in XML attribute at {}", self.reader.buffer_position())
                })?;
                match self.expand_attr(&s)? {
                    Cow::Borrowed(_) => Ok(Some(Cow::Owned(s))),
                    Cow::Owned(expanded) => Ok(Some(Cow::Owned(expanded))),
                }
            }
        }
    }

    fn get_attr_value_str(
        &self,
        event: &BytesStart,
        attr_key: &[u8],
    ) -> Result<Option<String>, HornedError> {
        Ok(self.get_attr_value_cow(event, attr_key)?.map(Cow::into_owned))
    }

    fn resolve_xml_base(&self, raw_base: &str) -> Result<oxiri::Iri<String>, HornedError> {
        if let Ok(abs) = oxiri::Iri::parse(raw_base.to_string()) {
            return Ok(abs);
        }
        if let Some(parent) = self.stack_base() {
            if let Ok(resolved) = parent.resolve(raw_base) {
                return Ok(resolved);
            }
        }
        Err(invalid!(
            "Invalid or unresolvable xml:base `{raw_base}` at {}",
            self.reader.buffer_position()
        ))
    }

    fn handle_event_state(&mut self, ev: &Event<'_>) -> Result<(), HornedError> {
        // XmlGuardReader has already validated UTF-8, XML 1.0 Chars, EOL
        // normalization, XMLDecl position/syntax, DOCTYPE plain-string policy,
        // comments (`--`), PI targets, `]]>` in content, and `<` in attributes.
        match ev {
            Event::Start(e) => {
                self.depth += 1;
                if may_have_xml_base(e) {
                    if let Some(raw_base) = self.get_attr_value_cow(e, b"xml:base")? {
                        if !raw_base.is_empty() {
                            let resolved = self.resolve_xml_base(&raw_base)?;
                            self.base_stack.push((self.depth, resolved));
                        }
                    }
                }
            }
            Event::Empty(e) => {
                self.last_was_empty = true;
                if may_have_xml_base(e) {
                    if let Some(raw_base) = self.get_attr_value_cow(e, b"xml:base")? {
                        if !raw_base.is_empty() {
                            self.empty_base = Some(self.resolve_xml_base(&raw_base)?);
                        }
                    }
                }
            }
            Event::End(_) => {
                if self
                    .base_stack
                    .last()
                    .is_some_and(|(d, _)| *d == self.depth)
                {
                    self.base_stack.pop();
                }
                self.depth = self.depth.saturating_sub(1);
            }
            _ => {}
        }
        Ok(())
    }

    fn check_ignored_container_event(
        &mut self,
        ev: &Event<'_>,
        allow_prolog: bool,
        allow_child_end: bool,
    ) -> Result<(), HornedError> {
        match ev {
            Event::Text(t) => {
                // XmlGuardReader already validated UTF-8, XML 1.0 Chars, EOLs, and `]]>`.
                if !t.as_ref().iter().all(|&b| is_xml_space(b)) {
                    return Err(invalid!(
                        "Unexpected character data or entity reference outside literal/IRI element at {}",
                        self.reader.buffer_position()
                    ));
                }
                Ok(())
            }
            Event::Comment(_) | Event::PI(_) => Ok(()),
            Event::End(_) if allow_child_end => Ok(()),
            Event::Decl(_) | Event::DocType(_) if allow_prolog => Ok(()),
            Event::Start(e) | Event::Empty(e) => {
                Err(error_unexpected_tag(e.local_name().as_ref(), self))
            }
            Event::End(e) => Err(error_unexpected_end_tag(e.local_name().as_ref(), self)),
            Event::CData(_) => Err(invalid!(
                "Unexpected CDATA section outside literal/IRI element at {}",
                self.reader.buffer_position()
            )),
            Event::Decl(_) | Event::DocType(_) => Err(invalid!(
                "Unexpected XML declaration or DOCTYPE inside ontology at {}",
                self.reader.buffer_position()
            )),
            Event::Eof => Err(error_eof(self)),
        }
    }

    fn read_resolved_event_kind_into<'b>(
        &mut self,
        buf: &'b mut Vec<u8>,
    ) -> Result<(NsKind, Event<'b>), HornedError> {
        self.empty_base = None;
        self.last_was_empty = false;
        let (kind, ev) = {
            let (ns, ev) = self.reader.read_resolved_event_into(buf)?;
            let (raw_kind, amp_ns) = match ns {
                Bound(ns) if ns.as_ref() == OWL.as_bytes() => (NsKind::Owl, None),
                Bound(ns) => {
                    let amp = ns.as_ref().contains(&b'&').then(|| ns.as_ref().to_vec());
                    (NsKind::ForeignBound, amp)
                }
                ResolveResult::Unbound => (NsKind::Unbound, None),
                ResolveResult::Unknown(_) => {
                    return Err(invalid!(
                        "Unbound XML namespace prefix at {}",
                        self.reader.buffer_position()
                    ));
                }
            };
            let kind = if let Some(bytes) = amp_ns {
                if std::str::from_utf8(&bytes)
                    .ok()
                    .and_then(|s| self.expand_attr(s).ok())
                    .is_some_and(|exp| exp.as_bytes() == OWL.as_bytes())
                {
                    NsKind::Owl
                } else {
                    raw_kind
                }
            } else {
                raw_kind
            };
            (kind, ev)
        };
        self.handle_event_state(&ev)?;
        Ok((kind, ev))
    }

    fn read_owl_event_into<'b>(
        &mut self,
        buf: &'b mut Vec<u8>,
    ) -> Result<(bool, Event<'b>), HornedError> {
        let (kind, ev) = self.read_resolved_event_kind_into(buf)?;
        Ok((kind == NsKind::Owl, ev))
    }

    fn validate_foreign_attrs(&self, e: &BytesStart<'_>) -> Result<(), HornedError> {
        const XML_NS: &[u8] = b"http://www.w3.org/XML/1998/namespace";
        const XMLNS_NS: &[u8] = b"http://www.w3.org/2000/xmlns/";
        let elem_name = e.name();
        if !is_xml_qname_bytes(elem_name.as_ref()) {
            return Err(invalid!(
                "Invalid XML QName `{}` on extension element at {}",
                String::from_utf8_lossy(elem_name.as_ref()),
                self.reader.buffer_position()
            ));
        }
        if elem_name.as_ref().starts_with(b"xmlns:") {
            return Err(invalid!(
                "Reserved `xmlns` prefix used on extension element at {}",
                self.reader.buffer_position()
            ));
        }
        let mut seen_expanded: BTreeSet<(Option<Vec<u8>>, Vec<u8>)> = BTreeSet::new();
        for attr_res in e.attributes() {
            let attr = attr_res.map_err(|err| {
                invalid!(
                    "Invalid XML attribute in extension element at {}: {err}",
                    self.reader.buffer_position()
                )
            })?;
            let raw = std::str::from_utf8(attr.value.as_ref()).map_err(|_| {
                invalid!(
                    "Invalid UTF-8 in extension attribute at {}",
                    self.reader.buffer_position()
                )
            })?;
            let expanded = self.expand_attr(raw)?;
            let key = attr.key.as_ref();
            if key == b"xmlns" {
                if expanded.as_bytes() == XML_NS || expanded.as_bytes() == XMLNS_NS {
                    return Err(invalid!(
                        "Illegal default XML namespace binding `{expanded}` on extension element at {}",
                        self.reader.buffer_position()
                    ));
                }
                continue;
            }
            if let Some(prefix) = key.strip_prefix(b"xmlns:") {
                if !is_xml_ncname_bytes(prefix) || prefix == b"xmlns" {
                    return Err(invalid!(
                        "Invalid XML namespace prefix declaration `{}` on extension element at {}",
                        String::from_utf8_lossy(key),
                        self.reader.buffer_position()
                    ));
                }
                if expanded.is_empty() {
                    return Err(invalid!(
                        "Empty XML namespace binding for prefix `{}` on extension element at {}",
                        String::from_utf8_lossy(prefix),
                        self.reader.buffer_position()
                    ));
                }
                let ok_reserved = if prefix == b"xml" {
                    expanded.as_bytes() == XML_NS
                } else {
                    expanded.as_bytes() != XML_NS && expanded.as_bytes() != XMLNS_NS
                };
                if !ok_reserved {
                    return Err(invalid!(
                        "Illegal XML namespace binding `{}`=`{expanded}` on extension element at {}",
                        String::from_utf8_lossy(key),
                        self.reader.buffer_position()
                    ));
                }
                continue;
            }
            if !is_xml_qname_bytes(key) {
                return Err(invalid!(
                    "Invalid XML QName `{}` on extension attribute at {}",
                    String::from_utf8_lossy(key),
                    self.reader.buffer_position()
                ));
            }
            if key.contains(&b':') {
                let (ans, alocal) = self.reader.resolve_attribute(attr.key);
                let ns_bytes = match ans {
                    Bound(ns) => ns.as_ref().to_vec(),
                    ResolveResult::Unbound | ResolveResult::Unknown(_) => {
                        return Err(invalid!(
                            "Unbound XML namespace prefix on extension attribute `{}` at {}",
                            String::from_utf8_lossy(key),
                            self.reader.buffer_position()
                        ));
                    }
                };
                if !seen_expanded.insert((Some(ns_bytes), alocal.as_ref().to_vec())) {
                    return Err(invalid!(
                        "Duplicate expanded attribute `{}` on extension element at {}",
                        String::from_utf8_lossy(key),
                        self.reader.buffer_position()
                    ));
                }
            } else {
                seen_expanded.insert((None, key.to_vec()));
            }
        }
        Ok(())
    }

    fn skip_foreign_subtree(&mut self) -> Result<(), HornedError> {
        let mut depth = 1usize;
        let mut buf = Vec::new();
        while depth > 0 {
            let (kind, ev) = self.read_resolved_event_kind_into(&mut buf)?;
            match ev {
                Event::Start(ref e) => {
                    if kind == NsKind::Owl {
                        return Err(invalid!(
                            "OWL namespace element `{}` nested inside foreign extension element at {}",
                            String::from_utf8_lossy(e.local_name().as_ref()),
                            self.reader.buffer_position()
                        ));
                    }
                    self.validate_foreign_attrs(e)?;
                    depth += 1;
                }
                Event::Empty(ref e) => {
                    if kind == NsKind::Owl {
                        return Err(invalid!(
                            "OWL namespace element `{}` nested inside foreign extension element at {}",
                            String::from_utf8_lossy(e.local_name().as_ref()),
                            self.reader.buffer_position()
                        ));
                    }
                    self.validate_foreign_attrs(e)?;
                }
                Event::Text(ref t) => {
                    let raw = std::str::from_utf8(t.as_ref()).map_err(|_| {
                        invalid!(
                            "Invalid UTF-8 in extension text at {}",
                            self.reader.buffer_position()
                        )
                    })?;
                    let _ = self.expand_text(raw)?;
                }
                Event::End(_) => depth -= 1,
                Event::Eof => return Err(error_eof(self)),
                _ => {}
            }
        }
        Ok(())
    }

    fn read_raw_event_into<'b>(
        &mut self,
        buf: &'b mut Vec<u8>,
    ) -> Result<Event<'b>, HornedError> {
        self.empty_base = None;
        self.last_was_empty = false;
        let ev = self.reader.read_event_into(buf)?;
        self.handle_event_state(&ev)?;
        Ok(ev)
    }
}


pub fn read<A: ForIRI, O: MutableOntology<A> + Default, R: BufRead>(
    bufread: &mut R,
    _config: ParserConfiguration,
) -> Result<(O, PrefixMapping), HornedError> {
    let b = Build::new();
    read_with_build(bufread, &b)
}

pub fn read_with_build<A: ForIRI, O: MutableOntology<A> + Default, R: BufRead>(
    bufread: R,
    build: &Build<A>,
) -> Result<(O, PrefixMapping), HornedError> {
    let mut reader: NsReader<XmlGuardReader<R>> =
        NsReader::from_reader(XmlGuardReader::new(bufread));
    reader.config_mut().check_comments = true;
    let mut ont: O = Default::default();
    let mapping = PrefixMapping::default();
    let mut buf = Vec::new();

    let mut r = Read {
        reader,
        build,
        mapping,
        depth: 0,
        base_stack: Vec::new(),
        empty_base: None,
        last_was_empty: false,
    };

    let mut seen_ontology = false;
    loop {
        match r.read_resolved_event_kind_into(&mut buf)? {
            (NsKind::Owl, Event::Start(ref e)) | (NsKind::Owl, Event::Empty(ref e)) => {
                match e.local_name().as_ref() {
                    b"Ontology" => {
                        if seen_ontology {
                            return Err(error_unexpected_tag(b"Ontology", &mut r));
                        }
                        seen_ontology = true;
                        let ont_iri_attr = r.get_attr_value_str(e, b"ontologyIRI")?;
                        if r.current_base().is_none() {
                            if let Some(ref s) = ont_iri_attr {
                                if let Ok(parsed) = oxiri::Iri::parse(s.clone()) {
                                    r.set_current_base(parsed);
                                }
                            }
                        }
                        if let Some(ref s) = ont_iri_attr {
                            let resolved = resolve_full_iri(&r, Cow::Borrowed(s.as_str()));
                            r.mapping.set_default(&resolved);
                        }

                        ont.insert(OntologyID {
                            iri: get_full_iri_value_for(&mut r, e, b"ontologyIRI")?,
                            viri: get_full_iri_value_for(&mut r, e, b"versionIRI")?,
                        });
                        if r.last_was_empty {
                            break;
                        }
                    }
                    b"Prefix" => {
                        if !seen_ontology {
                            return Err(error_unexpected_tag(b"Prefix", &mut r));
                        }
                        let iri = r.get_attr_value_str(e, b"IRI")?;
                        let prefix = r.get_attr_value_str(e, b"name")?;
                        match (prefix, iri) {
                            (Some(p), Some(i)) => {
                                let resolved = resolve_full_iri(&r, Cow::Owned(i));
                                let _ = r.mapping.add_prefix(&p, resolved.as_ref());
                                if p.is_empty() {
                                    r.mapping.set_default(resolved.as_ref());
                                }
                            }
                            (None, _) => {
                                return Err(error_missing_attribute("IRI", &mut r));
                            }
                            (Some(_), None) => {
                                return Err(error_missing_attribute("name", &mut r));
                            }
                        }
                    }
                    b"Import" => {
                        if !seen_ontology {
                            return Err(error_unexpected_tag(b"Import", &mut r));
                        }
                        ont.insert(Import(IRI::from_xml(&mut r, b"Import")?));
                    }
                    _ => {
                        if !seen_ontology {
                            return Err(error_unexpected_tag(e.local_name().as_ref(), &mut r));
                        }
                        let aa = AnnotatedComponent::from_start(&mut r, e)?;
                        ont.insert(aa);
                    }
                }
            }
            // Foreign-namespace extension elements are allowed directly under
            // `<Ontology>` (a04 / A24); unknown OWL-namespace elements, unbound
            // prefixes, and nested elements inside axioms/literals remain refused.
            (NsKind::ForeignBound, Event::Empty(ref e)) if seen_ontology => {
                r.validate_foreign_attrs(e)?;
            }
            (NsKind::ForeignBound, Event::Start(ref e)) if seen_ontology => {
                r.validate_foreign_attrs(e)?;
                r.skip_foreign_subtree()?;
            }
            (NsKind::Owl, Event::End(ref e)) if e.local_name().as_ref() == b"Ontology" => {
                break;
            }
            (_, Event::Eof) => {
                return Err(error_eof(&r));
            }
            (_, ref ev) => {
                r.check_ignored_container_event(ev, !seen_ontology, seen_ontology)?;
            }
        }
    }
    // Drain trailing epilog: only whitespace, comments, and PIs are legal after `</Ontology>`.
    loop {
        match r.read_owl_event_into(&mut buf)? {
            (_, Event::Eof) => break,
            (_, ref ev) => r.check_ignored_container_event(ev, false, false)?,
        }
    }
    Ok((ont, r.mapping))
}

fn has_iri_scheme(s: &str) -> bool {
    let Some((scheme, _)) = s.split_once(':') else {
        return false;
    };
    let bytes = scheme.as_bytes();
    bytes.first().is_some_and(u8::is_ascii_alphabetic)
        && bytes
            .iter()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'+' | b'-' | b'.'))
}

/// Resolve a full or relative IRI from an `IRI`, `ontologyIRI`, `versionIRI`,
/// `datatypeIRI` attribute or `<IRI>` / `<Import>` element (W3C OWL 2 XML
/// Section 2.1). Full IRIs (such as `tag:P` or `owl:Thing`) have a scheme and
/// are kept verbatim; they are NEVER expanded against `<Prefix>` declarations.
/// Relative IRI references (such as `#C`, `/MAMO_0000003`, `Thing`, `.owl#X`)
/// are resolved against the in-scope `xml:base` (or `ontologyIRI` if `xml:base`
/// is absent) via OWLAPI/Protégé concatenation (`OWLXMLPH.getIRI`:
/// `String.valueOf(getBase()) + name`), matching HermiT/JFact/Konclude on real
/// Protégé-authored OWL/XML files.
fn resolve_full_iri_with_base<'a>(
    base: Option<&oxiri::Iri<String>>,
    val: Cow<'a, str>,
) -> Cow<'a, str> {
    if val.starts_with("_:") || has_iri_scheme(val.as_ref()) || oxiri::Iri::parse(val.as_ref()).is_ok() {
        return val;
    }
    if let Some(base) = base {
        let base_str = base.as_str();
        // Fragment-only (`#X`) and query-only (`?q`) references replace any
        // existing `#...` (or `?...?#...`) suffix on `xml:base` per RFC 3986
        // §5.2 so `xml:base="http://ex.org/a#"` + `IRI="#B"` never emits an
        // illegal double-hash `##B`. Bare relative paths (`Thing`, `/MAMO_...`)
        // use OWLAPI concatenation (`base + val`) for Protégé compatibility.
        let prefix = if val.starts_with('#') {
            base_str.split('#').next().unwrap_or(base_str)
        } else if val.starts_with('?') {
            base_str.split(['?', '#']).next().unwrap_or(base_str)
        } else {
            base_str
        };
        return Cow::Owned(format!("{prefix}{}", val.as_ref()));
    }
    val
}

fn resolve_full_iri<'a, A: ForIRI, R: BufRead>(
    r: &Read<A, R>,
    val: Cow<'a, str>,
) -> Cow<'a, str> {
    resolve_full_iri_with_base(r.current_base(), val)
}

/// Expand an `abbreviatedIRI` attribute or `<AbbreviatedIRI>` element strictly
/// via declared `<Prefix>` mappings (falling back to the four predefined OWL 2
/// standard prefixes `owl:`, `rdf:`, `rdfs:`, `xsd:`).
fn expand_abbreviated_iri<'a, A: ForIRI, R: BufRead>(
    r: &Read<A, R>,
    val: Cow<'a, str>,
) -> Result<Cow<'a, str>, HornedError> {
    if let Ok(expanded) = r.mapping.expand_curie_string(&val) {
        return Ok(Cow::Owned(expanded));
    }
    if let Some((prefix, local)) = val.split_once(':') {
        let standard_base = match prefix {
            "owl" => Some("http://www.w3.org/2002/07/owl#"),
            "rdf" => Some("http://www.w3.org/1999/02/22-rdf-syntax-ns#"),
            "rdfs" => Some("http://www.w3.org/2000/01/rdf-schema#"),
            "xsd" => Some("http://www.w3.org/2001/XMLSchema#"),
            _ => None,
        };
        if let Some(base) = standard_base {
            return Ok(Cow::Owned(format!("{base}{local}")));
        }
    }
    Err(invalid!(
        "Unknown prefix in abbreviatedIRI `{val}` at {}",
        r.reader.buffer_position()
    ))
}

/// Returns, if present, the byte slice corresponding to the value of the given attribute within opening tag.
///
/// ## Errors
///
/// Errors are generated by `quick-xml` and as such they are converted into a `ParserError`.
fn get_attr_value_bytes<'a>(
    event: &'a BytesStart,
    attr_key: &[u8],
) -> Result<Option<Cow<'a, [u8]>>, HornedError> {
    event
        .try_get_attribute(attr_key)
        .map_err(|err| HornedError::ParserError(Box::new(err), Location::Unknown))
        .map(|opt_attr| opt_attr.map(|attr| attr.value))
}

/// Returns, if present, the IRI for the given opening tag.
fn get_iri_value<A: ForIRI, R: BufRead>(
    r: &mut Read<A, R>,
    event: &BytesStart,
) -> Result<Option<IRI<A>>, HornedError> {
    let iri = get_full_iri_value_for(r, event, b"IRI")?;
    if iri.is_none() {
        get_abbreviated_iri_value_for(r, event, b"abbreviatedIRI")
    } else {
        Ok(iri)
    }
}

/// Returns, if present, the full/relative IRI included in the given attribute.
fn get_full_iri_value_for<A: ForIRI, R: BufRead>(
    r: &mut Read<A, R>,
    event: &BytesStart,
    iri_attr: &[u8],
) -> Result<Option<IRI<A>>, HornedError> {
    let Some(st) = r.get_attr_value_cow(event, iri_attr)? else {
        return Ok(None);
    };
    let x = resolve_full_iri(r, st);
    Ok(Some(r.build.iri(x)))
}

/// Returns, if present, the abbreviated IRI included in the given attribute,
/// expanded via declared `<Prefix>` mappings.
fn get_abbreviated_iri_value_for<A: ForIRI, R: BufRead>(
    r: &mut Read<A, R>,
    event: &BytesStart,
    iri_attr: &[u8],
) -> Result<Option<IRI<A>>, HornedError> {
    match r.get_attr_value_cow(event, iri_attr)? {
        Some(st) => {
            let x = expand_abbreviated_iri(r, st)?;
            Ok(Some(r.build.iri(x)))
        }
        None => Ok(None),
    }
}

fn decode_tag<A: ForIRI, R: BufRead>(
    tag: &[u8],
    r: &mut Read<A, R>,
) -> Result<String, HornedError> {
    Ok(r.reader.decoder().decode(tag)?.to_string())
}

fn error_missing_end_tag<A: ForIRI, R: BufRead>(
    tag: &[u8],
    r: &mut Read<A, R>,
    pos: u64,
) -> HornedError {
    match decode_tag(tag, r) {
        Ok(tag) => invalid! {"Missing End Tag: expected {tag} after {pos}"},
        Err(e) => e,
    }
}

fn error_missing_attribute<A: ForIRI, AT: Into<String>, R: BufRead>(
    attribute: AT,
    r: &mut Read<A, R>,
) -> HornedError {
    let attribute = attribute.into();
    let pos = r.reader.buffer_position();
    invalid! {
        "Missing Attribute: expected {attribute} at {pos}"
    }
}

fn error_eof<A: ForIRI, R: BufRead>(r: &Read<A, R>) -> HornedError {
    invalid! {
        "Unexpected EoF at {}", r.reader.buffer_position()
    }
}

fn error_unexpected_tag<A: ForIRI, R: BufRead>(tag: &[u8], r: &mut Read<A, R>) -> HornedError {
    match decode_tag(tag, r) {
        Ok(tag) => invalid! {
            "Unexpected tag: found {tag} at {}", r.reader.buffer_position()
        },
        Err(e) => e,
    }
}

fn error_unexpected_end_tag<A: ForIRI, R: BufRead>(tag: &[u8], r: &mut Read<A, R>) -> HornedError {
    match decode_tag(tag, r) {
        Ok(tag) => invalid! {
            "Unexpected end tag: expected {tag} at {}", r.reader.buffer_position()
        },
        Err(e) => e,
    }
}

fn error_unknown_entity<A: ForIRI, AA: Into<String>, R: BufRead>(
    kind: AA,
    found: &[u8],
    r: &mut Read<A, R>,
) -> HornedError {
    match decode_tag(found, r) {
        Ok(found) => invalid! {
            "Unknown Entity: expected kind of {}, found {found} at {}",
            kind.into(),
            r.reader.buffer_position()
        },
        Err(e) => e,
    }
}

fn error_missing_element<A: ForIRI, R: BufRead>(tag: &[u8], r: &mut Read<A, R>) -> HornedError {
    match decode_tag(tag, r) {
        Ok(tag) => invalid! {
            "Missing Element: expected {tag} at {}",
                r.reader.buffer_position()
        },
        Err(e) => e,
    }
}

fn is_owl_name(in_owl: bool, e: &BytesEnd, tag: &[u8]) -> bool {
    in_owl && e.local_name().as_ref() == tag
}

trait FromStart<A: ForIRI>: Sized {
    fn from_start<R: BufRead>(r: &mut Read<A, R>, e: &BytesStart) -> Result<Self, HornedError>;
}

macro_rules! from_start {
    ($type:ident, $r:ident, $e:ident, $body:tt) => {
        impl<A: ForIRI> FromStart<A> for $type<A> {
            fn from_start<R: BufRead>(
                $r: &mut Read<A, R>,
                $e: &BytesStart,
            ) -> Result<$type<A>, HornedError>
                $body
        }
    };
}

/// Potentially unbalanced
fn named_entity_from_start<A, R, T>(
    r: &mut Read<A, R>,
    e: &BytesStart,
    tag: &[u8],
) -> Result<T, HornedError>
where
    A: ForIRI,
    R: BufRead,
    T: From<IRI<A>>,
{
    if let Some(iri) = get_iri_value(r, e)? {
        if e.local_name().as_ref() == tag {
            return Ok(T::from(iri));
        } else {
            return Err(error_unknown_entity(
                ::std::str::from_utf8(tag).unwrap(),
                e.local_name().as_ref(),
                r,
            ));
        }
    }

    Err(error_missing_element(b"IRI", r))
}

fn from_start<A: ForIRI, R: BufRead, T: FromStart<A>>(
    r: &mut Read<A, R>,
    e: &BytesStart,
) -> Result<T, HornedError> {
    T::from_start(r, e)
}

/// Whether `text` is a lexical form of `rdf:PlainLiteral`: it ends with `@`
/// followed by nothing or by a well-formed language tag. The same test as
/// the functional-syntax validator of the engine
/// (`frontend::conformance::lexical`), so that a literal is in the lexical
/// space in one syntax exactly when it is in the other.
pub fn plain_literal_lexical_form(text: &str) -> bool {
    text.rsplit_once('@')
        .is_some_and(|(_, tag)| tag.is_empty() || oxilangtag::LanguageTag::parse(tag).is_ok())
}

from_start! {
    Literal, r, e,
    {
        let datatype_iri = get_full_iri_value_for(r, e, b"datatypeIRI")?;
        // XML 1.0 §2.12: empty `xml:lang=""` unsets language scope (plain string).
        let lang = r.get_attr_value_str(e, b"xml:lang")?.filter(|s| !s.is_empty());

        let mut literal = String::new();
        if !r.last_was_empty {
            let mut buf = Vec::new();
            loop {
                match r.read_raw_event_into(&mut buf)? {
                    Event::End(ref event) if event.local_name().as_ref() == b"Literal" => break,
                    Event::Text(ref t) => {
                        let raw = std::str::from_utf8(t.as_ref()).map_err(|_| {
                            invalid!("Invalid UTF-8 in XML literal at {}", r.reader.buffer_position())
                        })?;
                        let unescaped = r.expand_text(raw)?;
                        literal.push_str(&unescaped);
                    }
                    Event::CData(ref c) => {
                        let raw = std::str::from_utf8(c.as_ref()).map_err(|_| {
                            invalid!("Invalid UTF-8 in XML CDATA at {}", r.reader.buffer_position())
                        })?;
                        literal.push_str(raw);
                    }
                    Event::Comment(_) | Event::PI(_) => {}
                    Event::Start(ref unexpected) | Event::Empty(ref unexpected) => {
                        return Err(error_unexpected_tag(unexpected.local_name().as_ref(), r));
                    }
                    Event::End(ref unexpected) => {
                        return Err(error_unexpected_end_tag(unexpected.local_name().as_ref(), r));
                    }
                    Event::Decl(_) | Event::DocType(_) => {
                        return Err(invalid!(
                            "Unexpected XML declaration or DOCTYPE inside Literal at {}",
                            r.reader.buffer_position()
                        ));
                    }
                    Event::Eof => return Err(error_eof(r)),
                }
            }
        }
        Ok(
            match (datatype_iri, lang, literal) {
                (None, None, literal) =>
                    Literal::Simple{literal},
                (Some(ref datatype_iri), None, literal)
                    if **datatype_iri == *"http://www.w3.org/2001/XMLSchema#string" =>
                    Literal::Simple{literal},
                // KM (2.1.6): the text of a `Literal` element is the lexical
                // form of the literal (OWL 2 XML Serialization, the schema of
                // `Literal`), and a lexical form of `rdf:PlainLiteral` is
                // `string@tag` or `string@` (rdf:PlainLiteral, section 3.1;
                // OWL 2 Structural Specification, section 5.7). So `x@en` is
                // the string `x` with the tag `en` and `x@` is the string
                // `x`: kept as the typed literal, which the functional-syntax
                // side reads by that rule. Until 2.1.5 both were read as the
                // plain strings `x@en` and `x@`.
                //
                // A text without such an ending is not a lexical form of
                // `rdf:PlainLiteral`. Version 3 of the OWL API wrote every
                // plain string without a language that way
                // (`<Literal datatypeIRI="&rdf;PlainLiteral">a comment</Literal>`),
                // and many published OWL/XML files have it; it is read as the
                // plain string, the only value anyone meant by it.
                (Some(datatype_iri), None, literal)
                    if *datatype_iri == *"http://www.w3.org/1999/02/22-rdf-syntax-ns#PlainLiteral" =>
                    if plain_literal_lexical_form(&literal) {
                        Literal::Datatype{literal, datatype_iri}
                    } else {
                        Literal::Simple{literal}
                    },
                (None, Some(lang), literal) =>
                    Literal::Language{literal, lang},
                (Some(ref datatype_iri), Some(ref lang), ref literal)
                    if **datatype_iri == *"http://www.w3.org/1999/02/22-rdf-syntax-ns#PlainLiteral"
                        || **datatype_iri == *"http://www.w3.org/1999/02/22-rdf-syntax-ns#langString"
                    => Literal::Language{literal:literal.to_string(), lang:lang.to_string()},
                (Some(_), Some(_), _)
                    => return Err(invalid!("Broken literal at {}", r.reader.buffer_position())),
                (Some(datatype_iri), None, literal)
                    => Literal::Datatype{literal, datatype_iri},
            })
    }
}

from_start! {
    AnnotationValue, r, e, {
        Ok(
            match e.local_name().as_ref() {
                b"Literal" => {
                    Literal::from_start(r, e)?
                    .into()
                }
                b"AbbreviatedIRI"|b"IRI" => {
                    IRI::from_xml(r, e.local_name().as_ref())?
                    .into()
                }
                b"AnonymousIndividual" => {
                    AnonymousIndividual::from_start(r, e)?
                    .into()
                }
                _ => {
                    return Err
                        (error_unexpected_tag(e.local_name().as_ref(), r));
                }
            }
        )
    }
}

from_start! {
    AnnotationProperty, r, e,
    {
        named_entity_from_start(r, e, b"AnnotationProperty")
    }
}

fn axiom_from_start<A: ForIRI, R: BufRead>(
    r: &mut Read<A, R>,
    e: &BytesStart,
    axiom_kind: &[u8],
) -> Result<Component<A>, HornedError> {
    Ok(match axiom_kind {
        b"Annotation" => OntologyAnnotation(Annotation {
            ap: from_start(r, e)?,
            av: from_next(r)?,
        })
        .into(),
        b"Declaration" => {
            let ne: NamedOWLEntity<_> = from_start(r, e)?;
            ne.into()
        }
        b"SubClassOf" => SubClassOf {
            sub: from_start(r, e)?,
            sup: from_next(r)?,
        }
        .into(),
        b"EquivalentClasses" => {
            EquivalentClasses(from_start_to_end(r, e, b"EquivalentClasses")?).into()
        }
        b"DisjointClasses" => DisjointClasses(from_start_to_end(r, e, b"DisjointClasses")?).into(),
        b"DisjointUnion" => DisjointUnion(from_start(r, e)?, till_end(r, b"DisjointUnion")?).into(),
        b"SubObjectPropertyOf" => SubObjectPropertyOf {
            sub: from_start(r, e)?,
            sup: from_next(r)?,
        }
        .into(),
        b"EquivalentObjectProperties" => {
            EquivalentObjectProperties(from_start_to_end(r, e, b"EquivalentObjectProperties")?)
                .into()
        }
        b"DisjointObjectProperties" => {
            DisjointObjectProperties(from_start_to_end(r, e, b"DisjointObjectProperties")?).into()
        }
        b"InverseObjectProperties" => {
            InverseObjectProperties(from_start(r, e)?, from_next(r)?).into()
        }
        b"ObjectPropertyDomain" => ObjectPropertyDomain {
            ope: from_start(r, e)?,
            ce: from_next(r)?,
        }
        .into(),
        b"ObjectPropertyRange" => ObjectPropertyRange {
            ope: from_start(r, e)?,
            ce: from_next(r)?,
        }
        .into(),
        b"FunctionalObjectProperty" => FunctionalObjectProperty(from_start(r, e)?).into(),
        b"InverseFunctionalObjectProperty" => {
            InverseFunctionalObjectProperty(from_start(r, e)?).into()
        }
        b"ReflexiveObjectProperty" => ReflexiveObjectProperty(from_start(r, e)?).into(),
        b"IrreflexiveObjectProperty" => IrreflexiveObjectProperty(from_start(r, e)?).into(),
        b"SymmetricObjectProperty" => SymmetricObjectProperty(from_start(r, e)?).into(),
        b"AsymmetricObjectProperty" => AsymmetricObjectProperty(from_start(r, e)?).into(),
        b"TransitiveObjectProperty" => TransitiveObjectProperty(from_start(r, e)?).into(),
        b"SubDataPropertyOf" => SubDataPropertyOf {
            sub: from_start(r, e)?,
            sup: from_next(r)?,
        }
        .into(),
        b"EquivalentDataProperties" => {
            EquivalentDataProperties(from_start_to_end(r, e, b"EquivalentDataProperties")?).into()
        }
        b"DisjointDataProperties" => {
            DisjointDataProperties(from_start_to_end(r, e, b"DisjointDataProperties")?).into()
        }
        b"DataPropertyDomain" => DataPropertyDomain {
            dp: from_start(r, e)?,
            ce: from_next(r)?,
        }
        .into(),
        b"DataPropertyRange" => DataPropertyRange {
            dp: from_start(r, e)?,
            dr: from_next(r)?,
        }
        .into(),
        b"FunctionalDataProperty" => FunctionalDataProperty(from_start(r, e)?).into(),
        b"DatatypeDefinition" => DatatypeDefinition {
            kind: from_start(r, e)?,
            range: from_next(r)?,
        }
        .into(),
        b"HasKey" => HasKey {
            ce: from_start(r, e)?,
            vpe: till_end(r, b"HasKey")?,
        }
        .into(),
        b"SameIndividual" => SameIndividual(from_start_to_end(r, e, b"SameIndividual")?).into(),
        b"DifferentIndividuals" => {
            DifferentIndividuals(from_start_to_end(r, e, b"DifferentIndividuals")?).into()
        }
        b"ClassAssertion" => ClassAssertion {
            ce: from_start(r, e)?,
            i: from_next(r)?,
        }
        .into(),
        b"ObjectPropertyAssertion" => ObjectPropertyAssertion {
            ope: from_start(r, e)?,
            from: from_next(r)?,
            to: from_next(r)?,
        }
        .into(),
        b"NegativeObjectPropertyAssertion" => NegativeObjectPropertyAssertion {
            ope: from_start(r, e)?,
            from: from_next(r)?,
            to: from_next(r)?,
        }
        .into(),
        b"DataPropertyAssertion" => DataPropertyAssertion {
            dp: from_start(r, e)?,
            from: from_next(r)?,
            to: from_next(r)?,
        }
        .into(),
        b"NegativeDataPropertyAssertion" => NegativeDataPropertyAssertion {
            dp: from_start(r, e)?,
            from: from_next(r)?,
            to: from_next(r)?,
        }
        .into(),
        b"AnnotationAssertion" => {
            let ap = from_start(r, e)?;
            let subject = from_next(r)?;
            let av = from_next(r)?;

            AnnotationAssertion {
                subject,
                ann: Annotation { ap, av },
            }
            .into()
        }
        b"SubAnnotationPropertyOf" => SubAnnotationPropertyOf {
            sub: from_start(r, e)?,
            sup: from_next(r)?,
        }
        .into(),
        b"AnnotationPropertyDomain" => AnnotationPropertyDomain {
            ap: from_start(r, e)?,
            iri: from_next(r)?,
        }
        .into(),
        b"AnnotationPropertyRange" => AnnotationPropertyRange {
            ap: from_start(r, e)?,
            iri: from_next(r)?,
        }
        .into(),
        b"DLSafeRule" => {
            let body = till_end(r, b"Body")?;
            discard_till_start(r, b"Head")?;
            let head = till_end(r, b"Head")?;
            discard_till(r, b"DLSafeRule")?;
            Rule { body, head }
        }
        .into(),
        _ => {
            return Err(error_unexpected_tag(axiom_kind, r));
        }
    })
}

fn from_start_to_end<A: ForIRI, R: BufRead, T: FromStart<A> + std::fmt::Debug>(
    r: &mut Read<A, R>,
    e: &BytesStart,
    end_tag: &[u8],
) -> Result<Vec<T>, HornedError> {
    let v = vec![from_start(r, e)?];
    till_end_with(r, end_tag, v)
}

// Keep reading entities, till end_tag is reached
fn till_end<A: ForIRI, R: BufRead, T: FromStart<A> + std::fmt::Debug>(
    r: &mut Read<A, R>,
    end_tag: &[u8],
) -> Result<Vec<T>, HornedError> {
    let operands: Vec<T> = Vec::new();
    till_end_with(r, end_tag, operands)
}

// Keep reading entities, till end_tag is reached
fn till_end_with<A: ForIRI, R: BufRead, T: FromStart<A> + std::fmt::Debug>(
    r: &mut Read<A, R>,
    end_tag: &[u8],
    mut operands: Vec<T>,
) -> Result<Vec<T>, HornedError> {
    let mut buf = Vec::new();
    loop {
        let e = r.read_owl_event_into(&mut buf)?;
        match e {
            (true, Event::Empty(ref e)) => {
                let op = from_start(r, e)?;
                operands.push(op);
            }
            (true, Event::Start(ref e)) => {
                let op = from_start(r, e)?;
                operands.push(op);
            }
            (in_owl, Event::End(ref e)) if is_owl_name(in_owl, e, end_tag) => {
                return Ok(operands);
            }
            (_, Event::Eof) => {
                return Err(error_eof(r));
            }
            (_, ref ev) => {
                r.check_ignored_container_event(ev, false, true)?;
            }
        }
    }
}

#[allow(clippy::type_complexity)]
fn object_cardinality_restriction<A: ForIRI, R: BufRead>(
    r: &mut Read<A, R>,
    e: &BytesStart,
    end_tag: &[u8],
) -> Result<(u32, ObjectPropertyExpression<A>, Box<ClassExpression<A>>), HornedError> {
    let n = r.get_attr_value_str(e, b"cardinality")?;
    let n = n.ok_or_else(|| error_missing_attribute("cardinality", r))?;

    let ope = from_next(r)?;
    let mut vce: Vec<ClassExpression<_>> = till_end(r, end_tag)?;

    Ok((
        n.parse::<u32>()
            .map_err(|_s| HornedError::invalid("Failed to parse int"))?,
        ope,
        Box::new(match vce.len() {
            0 => r.build.class(OWL::Thing.as_ref()).into(),
            1 => vce.remove(0),
            _ => return Err(error_unexpected_tag(end_tag, r)),
        }),
    ))
}

fn data_cardinality_restriction<A: ForIRI, R: BufRead>(
    r: &mut Read<A, R>,
    e: &BytesStart,
    end_tag: &[u8],
) -> Result<(u32, DataProperty<A>, DataRange<A>), HornedError> {
    let n = r.get_attr_value_str(e, b"cardinality")?;
    let n = n.ok_or_else(|| error_missing_attribute("cardinality", r))?;

    let dp = from_next(r)?;
    let mut vdr: Vec<DataRange<_>> = till_end(r, end_tag)?;

    Ok((
        n.parse::<u32>()
            .map_err(|_s| HornedError::invalid("Failed to parse int"))?,
        dp,
        match vdr.len() {
            0 => r.build.datatype(OWL2Datatype::Literal.as_ref()).into(),
            1 => vdr.remove(0),
            _ => return Err(error_unexpected_tag(end_tag, r)),
        },
    ))
}

from_start! {
    PropertyExpression, r, e,
    {
        Ok(
            match e.local_name().as_ref() {
                b"ObjectProperty" |
                b"ObjectInverseOf" => {
                    PropertyExpression::ObjectPropertyExpression
                        (from_start(r, e)?)
                }
                b"DataProperty" => {
                    PropertyExpression::DataProperty(
                        from_start(r, e)?
                    )
                }
                _ => {
                    return Err(error_unknown_entity("PropertyExpression",
                                                    e.local_name().as_ref(), r))
                }
            })
    }
}

from_start! {
    ClassExpression, r, e, {
        Ok(
            match e.local_name().as_ref() {
                b"Class" => {
                    Class::from_start(r, e)?.into()
                }
                b"ObjectSomeValuesFrom" => {
                    let ope = from_next(r)?;
                    let bce = Box::new(from_next(r)?);
                    ClassExpression::ObjectSomeValuesFrom{ope,bce}
                }
                b"ObjectAllValuesFrom" => {
                    let ope = from_next(r)?;
                    let bce = Box::new(from_next(r)?);
                    ClassExpression::ObjectAllValuesFrom{ope,bce}
                }
                b"ObjectIntersectionOf" => {
                    let o = till_end(r, b"ObjectIntersectionOf")?;
                    ClassExpression::ObjectIntersectionOf(o)
                }
                b"ObjectUnionOf" => {
                    let o = till_end(r, b"ObjectUnionOf")?;
                    ClassExpression::ObjectUnionOf(o)
                }
                b"ObjectComplementOf" => {
                    ClassExpression::ObjectComplementOf
                        (Box::new(from_next(r)?))
                }
                b"ObjectHasValue" => {
                    ClassExpression::ObjectHasValue
                    {
                        ope:from_next(r)?,
                        i:from_next(r)?
                    }
                }
                b"ObjectOneOf" => {
                    ClassExpression::ObjectOneOf(till_end(r, b"ObjectOneOf")?)
                }
                b"ObjectHasSelf" => {
                    ClassExpression::ObjectHasSelf
                        (from_next(r)?)
                }
                b"ObjectMinCardinality" => {
                    let (n, ope, bce) = object_cardinality_restriction
                        (r, e, b"ObjectMinCardinality")?;
                    ClassExpression::ObjectMinCardinality{n, ope, bce}
                }
                b"ObjectMaxCardinality" => {
                    let (n, ope, bce) = object_cardinality_restriction
                        (r, e, b"ObjectMaxCardinality")?;
                    ClassExpression::ObjectMaxCardinality{n, ope, bce}
                }
                b"ObjectExactCardinality" => {
                    let (n, ope, bce) = object_cardinality_restriction
                        (r, e, b"ObjectExactCardinality")?;
                    ClassExpression::ObjectExactCardinality{n, ope, bce}
                }
                b"DataSomeValuesFrom" => {
                    ClassExpression::DataSomeValuesFrom{
                        dp:from_next(r)?,
                        dr:from_next(r)?
                    }
                }
                b"DataAllValuesFrom" => {
                    ClassExpression::DataAllValuesFrom{
                        dp:from_next(r)?,
                        dr:from_next(r)?
                    }
                }
                b"DataHasValue" => {
                    ClassExpression::DataHasValue {
                        dp:from_next(r)?,
                        l:from_next(r)?
                    }
                }
                b"DataMinCardinality" => {
                    let (n, dp, dr) = data_cardinality_restriction
                        (r, e, b"DataMinCardinality")?;
                    ClassExpression::DataMinCardinality{n, dp, dr}
                }
                b"DataMaxCardinality" => {
                    let (n, dp, dr) = data_cardinality_restriction
                        (r, e, b"DataMaxCardinality")?;
                    ClassExpression::DataMaxCardinality{n, dp, dr}
                }
                b"DataExactCardinality" => {
                    let (n, dp, dr) = data_cardinality_restriction
                        (r, e, b"DataExactCardinality")?;
                    ClassExpression::DataExactCardinality{n, dp, dr}
                }
                _ => {
                    return Err(error_unexpected_tag(e.local_name().as_ref(), r));
                }
            }
        )
    }
}

from_start! {
    AnnotatedComponent, r, e,
    {
        let mut annotation: BTreeSet<Annotation<_>> = BTreeSet::new();
        let axiom_kind = e.local_name();
        let mut buf = Vec::new();

        loop {
            let e = r.read_owl_event_into(&mut buf)?;
            match e {
                (true, Event::Start(ref e))
                    |
                (true, Event::Empty(ref e)) =>
                {
                    match e.local_name().as_ref() {
                        b"Annotation" => {
                            annotation.insert
                                (Annotation::from_xml(r, b"Annotation")?);
                        }
                        _ => {
                            return Ok(AnnotatedComponent{
                                ann:annotation,
                                component:axiom_from_start(r,e,axiom_kind.as_ref())?
                            });
                        }
                    }
                }
                (in_owl, Event::End(ref e))
                    if is_owl_name(in_owl, e, axiom_kind.as_ref()) =>
                {
                    return Err(error_unexpected_end_tag(axiom_kind.as_ref(), r));
                },
                (_, Event::Eof) => {
                    return Err(error_eof(r));
                }
                (_, ref ev) => {
                    r.check_ignored_container_event(ev, false, true)?;
                }
            }
        }
    }
}

from_start! {
    Class, r, e,
    {
        named_entity_from_start(r, e, b"Class")
    }
}

from_start! {
    ObjectProperty, r, e,
    {
        named_entity_from_start(r, e, b"ObjectProperty")
    }
}

from_start! {
    DataProperty, r, e,
    {
        named_entity_from_start(r, e, b"DataProperty")
    }
}

from_start! {
    Individual,r, e,
    {
        match e.local_name().as_ref() {
            b"AnonymousIndividual" =>{
                let ai:AnonymousIndividual<_> = from_start(r, e)?;
                Ok(ai.into())
            }
            b"NamedIndividual" =>{
                let ni:NamedIndividual<_> = from_start(r, e)?;
                Ok(ni.into())
            }
            b"IRI" | b"AbbreviatedIRI" => {
                let iri:IRI<_> = from_start(r, e)?;
                let ni:NamedIndividual<_> = iri.into();
                Ok(ni.into())
            }
            _ => Err(error_unknown_entity("Individual", e.local_name().as_ref(), r))
        }
    }
}

from_start! {
    AnnotationSubject, r, e,
    {
        match e.local_name().as_ref() {
            b"AnonymousIndividual" =>{
                let ai:AnonymousIndividual<_> = from_start(r, e)?;
                Ok(ai.into())
            }
            b"IRI" | b"AbbreviatedIRI" => {
                let iri:IRI<_> = from_start(r, e)?;
                Ok(iri.into())
            }
            _ => Err(error_unknown_entity("AnnotationSubject", e.local_name().as_ref(), r))
        }

    }
}

impl<A: ForIRI> FromStart<A> for AnonymousIndividual<A> {
    fn from_start<R: BufRead>(
        r: &mut Read<A, R>,
        e: &BytesStart,
    ) -> Result<AnonymousIndividual<A>, HornedError> {
        let raw = r
            .get_attr_value_str(e, b"nodeID")?
            .ok_or_else(|| error_missing_attribute("nodeID Expected", r))?;
        // W3C OWL 2 XML §5.6.2 defines `nodeID` as an xsd:NCName (e.g. `a1`
        // without `_:`), while many serializers also emit `_:a1`. Normalize
        // bare nodeIDs to `_:...` for OFN serialization.
        let normalized = if raw.is_empty() || raw.starts_with("_:") {
            raw
        } else {
            format!("_:{raw}")
        };
        let ai: AnonymousIndividual<_> = r.build.anon(normalized);
        Ok(ai)
    }
}

from_start! {
    NamedIndividual, r, e,
    {
        named_entity_from_start(r, e, b"NamedIndividual")
    }
}

from_start! {
    Datatype, r, e,
    {
        named_entity_from_start(r, e, b"Datatype")
    }
}

from_start! {
    ObjectPropertyExpression, r, e,
    {
        Ok(
            match e.local_name().as_ref() {
                b"ObjectProperty" => {
                    ObjectPropertyExpression::ObjectProperty
                        (from_start(r, e)?)
                }
                b"ObjectInverseOf" => {
                    ObjectPropertyExpression::InverseObjectProperty
                        (from_next(r)?)
                }
                _ => {
                    return Err(error_unknown_entity
                                ("ObjectPropertyExpression",
                                 e.local_name().as_ref(), r));
                }
            }
        )
    }
}

from_start! {
    SubObjectPropertyExpression, r, e,
    {
        Ok(
            match e.local_name().as_ref() {
                b"ObjectPropertyChain" => {
                    let o = till_end(r, b"ObjectPropertyChain")?;
                    SubObjectPropertyExpression::ObjectPropertyChain(o)

                }
                b"ObjectProperty" | b"ObjectInverseOf" => {
                    SubObjectPropertyExpression::
                    ObjectPropertyExpression(from_start(r, e)?)
                }
                _ => {
                    return Err(error_unknown_entity("SubObjectPropertyExpression",
                                                    e.local_name().as_ref(),
                                                    r));
                }
            }
        )
    }
}

from_start! {
    FacetRestriction, r, e,
    {
        let f = r.get_attr_value_str(e, b"facet")?
            .ok_or_else(|| error_missing_attribute("facet", r))?;
        let f = resolve_full_iri(r, Cow::Owned(f));

        Ok(
            FacetRestriction {
                f: Facet::try_from(f.as_bytes())
                    .map_err(|_| error_unknown_entity("FacetRestriction", f.as_bytes(), r))?,
                l: from_next(r)?
            }
        )
    }
}

from_start! {
    DataRange, r, e,
    {
        Ok(
            match e.local_name().as_ref() {
                b"Datatype" => {
                    DataRange::Datatype(
                        from_start(r, e)?
                    )
                }
                b"DataIntersectionOf" => {
                    DataRange::DataIntersectionOf(
                        till_end(r, b"DataIntersectionOf")?
                    )
                }
                b"DataUnionOf" => {
                    DataRange::DataUnionOf(
                        till_end(r, b"DataUnionOf")?
                    )
                }
                b"DataComplementOf" => {
                    DataRange::DataComplementOf(
                        Box::new(from_next(r)?)
                    )
                }
                b"DataOneOf" => {
                    DataRange::DataOneOf(
                        till_end(r, b"DataOneOf")?
                    )
                }
                b"DatatypeRestriction" => {
                    DataRange::DatatypeRestriction (
                        from_next(r)?,
                        till_end(r, b"DatatypeRestriction")?
                    )
                }
                _=> {
                    return Err(error_unknown_entity("DataRange",
                                                    e.local_name().as_ref(),r ));
                }
            }
        )
    }
}

from_start! {
    NamedOWLEntity, r, e,
    {
        Ok(
            match e.local_name().as_ref() {
                b"Class" => {
                    Class::from_start(r, e)?.into()
                },
                b"ObjectProperty" => {
                    ObjectProperty::from_start(r, e)?.into()
                }
                b"AnnotationProperty" => {
                    AnnotationProperty::from_start(r, e)?.into()
                }
                b"DataProperty" => {
                    DataProperty::from_start(r, e)?.into()
                }
                b"NamedIndividual" => {
                    NamedIndividual::from_start(r, e)?.into()
                }
                b"Datatype" => {
                    Datatype::from_start(r, e)?.into()
                }
                _=> {
                    return Err(error_unknown_entity("NamedOWLEntity",
                                                    e.local_name().as_ref(),r ));
                }
            }
        )
    }
}

trait FromXML<A: ForIRI>: Sized {
    fn from_xml<R: BufRead>(newread: &mut Read<A, R>, end_tag: &[u8]) -> Result<Self, HornedError> {
        Self::from_xml_nc(newread, end_tag)
    }

    fn from_xml_nc<R: BufRead>(
        newread: &mut Read<A, R>,
        end_tag: &[u8],
    ) -> Result<Self, HornedError>;
}

macro_rules! from_xml {
    ($type:ident, $r:ident, $end:ident, $body:tt) => {
        impl<A: ForIRI> FromXML<A> for $type<A> {
            fn from_xml_nc<R: BufRead>(
                $r: &mut Read<A, R>,
                $end: &[u8],
            ) -> Result<$type<A>, HornedError> {
                $body
            }
        }
    };
}

from_xml! {
    Annotation, r, end,
    {

        let mut ap:Option<AnnotationProperty<_>> = None;
        let mut av:Option<AnnotationValue<_>> = None;
        let mut buf = Vec::new();

        loop {
            let e = r.read_owl_event_into(&mut buf)?;
            match e {
                (true, Event::Start(ref e))
                |
                (true, Event::Empty(ref e)) =>
                {
                    match e.local_name().as_ref() {
                        b"AnnotationProperty" =>
                            ap = Some(from_start(r, e)?),
                        _ =>
                            av = Some(from_start(r, e)?),
                    }
                }
                (in_owl, Event::End(ref e))
                    if is_owl_name(in_owl, e, end) =>
                {
                    if ap.is_none() || av.is_none() {
                        return Err(error_unexpected_end_tag(end, r));
                    }
                    return Ok(Annotation{
                        ap:ap.unwrap(),
                        av:av.unwrap()
                    });
                },
                (_, Event::Eof) => {
                    return Err(error_eof(r));
                },
                (_, ref ev) => {
                    r.check_ignored_container_event(ev, false, true)?;
                }
            }
        }
    }

}

fn from_next<A: ForIRI, R: BufRead, T: FromStart<A>>(r: &mut Read<A, R>) -> Result<T, HornedError> {
    let mut buf = Vec::new();
    loop {
        let e = r.read_owl_event_into(&mut buf)?;
        match e {
            (true, Event::Empty(ref e)) | (true, Event::Start(ref e)) => {
                return from_start(r, e);
            }
            (_, Event::Eof) => {
                return Err(error_eof(r));
            }
            (_, ref ev) => {
                r.check_ignored_container_event(ev, false, true)?;
            }
        }
    }
}

fn discard_till_start<A: ForIRI, R: BufRead>(
    r: &mut Read<A, R>,
    start: &[u8],
) -> Result<(), HornedError> {
    let pos = r.reader.buffer_position();
    let mut buf = Vec::new();
    loop {
        let e = r.read_owl_event_into(&mut buf)?;

        match e {
            (true, Event::Start(ref e)) if e.local_name().as_ref() == start => {
                return Ok(());
            }
            (_, Event::Eof) => {
                return Err(error_missing_end_tag(start, r, pos));
            }
            (_, ref ev) => {
                r.check_ignored_container_event(ev, false, true)?;
            }
        }
    }
}

fn discard_till<A: ForIRI, R: BufRead>(r: &mut Read<A, R>, end: &[u8]) -> Result<(), HornedError> {
    let pos = r.reader.buffer_position();
    let mut buf = Vec::new();
    loop {
        let e = r.read_owl_event_into(&mut buf)?;
        match e {
            (in_owl, Event::End(ref e)) if is_owl_name(in_owl, e, end) => {
                return Ok(());
            }
            (_, Event::Eof) => {
                return Err(error_missing_end_tag(end, r, pos));
            }
            (_, ref ev) => {
                r.check_ignored_container_event(ev, false, true)?;
            }
        }
    }
}

from_xml! {
    NamedOWLEntity,r, end,
    {
        let ne = from_next(r);
        discard_till(r, end)?;
        ne
    }
}

from_start! {
    Atom, r, e,
    {
        Ok(
            match e.local_name().as_ref() {
                b"BuiltInAtom" => {
                    Atom::BuiltInAtom{
                        pred:named_entity_from_start(r, e, b"BuiltInAtom")?,
                        args:till_end(r, b"BuiltInAtom")?
                    }
                }
                b"ClassAtom" => {
                    let pred = from_next(r)?;
                    let arg = from_next(r)?;
                    Atom::ClassAtom {
                        pred,
                        arg
                    }
                },
                b"DataPropertyAtom" => {
                    let pred = from_next(r)?;
                    let args = (
                        from_next(r)?, from_next(r)?
                    );
                    Atom::DataPropertyAtom {
                        pred, args
                    }
                }
                b"DataRangeAtom" => {
                    Atom::DataRangeAtom{
                        pred: from_next(r)?,
                        arg: from_next(r)?
                    }
                }
                b"DifferentIndividualsAtom" => {
                    Atom::DifferentIndividualsAtom(from_next(r)?, from_next(r)?)
                }
                b"ObjectPropertyAtom" => {
                    let pred = from_next(r)?;
                    let args = (
                        from_next(r)?, from_next(r)?
                    );
                    Atom::ObjectPropertyAtom {
                        pred, args
                    }
                }
                b"SameIndividualAtom" => {
                    Atom::SameIndividualAtom(from_next(r)?, from_next(r)?)
                }
                _=> {
                    return Err(error_unknown_entity("Atom",
                                                    e.local_name().as_ref(),r ));
                }
            }
          )
    }
}

from_start! {
    Variable, r, e,
    {
        named_entity_from_start(r, e, b"Variable")
    }
}

from_start! {
    DArgument, r, e,
    {
            match e.local_name().as_ref() {
                b"Variable" => {
                    Ok(DArgument::Variable(Variable::from_start(r, e)?))
                }
                b"Literal" => {
                   Ok(DArgument::Literal(Literal::from_start(r, e)?))
                }
                _ => Err(error_unknown_entity("DArgument", e.local_name().as_ref(), r))
            }
    }
}

from_start! {
    IArgument, r, e,
    {

        match e.local_name().as_ref() {
                b"Variable" => {
                    Ok(IArgument::Variable(Variable::from_start(r, e)?))
                }
                b"NamedIndividual" => {
                    Ok(IArgument::Individual(NamedIndividual::from_start(r, e)?.into()))
                }
                b"AnonymousIndividual" => {
                    Ok(IArgument::Individual(AnonymousIndividual::from_start(r, e)?.into()))
                }
                _ => Err(error_unknown_entity("IArgument", e.local_name().as_ref(), r))
            }
    }
}

from_start! {
    IRI, r, e,
    {
        Self::from_xml(r, e.local_name().as_ref())
    }
}

from_xml! {IRI, r, end,
        {
            // Capture the in-scope xml:base before Event::End pops it.
            let active_base = r.current_base().cloned();
            let mut text = String::new();
            if !r.last_was_empty {
                let mut buf = Vec::new();
                loop {
                    let e = r.read_owl_event_into(&mut buf)?;
                    match e {
                        (_, Event::Text(ref t)) => {
                            let raw = std::str::from_utf8(t.as_ref()).map_err(|_| {
                                invalid!("Invalid UTF-8 in XML IRI at {}", r.reader.buffer_position())
                            })?;
                            let unescaped = r.expand_text(raw)?;
                            text.push_str(&unescaped);
                        }
                        (_, Event::CData(ref c)) => {
                            let raw = std::str::from_utf8(c.as_ref()).map_err(|_| {
                                invalid!("Invalid UTF-8 in XML CDATA at {}", r.reader.buffer_position())
                            })?;
                            text.push_str(raw);
                        }
                        (in_owl, Event::End(ref e))
                            if is_owl_name(in_owl, e, end) =>
                        {
                            break;
                        }
                        (_, Event::Comment(_)) | (_, Event::PI(_)) => {}
                        (_, Event::Start(ref unexpected)) | (_, Event::Empty(ref unexpected)) => {
                            return Err(error_unexpected_tag(unexpected.local_name().as_ref(), r));
                        }
                        (_, Event::End(ref unexpected)) => {
                            return Err(error_unexpected_end_tag(unexpected.local_name().as_ref(), r));
                        }
                        (_, Event::Decl(_)) | (_, Event::DocType(_)) => {
                            return Err(invalid!(
                                "Unexpected XML declaration or DOCTYPE inside IRI element at {}",
                                r.reader.buffer_position()
                            ));
                        }
                        (_, Event::Eof) => {
                            return Err(error_eof(r));
                        }
                    }
                }
            }
            let resolved = if end == b"AbbreviatedIRI" {
                if text.is_empty() {
                    return Err(error_unexpected_end_tag(end, r));
                }
                expand_abbreviated_iri(r, Cow::Owned(text))?
            } else {
                if text.is_empty() && active_base.is_none() {
                    return Err(error_unexpected_end_tag(end, r));
                }
                resolve_full_iri_with_base(active_base.as_ref(), Cow::Owned(text))
            };
            Ok(r.build.iri(resolved))
        }
}

#[cfg(test)]
pub mod test {
    use super::*;
    use crate::ontology::component_mapped::ComponentMappedOntology;
    use std::collections::HashMap;

    pub fn read<R: BufRead>(
        bufread: &mut R,
    ) -> Result<
        (
            ComponentMappedOntology<RcStr, RcAnnotatedComponent>,
            PrefixMapping,
        ),
        HornedError,
    > {
        let b = Build::new();
        read_with_build(bufread, &b)
    }

    pub fn read_ok<R: BufRead>(
        bufread: &mut R,
    ) -> (
        ComponentMappedOntology<RcStr, RcAnnotatedComponent>,
        PrefixMapping,
    ) {
        let r = read(bufread);
        assert!(r.is_ok(), "Expected ontology, got failure:{:?}", r.err());
        let (o, m) = r.ok().unwrap();
        (o, m)
    }

    #[test]
    fn test_simple_ontology_prefix() {
        let ont_s = include_str!("../../ont/owl-xml/ont.owx");
        let (_, mapping) = read_ok(&mut ont_s.as_bytes());

        let hash_map: HashMap<&String, &String> = mapping.mappings().collect();
        assert_eq!(6, hash_map.len());
    }

    #[test]
    fn test_ontology_empty_prefix() {
        let ont_s = include_str!("../../ont/owl-xml/manual/empty-prefix.owx");
        let (_, mapping) = read_ok(&mut ont_s.as_bytes());

        assert_eq!(
            mapping.expand_curie_string(""),
            Ok(String::from("http://example.com/"))
        );
        assert_eq!(
            mapping
                .mappings()
                .map(|(k, v)| (k.as_ref(), v.as_ref()))
                .collect::<Vec<_>>(),
            vec![
                ("", "http://example.com/"),
                ("owl", "http://www.w3.org/2002/07/owl#"),
                ("rdf", "http://www.w3.org/1999/02/22-rdf-syntax-ns#"),
                ("xml", "http://www.w3.org/XML/1998/namespace"),
                ("xsd", "http://www.w3.org/2001/XMLSchema#"),
                ("rdfs", "http://www.w3.org/2000/01/rdf-schema#"),
            ]
        )
    }

    #[test]
    fn test_simple_ontology() {
        let ont_s = include_str!("../../ont/owl-xml/ont.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());
        assert_eq!(
            ont.i()
                .the_ontology_id_or_default()
                .iri
                .as_ref()
                .unwrap()
                .as_ref(),
            "http://www.example.com/iri"
        );
    }

    #[test]
    fn test_class() {
        let ont_s = include_str!("../../ont/owl-xml/class.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        assert_eq!(ont.i().declare_class().count(), 1);
        assert_eq!(
            String::from(&ont.i().declare_class().next().unwrap().0),
            "http://www.example.com/iri#C"
        );
    }

    #[test]
    fn test_class_with_annotation() {
        let ont_s = include_str!("../../ont/owl-xml/declaration-with-annotation.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        assert_eq!(ont.i().declare_class().count(), 1);

        let aa = ont
            .i()
            .component_for_kind(ComponentKind::DeclareClass)
            .next()
            .unwrap();

        assert_eq!(aa.ann.len(), 1);

        let ann = aa.ann.iter().next().unwrap();
        assert_eq!(
            String::from(&ann.ap),
            "http://www.w3.org/2000/01/rdf-schema#comment"
        );
    }

    #[test]
    fn class_with_two_annotation() {
        let ont_s = include_str!("../../ont/owl-xml/class_with_two_annotations.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        assert_eq!(ont.i().declare_class().count(), 1);

        assert_eq!(ont.i().annotation_assertion().count(), 2);

        let aa = ont.i().annotation_assertion().next().unwrap();
        assert_eq!(*(aa.subject), *"http://www.example.com/iri#C");

        assert_eq!(
            String::from(&aa.ann.ap),
            "http://www.w3.org/2000/01/rdf-schema#comment"
        );
    }

    #[test]
    fn test_one_class_fqn() {
        let ont_s = include_str!("../../ont/owl-xml/manual/one-class-fully-qualified.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        assert_eq!(ont.i().declare_class().count(), 1);
        assert_eq!(
            String::from(&ont.i().declare_class().next().unwrap().0),
            "http://www.russet.org.uk/#C"
        );
    }

    #[test]
    fn test_ten_class() {
        let ont_s = include_str!("../../ont/owl-xml/o10.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        assert_eq!(ont.i().declare_class().count(), 10);
    }

    #[test]
    fn test_oproperty() {
        let ont_s = include_str!("../../ont/owl-xml/oproperty.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        assert_eq!(ont.i().declare_object_property().count(), 1);
    }

    #[test]
    fn test_subclass() {
        let ont_s = include_str!("../../ont/owl-xml/subclass.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        assert_eq!(ont.i().sub_class_of().count(), 1);
    }

    #[test]
    fn annotated_subclass() {
        let ont_s = include_str!("../../ont/owl-xml/annotation-on-subclass.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        let annotated_component = ont
            .i()
            .component_for_kind(ComponentKind::SubClassOf)
            .next()
            .unwrap();
        assert_eq!(annotated_component.ann.len(), 1);
    }

    #[test]
    fn test_some() {
        let ont_s = include_str!("../../ont/owl-xml/some.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        assert_eq!(ont.i().sub_class_of().count(), 1);
        assert_eq!(ont.i().declare_object_property().count(), 1);
    }

    #[test]
    fn test_some_not() {
        let ont_s = include_str!("../../ont/owl-xml/some-not.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        assert_eq!(ont.i().sub_class_of().count(), 1);
        let sc: &SubClassOf<_> = ont.i().sub_class_of().next().unwrap();
        match &sc.sup {
            ClassExpression::ObjectSomeValuesFrom { ope: _, bce } => {
                matches!(**bce, ClassExpression::ObjectComplementOf(_));
            }
            _ => panic!(),
        }

        assert_eq!(ont.i().declare_object_property().count(), 1);
    }

    #[test]
    fn test_only() {
        let ont_s = include_str!("../../ont/owl-xml/only.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        assert_eq!(ont.i().sub_class_of().count(), 1);
        assert_eq!(ont.i().declare_class().count(), 2);
        assert_eq!(ont.i().declare_object_property().count(), 1);
    }

    #[test]
    fn test_and() {
        let ont_s = include_str!("../../ont/owl-xml/and.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        assert_eq!(ont.i().sub_class_of().count(), 1);

        let sc = ont.i().sub_class_of().next().unwrap();
        assert!(matches!(&sc.sup, ClassExpression::ObjectIntersectionOf(_)));
    }

    #[test]
    fn test_or() {
        let ont_s = include_str!("../../ont/owl-xml/or.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        assert_eq!(ont.i().sub_class_of().count(), 1);

        let sc = ont.i().sub_class_of().next().unwrap();
        assert!(matches!(&sc.sup, ClassExpression::ObjectUnionOf(_)));
    }

    #[test]
    fn test_not() {
        let ont_s = include_str!("../../ont/owl-xml/not.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        assert_eq!(ont.i().sub_class_of().count(), 1);
    }

    #[test]
    fn test_annotation_property() {
        let ont_s = include_str!("../../ont/owl-xml/annotation-property.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());
        assert_eq!(ont.i().declare_annotation_property().count(), 1);
    }

    #[test]
    fn test_annotation() {
        let ont_s = include_str!("../../ont/owl-xml/annotation.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());
        assert_eq!(ont.i().declare_annotation_property().count(), 1);
        assert_eq!(ont.i().annotation_assertion().count(), 1);
    }

    #[test]
    fn test_one_label_non_abbreviated() {
        let ont_s = include_str!("../../ont/owl-xml/manual/one-label-non-abbreviated-iri.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        assert_eq!(ont.i().annotation_assertion().count(), 1);
    }

    #[test]
    fn test_label() {
        let ont_s = include_str!("../../ont/owl-xml/label.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        assert_eq!(ont.i().annotation_assertion().count(), 1);
    }

    #[test]
    fn test_one_ontology_annotation() {
        let ont_s = include_str!("../../ont/owl-xml/ontology-annotation.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        assert_eq!(ont.i().ontology_annotation().count(), 1);
    }

    #[test]
    fn test_equivalent_class() {
        let ont_s = include_str!("../../ont/owl-xml/equivalent-class.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        assert_eq!(ont.i().equivalent_class().count(), 1);
    }

    #[test]
    fn test_disjoint_class() {
        let ont_s = include_str!("../../ont/owl-xml/disjoint-class.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        assert_eq!(ont.i().disjoint_class().count(), 1);
    }

    #[test]
    fn test_disjoint_union() {
        let ont_s = include_str!("../../ont/owl-xml/disjoint-union.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        assert_eq!(ont.i().disjoint_union().count(), 1);
    }

    #[test]
    fn test_sub_oproperty() {
        let ont_s = include_str!("../../ont/owl-xml/suboproperty.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        assert_eq!(ont.i().sub_object_property_of().count(), 1);
    }

    #[test]
    fn test_sub_oproperty_inverse() {
        let ont_s = include_str!("../../ont/owl-xml/suboproperty-inverse.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        assert_eq!(ont.i().sub_object_property_of().count(), 1);
    }

    #[test]
    fn test_one_inverse_property() {
        let ont_s = include_str!("../../ont/owl-xml/inverse-properties.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        assert_eq!(ont.i().inverse_object_properties().count(), 1);
    }

    #[test]
    fn test_one_transitive_property() {
        let ont_s = include_str!("../../ont/owl-xml/transitive-properties.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        assert_eq!(ont.i().transitive_object_property().count(), 1);
    }

    #[test]
    fn test_inverse_transitive() {
        let ont_s = include_str!("../../ont/owl-xml/inverse-transitive.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        assert_eq!(ont.i().transitive_object_property().count(), 1);
    }

    #[test]
    fn test_subproperty_chain() {
        let ont_s = include_str!("../../ont/owl-xml/subproperty-chain.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        assert_eq!(ont.i().sub_object_property_of().count(), 1);
    }

    #[test]
    fn test_subproperty_chain_with_inverse() {
        let ont_s = include_str!("../../ont/owl-xml/subproperty-chain-with-inverse.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        assert_eq!(ont.i().sub_object_property_of().count(), 1);
    }

    #[test]
    fn test_annotation_on_annotation() {
        let ont_s = include_str!("../../ont/owl-xml/annotation-with-annotation.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        let mut ann_i = ont
            .i()
            .component_for_kind(ComponentKind::AnnotationAssertion);
        let ann: &AnnotatedComponent<_> = ann_i.next().unwrap();
        assert_eq!(ann.ann.len(), 1);
    }

    #[test]
    fn annotated_transitive() {
        let ont_s = include_str!("../../ont/owl-xml/annotation-on-transitive.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        let annotated_component = ont
            .i()
            .component_for_kind(ComponentKind::TransitiveObjectProperty)
            .next()
            .unwrap();
        assert_eq!(annotated_component.ann.len(), 1);
    }

    #[test]
    fn two_annotated_transitive() {
        let ont_s = include_str!("../../ont/owl-xml/two-annotation-on-transitive.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        let annotated_component = ont
            .i()
            .component_for_kind(ComponentKind::TransitiveObjectProperty)
            .next()
            .unwrap();

        assert_eq!(annotated_component.ann.len(), 2);
    }

    #[test]
    fn test_sub_annotation() {
        let ont_s = include_str!("../../ont/owl-xml/sub-annotation.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        assert_eq!(ont.i().sub_annotation_property_of().count(), 1);
    }

    #[test]
    fn test_anon_subobjectproperty() {
        let ont_s = include_str!("../../ont/owl-xml/anon-subobjectproperty.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        assert_eq!(ont.i().sub_object_property_of().count(), 1);
    }

    #[test]
    fn test_annotation_domain() {
        let ont_s = include_str!("../../ont/owl-xml/annotation-domain.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        assert_eq!(ont.i().annotation_property_domain().count(), 1);
    }

    #[test]
    fn test_annotation_range() {
        let ont_s = include_str!("../../ont/owl-xml/annotation-range.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        assert_eq!(ont.i().annotation_property_range().count(), 1);
    }

    #[test]
    fn test_data_property() {
        let ont_s = include_str!("../../ont/owl-xml/data-property.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        assert_eq!(ont.i().declare_data_property().count(), 1);
    }

    #[test]
    fn test_literal_escaped() {
        let ont_s = include_str!("../../ont/owl-xml/literal-escaped.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        let aa = ont.i().annotation_assertion().next().unwrap();
        match &aa.ann.av {
            AnnotationValue::Literal(l) => assert_eq!(l.literal(), &String::from("A --> B")),
            _ => panic!("expected literal annotation value"),
        }
    }

    #[test]
    fn test_named_individual() {
        let ont_s = include_str!("../../ont/owl-xml/named-individual.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        assert_eq!(ont.i().declare_named_individual().count(), 1);
    }

    #[test]
    fn test_import() {
        let ont_s = include_str!("../../ont/owl-xml/import.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        assert_eq!(ont.i().import().count(), 1);
    }

    #[test]
    fn test_datatype() {
        let ont_s = include_str!("../../ont/owl-xml/datatype.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        assert_eq!(ont.i().declare_datatype().count(), 1);
    }

    #[test]
    fn test_has_value() {
        let ont_s = include_str!("../../ont/owl-xml/object-has-value.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        let ss = ont.i().sub_class_of().next().unwrap();
        if let ClassExpression::ObjectHasValue { ope: _, i: _ } = ss.sup {
            return;
        }
        unreachable!();
    }

    #[test]
    fn test_one_of() {
        let ont_s = include_str!("../../ont/owl-xml/object-one-of.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        let ss = ont.i().sub_class_of().next().unwrap();
        if let ClassExpression::ObjectOneOf(ref o) = ss.sub {
            assert_eq!(o.len(), 2);
        }
    }

    #[test]
    fn test_has_self() {
        let ont_s = include_str!("../../ont/owl-xml/object-has-self.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        let ss = ont.i().sub_class_of().next().unwrap();
        match ss.sup {
            ClassExpression::ObjectHasSelf(ObjectPropertyExpression::ObjectProperty(ref op)) => {
                assert_eq!(String::from(op), "http://www.example.com/iri#op")
            }
            _ => {
                panic!("Expecting ObjectProperty");
            }
        }
    }

    #[test]
    fn test_inverse() {
        let ont_s = include_str!("../../ont/owl-xml/some-inverse.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        assert_eq!(ont.i().sub_class_of().count(), 1);
        assert_eq!(ont.i().declare_object_property().count(), 1);

        let sc = ont.i().sub_class_of().next().unwrap();
        let some = &sc.sup;

        assert_eq!(
            match some {
                ClassExpression::ObjectSomeValuesFrom {
                    ope: ObjectPropertyExpression::InverseObjectProperty(op),
                    bce: _,
                } => String::from(op),
                _ => "It didn't match".to_string(),
            },
            "http://www.example.com/iri#r"
        );
    }

    #[test]
    fn test_min_cardinality() {
        let ont_s = include_str!("../../ont/owl-xml/object-min-cardinality.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        assert_eq!(ont.i().sub_class_of().count(), 1);
        assert_eq!(ont.i().declare_object_property().count(), 1);

        let sc = ont.i().sub_class_of().next().unwrap();
        let some = &sc.sup;

        let (n, o, c) = match some {
            ClassExpression::ObjectMinCardinality {
                n,
                ope: ObjectPropertyExpression::ObjectProperty(o),
                bce,
            } => match **bce {
                ClassExpression::Class(ref c) => (n, String::from(o), String::from(c)),
                _ => {
                    panic!("1:Unexpected Class");
                }
            },
            _ => {
                panic!("2:Unexpected Class");
            }
        };

        assert!(n == &1);
        assert_eq!(o, "http://www.example.com/iri#r");
        assert_eq!(c, "http://www.example.com/iri#D")
    }

    #[test]
    fn test_unqualified_cardinality() {
        let ont_s = include_str!("../../ont/owl-xml/object-unqualified-max-cardinality.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        assert_eq!(ont.i().sub_class_of().count(), 1);
    }

    #[test]
    fn test_max_cardinality() {
        let ont_s = include_str!("../../ont/owl-xml/object-max-cardinality.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        assert_eq!(ont.i().sub_class_of().count(), 1);
        assert_eq!(ont.i().declare_object_property().count(), 1);

        let sc = ont.i().sub_class_of().next().unwrap();
        let some = &sc.sup;

        let (n, o, c) = match some {
            ClassExpression::ObjectMaxCardinality {
                n,
                ope: ObjectPropertyExpression::ObjectProperty(o),
                bce,
            } => match **bce {
                ClassExpression::Class(ref c) => (n, String::from(o), String::from(c)),
                _ => {
                    panic!("1:Unexpected Class");
                }
            },
            _ => {
                panic!("2:Unexpected Class");
            }
        };

        assert!(n == &1);
        assert_eq!(o, "http://www.example.com/iri#r");
        assert_eq!(c, "http://www.example.com/iri#D")
    }

    #[test]
    fn test_exact_cardinality() {
        let ont_s = include_str!("../../ont/owl-xml/object-exact-cardinality.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        assert_eq!(ont.i().sub_class_of().count(), 1);
        assert_eq!(ont.i().declare_object_property().count(), 1);

        let sc = ont.i().sub_class_of().next().unwrap();
        let some = &sc.sup;

        let (n, o, c) = match some {
            ClassExpression::ObjectExactCardinality {
                n,
                ope: ObjectPropertyExpression::ObjectProperty(o),
                bce,
            } => match **bce {
                ClassExpression::Class(ref c) => (n, String::from(o), String::from(c)),
                _ => {
                    panic!("1:Unexpected Class");
                }
            },
            _ => {
                panic!("2:Unexpected Class");
            }
        };

        assert!(n == &1);
        assert_eq!(o, "http://www.example.com/iri#r");
        assert_eq!(c, "http://www.example.com/iri#D")
    }

    #[test]
    fn datatype_alias() {
        let ont_s = include_str!("../../ont/owl-xml/datatype-alias.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        assert_eq!(ont.i().datatype_definition().count(), 1);
        let dd = ont.i().datatype_definition().next().unwrap();

        let DatatypeDefinition { kind, range } = dd;
        {
            assert_eq!(String::from(kind), "http://www.example.com/iri#D");

            match range {
                DataRange::Datatype(real) => {
                    assert_eq!(String::from(real), "http://www.w3.org/2002/07/owl#real");
                }
                _ => {
                    panic!("Unexpected type from test");
                }
            }
        }
    }

    #[test]
    fn datatype_intersection() {
        let ont_s = include_str!("../../ont/owl-xml/datatype-intersection.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        assert_eq!(ont.i().datatype_definition().count(), 1);
    }

    #[test]
    fn datatype_union() {
        let ont_s = include_str!("../../ont/owl-xml/datatype-union.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        assert_eq!(ont.i().datatype_definition().count(), 1);
    }

    #[test]
    fn datatype_complement() {
        let ont_s = include_str!("../../ont/owl-xml/datatype-complement.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        assert_eq!(ont.i().datatype_definition().count(), 1);
    }

    #[test]
    fn datatype_oneof() {
        let ont_s = include_str!("../../ont/owl-xml/datatype-oneof.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        assert_eq!(ont.i().datatype_definition().count(), 1);
    }

    #[test]
    fn data_some() {
        let ont_s = include_str!("../../ont/owl-xml/data-some.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        assert_eq!(ont.i().sub_class_of().count(), 1);
    }

    #[test]
    fn facet_restriction() {
        let ont_s = include_str!("../../ont/owl-xml/facet-restriction.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        assert_eq!(ont.i().sub_class_of().count(), 1);
    }

    #[test]
    fn data_only() {
        let ont_s = include_str!("../../ont/owl-xml/data-only.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        let cl = &ont.i().sub_class_of().next().unwrap().sup;
        assert_eq!(ont.i().sub_class_of().count(), 1);

        assert!(matches!(
            cl,
            ClassExpression::DataAllValuesFrom { dp: _, dr: _ }
        ));
    }

    #[test]
    fn data_exact_cardinality() {
        let ont_s = include_str!("../../ont/owl-xml/data-exact-cardinality.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        let cl = &ont.i().sub_class_of().next().unwrap().sup;
        assert_eq!(ont.i().sub_class_of().count(), 1);

        assert!(matches!(
            cl,
            ClassExpression::DataExactCardinality {
                n: _n,
                dp: _dp,
                dr: _dr
            }
        ));
    }

    #[test]
    fn data_unqualified_cardinality() {
        let ont_s = include_str!("../../ont/owl-xml/data-unqualified-exact.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());
        let cl = &ont.i().sub_class_of().next().unwrap().sup;
        assert_eq!(ont.i().sub_class_of().count(), 1);

        assert!(matches!(
            cl,
            ClassExpression::DataExactCardinality {
                n: _n,
                dp: _dp,
                dr: _dr
            }
        ));
        if let ClassExpression::DataExactCardinality { n: _n, dp: _dp, dr } = cl {
            assert!(match dr {
                DataRange::Datatype(dt) => {
                    dt.is(&OWL2Datatype::Literal)
                }
                _ => false,
            });
        } else {
            panic!("Expecting DataExactCardinality");
        }
    }

    #[test]
    fn data_min_cardinality() {
        let ont_s = include_str!("../../ont/owl-xml/data-min-cardinality.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        let cl = &ont.i().sub_class_of().next().unwrap().sup;
        assert_eq!(ont.i().sub_class_of().count(), 1);

        assert!(matches!(
            cl,
            ClassExpression::DataMinCardinality {
                n: _n,
                dp: _dp,
                dr: _dr
            }
        ));
    }

    #[test]
    fn data_max_cardinality() {
        let ont_s = include_str!("../../ont/owl-xml/data-max-cardinality.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        let cl = &ont.i().sub_class_of().next().unwrap().sup;
        assert_eq!(ont.i().sub_class_of().count(), 1);

        assert!(matches!(
            cl,
            ClassExpression::DataMaxCardinality {
                n: _n,
                dp: _dp,
                dr: _dr
            }
        ));
    }

    #[test]
    fn data_has_value() {
        let ont_s = include_str!("../../ont/owl-xml/data-has-value.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        assert_eq!(1, ont.i().sub_class_of().count());
    }

    #[test]
    fn class_assertion() {
        let ont_s = include_str!("../../ont/owl-xml/class-assertion.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        assert_eq!(1, ont.i().class_assertion().count());
    }

    #[test]
    fn different_individuals() {
        let ont_s = include_str!("../../ont/owl-xml/different-individual.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        assert_eq!(1, ont.i().different_individuals().count());

        let di = ont.i().different_individuals().next().unwrap();
        assert_eq!(2, di.0.len());
    }

    #[test]
    fn annotation_with_anonymous() {
        let ont_s = include_str!("../../ont/owl-xml/ambiguous/annotation-with-anonymous.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        assert_eq!(ont.i().annotation_assertion().count(), 1);

        let _aa = ont.i().annotation_assertion().next();
    }

    #[test]
    fn type_complex() {
        let ont_s = include_str!("../../ont/owl-xml/type-complex.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        assert_eq!(1, ont.i().class_assertion().count());
        let ca = ont.i().class_assertion().next().unwrap();
        assert! {
            matches!{
                &ca.ce, ClassExpression::ObjectComplementOf(_c)
            }
        }
    }

    #[test]
    fn type_individual_datatype() {
        let ont_s = include_str!("../../ont/owl-xml/type-individual-datatype.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        assert_eq!(1, ont.i().class_assertion().count());
        let ca = ont.i().class_assertion().next().unwrap();

        assert! {
            matches!{
                &ca.ce, ClassExpression::ObjectMinCardinality{n:_, ope:_, bce:_}
            }
        };
    }

    #[test]
    fn gci_and_other_class_relations() {
        let ont_s = include_str!("../../ont/owl-xml/gci_and_other_class_relations.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        assert_eq!(ont.i().sub_class_of().count(), 1);
        let cl = ont.i().sub_class_of().next().unwrap();
        assert! {
            matches! {
                &cl.sup, ClassExpression::ObjectSomeValuesFrom{ope:_, bce:_}
            }
        }

        assert! {
            matches! {
                &cl.sub, ClassExpression::ObjectSomeValuesFrom{ope:_, bce:_}
            }
        }
    }

    #[test]
    fn swrl_basic() {
        let ont_s = include_str!("../../ont/owl-xml/swrl_basic.owx");

        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        dbg!(&ont);
        assert_eq!(ont.i().rule().count(), 1);

        let rule = ont.i().rule().next().unwrap();
        let b = Build::new_rc();
        assert_eq! {
            rule,
            &Rule{
                head:vec![Atom::ClassAtom {
                    pred: ClassExpression::Class(b.class("http://www.example.com/iri#B")),
                    arg: IArgument::Variable(b.iri("http://www.example.com/iri#x").into())
                }],
                body:vec![
                    Atom::ClassAtom {
                        pred: ClassExpression::Class(b.class("http://www.example.com/iri#A")),
                        arg: IArgument::Variable(b.iri("http://www.example.com/iri#x").into())
                    }]
            }
        }
    }

    #[test]
    fn swrl_two_variables() {
        let ont_s = include_str!("../../ont/owl-xml/swrl_two_variables.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        let rule = ont.i().rule().next().unwrap();
        assert_eq!(2, rule.head.len());
    }

    #[test]
    fn swrl_class_expression() {
        let ont_s = include_str!("../../ont/owl-xml/swrl_class_expression.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        let rule = ont.i().rule().next().unwrap();
        assert! {
            matches!{
                rule.head[0],
                Atom::ClassAtom{pred:ClassExpression::ObjectIntersectionOf(_), arg:_}
            }
        };
    }

    #[test]
    fn swrl_object_property() {
        let ont_s = include_str!("../../ont/owl-xml/swrl_object_property_atom.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        let rule = ont.i().rule().next().unwrap();
        assert!(matches!(rule.head[0], Atom::ObjectPropertyAtom { .. }));
    }

    #[test]
    fn swrl_literal() {
        let ont_s = include_str!("../../ont/owl-xml/swrl_literal.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        let rule = ont.i().rule().next().unwrap();
        if let Atom::DataPropertyAtom {
            args: (_, ref darg),
            ..
        } = rule.head[0]
        {
            assert! {
                matches!{
                    darg,
                    DArgument::Literal(Literal::Simple{literal:s}) if s == "Literal String"

                }
            }
        } else {
            assert!(false);
        }
    }

    #[test]
    fn swrl_individual() {
        let ont_s = include_str!("../../ont/owl-xml/swrl_individual.owx");
        let (ont, _) = read_ok(&mut ont_s.as_bytes());

        let rule = ont.i().rule().next().unwrap();
        dbg!(rule);
        assert!(matches!(
            rule.head[0],
            Atom::ClassAtom {
                arg: IArgument::Individual(Individual::Named(_)),
                ..
            }
        ));
        assert!(matches!(
            rule.body[0],
            Atom::ClassAtom {
                arg: IArgument::Individual(Individual::Anonymous(_)),
                ..
            }
        ));
    }

    #[test]
    fn swrl_different_individual() {
        let ont_s = include_str!("../../ont/owl-xml/swrl_different_individuals.owx");

        let (_ont, _) = read_ok(&mut ont_s.as_bytes());
    }

    #[test]
    fn swrl_same_individual() {
        let ont_s = include_str!("../../ont/owl-xml/swrl_same_individual.owx");

        let (_ont, _) = read_ok(&mut ont_s.as_bytes());
    }

    #[test]
    fn swrl_built_in() {
        let ont_s = include_str!("../../ont/owl-xml/swrl_built_in.owx");

        let (_ont, _) = read_ok(&mut ont_s.as_bytes());
    }

    #[test]
    fn swrl_data_range() {
        let ont_s = include_str!("../../ont/owl-xml/swrl_data_range.owx");

        let (_ont, _) = read_ok(&mut ont_s.as_bytes());
    }

    #[test]
    fn family() {
        let ont_s = include_str!("../../ont/owl-xml/manual/family.owx");
        let (_, _) = read_ok(&mut ont_s.as_bytes());
    }

    #[test]
    fn does_read_terminate() {
        let empty = "".to_string();
        let r = read(&mut empty.as_bytes());

        assert!(r.is_err());
    }

    #[test]
    fn does_read_dc_terms_terminate() {
        let ont_s = include_str!("../../ont/owl-xml/manual/terms_short.owx");
        let r = read(&mut ont_s.as_bytes());

        assert!(r.is_err());
    }
}
