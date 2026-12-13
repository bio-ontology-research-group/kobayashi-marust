use curie::PrefixMapping;
use quick_xml::name::ResolveResult;
use quick_xml::name::ResolveResult::Bound;

use crate::error::*;
use crate::io::ParserConfiguration;
use crate::model::*;
use crate::vocab::Facet;
use crate::vocab::Namespace::*;
use crate::vocab::OWL;
use crate::vocab::OWL2Datatype;

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::io::BufRead;

use quick_xml::NsReader;
use quick_xml::events::BytesEnd;
use quick_xml::events::BytesStart;
use quick_xml::events::Event;

const MAX_ENTITY_DECLS: usize = 4096;
const MAX_ENTITY_DEPTH: usize = 32;
const MAX_EXPANSIONS_PER_VALUE: usize = 10_000;
const MAX_TOTAL_NESTED_EXPANSIONS: usize = 100_000;
const MAX_EXPANDED_VALUE_BYTES: usize = 16 * 1024 * 1024;
const MAX_TOTAL_ADDED_BYTES: usize = 64 * 1024 * 1024;

#[derive(Clone, Debug, PartialEq, Eq)]
enum EntityDecl {
    /// Internal general entity replacement text, constructed per XML 1.0 §2.11
    /// and §4.5 (character references expanded at declaration time, general
    /// entity references bypassed verbatim).
    Internal(String),
    /// External general entity (`SYSTEM`/`PUBLIC`): never fetched; any use is
    /// refused with an error.
    External,
}

#[derive(Default)]
struct EntityBudget {
    nested_expansions: usize,
    total_added_bytes: usize,
}

struct Read<'a, A: ForIRI, R>
where
    R: BufRead,
{
    build: &'a Build<A>,
    mapping: PrefixMapping,
    base_stack: Vec<Option<oxiri::Iri<String>>>,
    empty_base: Option<oxiri::Iri<String>>,
    last_was_empty: bool,
    entities: BTreeMap<String, EntityDecl>,
    entity_budget: EntityBudget,
    reader: NsReader<R>,
}

impl<'a, A: ForIRI, R: BufRead> Read<'a, A, R> {
    fn stack_base(&self) -> Option<&oxiri::Iri<String>> {
        self.base_stack.last().and_then(Option::as_ref)
    }

    fn current_base(&self) -> Option<&oxiri::Iri<String>> {
        self.empty_base.as_ref().or_else(|| self.stack_base())
    }

    fn set_current_base(&mut self, base: oxiri::Iri<String>) {
        if self.last_was_empty {
            self.empty_base = Some(base);
        } else if let Some(top) = self.base_stack.last_mut() {
            *top = Some(base);
        } else {
            self.base_stack.push(Some(base));
        }
    }

    fn expand_text(&mut self, raw: &str) -> Result<String, HornedError> {
        let pos = self.reader.buffer_position();
        expand_xml_value(raw, false, &self.entities, &mut self.entity_budget, pos)
    }

    fn expand_attr(&mut self, raw: &str) -> Result<String, HornedError> {
        let pos = self.reader.buffer_position();
        expand_xml_value(raw, true, &self.entities, &mut self.entity_budget, pos)
    }

    fn get_attr_value_str(
        &mut self,
        event: &BytesStart,
        attr_key: &[u8],
    ) -> Result<Option<String>, HornedError> {
        let Some(raw_bytes) = get_attr_value_bytes(event, attr_key)? else {
            return Ok(None);
        };
        let decoded = self
            .reader
            .decoder()
            .decode(&raw_bytes)
            .map_err(|err| HornedError::ParserError(Box::new(err), Location::Unknown))?
            .into_owned();
        self.expand_attr(&decoded).map(Some)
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
        match ev {
            Event::DocType(d) => {
                let pos = self.reader.buffer_position();
                let decoded = self
                    .reader
                    .decoder()
                    .decode(d.as_ref())
                    .map_err(|err| HornedError::ParserError(Box::new(err), Location::Unknown))?
                    .into_owned();
                parse_doctype_entities(&decoded, &mut self.entities, pos)?;
            }
            Event::Start(e) => {
                let next_base = match self.get_attr_value_str(e, b"xml:base")? {
                    Some(raw_base) if !raw_base.is_empty() => Some(self.resolve_xml_base(&raw_base)?),
                    _ => self.stack_base().cloned(),
                };
                self.base_stack.push(next_base);
            }
            Event::Empty(e) => {
                self.last_was_empty = true;
                if let Some(raw_base) = self.get_attr_value_str(e, b"xml:base")? {
                    if !raw_base.is_empty() {
                        self.empty_base = Some(self.resolve_xml_base(&raw_base)?);
                    }
                }
            }
            Event::End(_) => {
                self.base_stack.pop();
            }
            _ => {}
        }
        Ok(())
    }

    fn read_owl_event_into<'b>(
        &mut self,
        buf: &'b mut Vec<u8>,
    ) -> Result<(bool, Event<'b>), HornedError> {
        self.empty_base = None;
        self.last_was_empty = false;
        let (in_owl, ev) = {
            let (ns, ev) = self.reader.read_resolved_event_into(buf)?;
            (is_owl(&ns), ev)
        };
        self.handle_event_state(&ev)?;
        Ok((in_owl, ev))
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

/// XML 1.0 Fifth Edition §2.2 [2] `Char`.
fn is_xml10_char(code: u32) -> bool {
    matches!(
        code,
        0x09 | 0x0A | 0x0D | 0x20..=0xD7FF | 0xE000..=0xFFFD | 0x10000..=0x10FFFF
    )
}

/// XML 1.0 Fifth Edition §2.3 [4] `NameStartChar`.
fn is_xml_name_start_char(c: char) -> bool {
    let code = c as u32;
    matches!(
        code,
        0x3A // ':'
            | 0x41..=0x5A // A-Z
            | 0x5F // '_'
            | 0x61..=0x7A // a-z
            | 0xC0..=0xD6
            | 0xD8..=0xF6
            | 0xF8..=0x2FF
            | 0x370..=0x37D
            | 0x37F..=0x1FFF
            | 0x200C..=0x200D
            | 0x2070..=0x218F
            | 0x2C00..=0x2FEF
            | 0x3001..=0xD7FF
            | 0xF900..=0xFDCF
            | 0xFDF0..=0xFFFD
            | 0x10000..=0xEFFFF
    )
}

/// XML 1.0 Fifth Edition §2.3 [4a] `NameChar`.
fn is_xml_name_char(c: char) -> bool {
    is_xml_name_start_char(c)
        || matches!(
            c as u32,
            0x2D // '-'
                | 0x2E // '.'
                | 0x30..=0x39 // 0-9
                | 0xB7
                | 0x0300..=0x036F
                | 0x203F..=0x2040
        )
}

fn is_xml_name(s: &str) -> bool {
    let mut chars = s.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    is_xml_name_start_char(first) && chars.all(is_xml_name_char)
}

fn is_xml_space(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\r' | b'\n')
}

/// Validate all raw characters against XML 1.0 §2.2 [2] and normalize line
/// endings (`\r\n` and standalone `\r` -> `\n`) per XML 1.0 §2.11.
fn normalize_xml_eol_and_check_chars(raw: &str, pos: u64) -> Result<Cow<'_, str>, HornedError> {
    for ch in raw.chars() {
        if !is_xml10_char(ch as u32) {
            return Err(invalid!(
                "Illegal XML 1.0 character U+{:04X} at {pos}",
                ch as u32
            ));
        }
    }
    if !raw.as_bytes().contains(&b'\r') {
        return Ok(Cow::Borrowed(raw));
    }
    let mut out = String::with_capacity(raw.len());
    let mut chars = raw.chars().peekable();
    while let Some(ch) = chars.next() {
        if ch == '\r' {
            if chars.peek() == Some(&'\n') {
                chars.next();
            }
            out.push('\n');
        } else {
            out.push(ch);
        }
    }
    Ok(Cow::Owned(out))
}

/// Parse an XML 1.0 §4.1 [66] character reference body (starting with `#`,
/// without leading `&` or trailing `;`) into its validated XML 1.0 `char`.
fn parse_xml_char_ref(ref_name: &str, pos: u64) -> Result<char, HornedError> {
    let code = if let Some(hex) = ref_name.strip_prefix("#x") {
        if hex.is_empty() || !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err(invalid!(
                "Invalid hex character reference `&{ref_name};` at {pos}"
            ));
        }
        u32::from_str_radix(hex, 16)
            .map_err(|_| invalid!("Invalid hex character reference `&{ref_name};` at {pos}"))?
    } else if let Some(dec) = ref_name.strip_prefix('#') {
        if dec.is_empty() || !dec.bytes().all(|b| b.is_ascii_digit()) {
            return Err(invalid!(
                "Invalid decimal character reference `&{ref_name};` at {pos}"
            ));
        }
        dec.parse::<u32>()
            .map_err(|_| invalid!("Invalid decimal character reference `&{ref_name};` at {pos}"))?
    } else {
        return Err(invalid!(
            "Invalid character reference `&{ref_name};` at {pos}"
        ));
    };
    if !is_xml10_char(code) {
        return Err(invalid!(
            "Illegal XML 1.0 character code `&{ref_name};` at {pos}"
        ));
    }
    char::from_u32(code)
        .ok_or_else(|| invalid!("Invalid XML character code `&{ref_name};` at {pos}"))
}

/// Construct internal entity replacement text per XML 1.0 §4.5: character
/// references are expanded immediately at declaration time, general entity
/// references (`&Name;`) are bypassed verbatim (after syntax validation), and
/// `%` (illegal/PE reference in internal subset EntityValue) is refused.
fn build_entity_replacement_text(raw_val: &str, pos: u64) -> Result<String, HornedError> {
    let mut out = String::with_capacity(raw_val.len());
    let mut rest = raw_val;
    while !rest.is_empty() {
        let next_special = rest.find(['&', '%']);
        let Some(idx) = next_special else {
            out.push_str(rest);
            break;
        };
        out.push_str(&rest[..idx]);
        let ch = rest.as_bytes()[idx];
        if ch == b'%' {
            return Err(invalid!(
                "Parameter entity reference or bare `%` is forbidden in DTD internal subset entity value at {pos}"
            ));
        }
        let after_amp = &rest[idx + 1..];
        let Some(semi) = after_amp.find(';') else {
            return Err(invalid!(
                "Malformed XML reference in DTD entity value at {pos}"
            ));
        };
        let ref_name = &after_amp[..semi];
        if ref_name.starts_with('#') {
            out.push(parse_xml_char_ref(ref_name, pos)?);
        } else if is_xml_name(ref_name) {
            out.push('&');
            out.push_str(ref_name);
            out.push(';');
        } else {
            return Err(invalid!(
                "Malformed XML entity reference `&{ref_name};` in DTD entity value at {pos}"
            ));
        }
        rest = &after_amp[semi + 1..];
    }
    Ok(out)
}

/// Parse internal general entity declarations from a `<!DOCTYPE ... [...]>`
/// internal subset per XML 1.0 §2.8, §4.2, and §4.5. External subsets and
/// external entities are never fetched; first declaration wins; parameter
/// entity references in the internal subset are refused.
fn parse_doctype_entities(
    raw_doctype: &str,
    entities: &mut BTreeMap<String, EntityDecl>,
    pos: u64,
) -> Result<(), HornedError> {
    let norm = normalize_xml_eol_and_check_chars(raw_doctype, pos)?;
    let bytes = norm.as_bytes();
    let n = bytes.len();
    let mut i = 0usize;

    // Scan top-level DOCTYPE header until `[` (ignoring quoted strings in SYSTEM/PUBLIC).
    while i < n {
        match bytes[i] {
            b'"' | b'\'' => {
                let q = bytes[i];
                i += 1;
                while i < n && bytes[i] != q {
                    i += 1;
                }
                if i >= n {
                    return Err(invalid!("Unterminated quoted string in DOCTYPE at {pos}"));
                }
                i += 1;
            }
            b'[' => {
                i += 1;
                break;
            }
            _ => i += 1,
        }
    }
    if i >= n {
        return Ok(());
    }

    let skip_ws = |idx: &mut usize| {
        while *idx < n && is_xml_space(bytes[*idx]) {
            *idx += 1;
        }
    };
    let read_quoted = |idx: &mut usize| -> Result<&str, HornedError> {
        if *idx >= n || (bytes[*idx] != b'"' && bytes[*idx] != b'\'') {
            return Err(invalid!("Expected quoted string in DTD declaration at {pos}"));
        }
        let q = bytes[*idx];
        *idx += 1;
        let start = *idx;
        while *idx < n && bytes[*idx] != q {
            *idx += 1;
        }
        if *idx >= n {
            return Err(invalid!("Unterminated quoted string in DTD declaration at {pos}"));
        }
        let val = &norm[start..*idx];
        *idx += 1;
        Ok(val)
    };
    let skip_decl_to_gt = |idx: &mut usize| -> Result<(), HornedError> {
        while *idx < n {
            match bytes[*idx] {
                b'"' | b'\'' => {
                    let _ = read_quoted(idx)?;
                }
                b'>' => {
                    *idx += 1;
                    return Ok(());
                }
                _ => *idx += 1,
            }
        }
        Err(invalid!("Unterminated DTD markup declaration at {pos}"))
    };

    while i < n {
        skip_ws(&mut i);
        if i >= n {
            return Err(invalid!("Unterminated DOCTYPE internal subset at {pos}"));
        }
        if bytes[i] == b']' {
            return Ok(());
        }
        if norm[i..].starts_with("<!--") {
            let Some(rel) = norm[i + 4..].find("-->") else {
                return Err(invalid!("Unterminated comment in DOCTYPE at {pos}"));
            };
            i += 4 + rel + 3;
            continue;
        }
        if norm[i..].starts_with("<?") {
            let Some(rel) = norm[i + 2..].find("?>") else {
                return Err(invalid!("Unterminated PI in DOCTYPE at {pos}"));
            };
            i += 2 + rel + 2;
            continue;
        }
        if bytes[i] == b'%' {
            return Err(invalid!(
                "Parameter entity references in DTD internal subset are not supported at {pos}"
            ));
        }
        if norm[i..].starts_with("<!ENTITY")
            && bytes.get(i + 8).is_some_and(|&b| is_xml_space(b))
        {
            i += 8;
            skip_ws(&mut i);
            if i < n && bytes[i] == b'%' && bytes.get(i + 1).is_some_and(|&b| is_xml_space(b)) {
                // Parameter entity declaration: skip safely; any `%name;` reference
                // in the internal subset is rejected above.
                i += 1;
                skip_decl_to_gt(&mut i)?;
                continue;
            }
            let name_start = i;
            while i < n && !is_xml_space(bytes[i]) && bytes[i] != b'>' {
                i += 1;
            }
            let name = &norm[name_start..i];
            if !is_xml_name(name) {
                return Err(invalid!(
                    "Invalid entity name `{name}` in DTD declaration at {pos}"
                ));
            }
            let ws_before = i;
            skip_ws(&mut i);
            if i == ws_before || i >= n {
                return Err(invalid!(
                    "Malformed DTD ENTITY declaration for `{name}` at {pos}"
                ));
            }
            let decl = if bytes[i] == b'"' || bytes[i] == b'\'' {
                let raw_val = read_quoted(&mut i)?;
                skip_ws(&mut i);
                if bytes.get(i) != Some(&b'>') {
                    return Err(invalid!(
                        "Expected `>` closing DTD ENTITY `{name}` at {pos}"
                    ));
                }
                i += 1;
                let replacement = build_entity_replacement_text(raw_val, pos)?;
                EntityDecl::Internal(replacement)
            } else if norm[i..].starts_with("SYSTEM")
                && bytes.get(i + 6).is_some_and(|&b| is_xml_space(b))
            {
                i += 6;
                skip_ws(&mut i);
                let _sys_lit = read_quoted(&mut i)?;
                skip_ws(&mut i);
                if norm[i..].starts_with("NDATA")
                    && bytes.get(i + 5).is_some_and(|&b| is_xml_space(b))
                {
                    i += 5;
                    skip_ws(&mut i);
                    while i < n && !is_xml_space(bytes[i]) && bytes[i] != b'>' {
                        i += 1;
                    }
                    skip_ws(&mut i);
                }
                if bytes.get(i) != Some(&b'>') {
                    return Err(invalid!(
                        "Expected `>` closing external DTD ENTITY `{name}` at {pos}"
                    ));
                }
                i += 1;
                EntityDecl::External
            } else if norm[i..].starts_with("PUBLIC")
                && bytes.get(i + 6).is_some_and(|&b| is_xml_space(b))
            {
                i += 6;
                skip_ws(&mut i);
                let _pub_lit = read_quoted(&mut i)?;
                skip_ws(&mut i);
                let _sys_lit = read_quoted(&mut i)?;
                skip_ws(&mut i);
                if norm[i..].starts_with("NDATA")
                    && bytes.get(i + 5).is_some_and(|&b| is_xml_space(b))
                {
                    i += 5;
                    skip_ws(&mut i);
                    while i < n && !is_xml_space(bytes[i]) && bytes[i] != b'>' {
                        i += 1;
                    }
                    skip_ws(&mut i);
                }
                if bytes.get(i) != Some(&b'>') {
                    return Err(invalid!(
                        "Expected `>` closing external DTD ENTITY `{name}` at {pos}"
                    ));
                }
                i += 1;
                EntityDecl::External
            } else {
                return Err(invalid!(
                    "Malformed DTD ENTITY definition for `{name}` at {pos}"
                ));
            };
            // XML 1.0 §4.2 & §4.6: predefined entities retain their fixed meaning,
            // and for all other entities the first declaration is binding.
            if !matches!(name, "amp" | "lt" | "gt" | "quot" | "apos")
                && !entities.contains_key(name)
            {
                if entities.len() >= MAX_ENTITY_DECLS {
                    return Err(invalid!(
                        "DTD entity declaration limit ({MAX_ENTITY_DECLS}) exceeded at {pos}"
                    ));
                }
                entities.insert(name.to_string(), decl);
            }
            continue;
        }
        if (norm[i..].starts_with("<!ELEMENT")
            && bytes.get(i + 9).is_some_and(|&b| is_xml_space(b)))
            || (norm[i..].starts_with("<!ATTLIST")
                && bytes.get(i + 9).is_some_and(|&b| is_xml_space(b)))
            || (norm[i..].starts_with("<!NOTATION")
                && bytes.get(i + 10).is_some_and(|&b| is_xml_space(b)))
        {
            skip_decl_to_gt(&mut i)?;
            continue;
        }
        return Err(invalid!(
            "Unsupported or malformed declaration in DOCTYPE internal subset at {pos}"
        ));
    }
    Err(invalid!("Unterminated DOCTYPE internal subset at {pos}"))
}

/// Normalize line breaks (XML 1.0 §2.11), validate XML 1.0 §2.2 characters,
/// apply attribute-value whitespace normalization (§3.3.3 when `is_attr`),
/// and expand predefined entities, character references (§4.1), and internal
/// general DTD entities (§4.4-4.6) with recursion checks and hard budgets.
fn expand_xml_value(
    raw: &str,
    is_attr: bool,
    entities: &BTreeMap<String, EntityDecl>,
    budget: &mut EntityBudget,
    pos: u64,
) -> Result<String, HornedError> {
    let norm = normalize_xml_eol_and_check_chars(raw, pos)?;
    if !norm.contains('&')
        && !(is_attr && norm.bytes().any(|b| matches!(b, b'\t' | b'\n' | b'\r' | b'<')))
    {
        return Ok(norm.into_owned());
    }
    let mut out = String::with_capacity(norm.len());
    let mut active: Vec<&str> = Vec::new();
    let mut local_expansions = 0usize;
    expand_xml_recursive(
        &norm,
        is_attr,
        false,
        entities,
        budget,
        &mut active,
        &mut local_expansions,
        &mut out,
        pos,
    )?;
    Ok(out)
}

#[allow(clippy::too_many_arguments)]
fn expand_xml_recursive<'e>(
    src: &str,
    is_attr: bool,
    from_entity: bool,
    entities: &'e BTreeMap<String, EntityDecl>,
    budget: &mut EntityBudget,
    active: &mut Vec<&'e str>,
    local_expansions: &mut usize,
    out: &mut String,
    pos: u64,
) -> Result<(), HornedError> {
    let mut rest = src;
    while !rest.is_empty() {
        let next_idx = if is_attr {
            rest.find(['&', '<', '\t', '\n', '\r'])
        } else if from_entity {
            rest.find(['&', '<'])
        } else {
            rest.find('&')
        };
        let Some(idx) = next_idx else {
            if out.len().saturating_add(rest.len()) > MAX_EXPANDED_VALUE_BYTES {
                return Err(invalid!(
                    "XML entity expansion byte budget exceeded at {pos}"
                ));
            }
            out.push_str(rest);
            break;
        };
        if idx > 0 {
            if out.len().saturating_add(idx) > MAX_EXPANDED_VALUE_BYTES {
                return Err(invalid!(
                    "XML entity expansion byte budget exceeded at {pos}"
                ));
            }
            out.push_str(&rest[..idx]);
        }
        let b = rest.as_bytes()[idx];
        match b {
            b'<' => {
                if is_attr {
                    return Err(invalid!(
                        "Illegal `<` in XML attribute value at {pos}"
                    ));
                }
                return Err(invalid!(
                    "Illegal `<` markup inside XML entity replacement text at {pos}"
                ));
            }
            b'\t' | b'\n' | b'\r' => {
                if out.len() + 1 > MAX_EXPANDED_VALUE_BYTES {
                    return Err(invalid!(
                        "XML entity expansion byte budget exceeded at {pos}"
                    ));
                }
                out.push(' ');
                rest = &rest[idx + 1..];
            }
            b'&' => {
                let after_amp = &rest[idx + 1..];
                let Some(semi) = after_amp.find(';') else {
                    return Err(invalid!(
                        "Malformed XML entity reference at {pos}"
                    ));
                };
                let ref_name = &after_amp[..semi];
                if ref_name.is_empty() || ref_name.contains(['&', '<']) {
                    return Err(invalid!(
                        "Malformed XML entity reference `&{ref_name};` at {pos}"
                    ));
                }
                match ref_name {
                    "amp" => out.push('&'),
                    "lt" => out.push('<'),
                    "gt" => out.push('>'),
                    "quot" => out.push('"'),
                    "apos" => out.push('\''),
                    _ if ref_name.starts_with('#') => {
                        // XML 1.0 §3.3.3: character references append the
                        // referenced character directly without whitespace
                        // folding (so `&#10;`, `&#13;`, `&#9;` stay intact).
                        out.push(parse_xml_char_ref(ref_name, pos)?);
                    }
                    _ => {
                        if !is_xml_name(ref_name) {
                            return Err(invalid!(
                                "Malformed XML entity reference `&{ref_name};` at {pos}"
                            ));
                        }
                        let Some((stored_key, decl)) = entities.get_key_value(ref_name) else {
                            return Err(invalid!(
                                "Undefined XML entity reference `&{ref_name};` at {pos}"
                            ));
                        };
                        let repl = match decl {
                            EntityDecl::External => {
                                return Err(invalid!(
                                    "External XML entity reference `&{ref_name};` is not supported at {pos}"
                                ));
                            }
                            EntityDecl::Internal(s) => s.as_str(),
                        };
                        if active.iter().any(|&a| a == ref_name) {
                            return Err(invalid!(
                                "Recursive XML entity reference `&{ref_name};` at {pos}"
                            ));
                        }
                        if active.len() >= MAX_ENTITY_DEPTH {
                            return Err(invalid!(
                                "XML entity expansion depth limit ({MAX_ENTITY_DEPTH}) exceeded at {pos}"
                            ));
                        }
                        *local_expansions += 1;
                        if *local_expansions > MAX_EXPANSIONS_PER_VALUE {
                            return Err(invalid!(
                                "XML entity expansion count budget ({MAX_EXPANSIONS_PER_VALUE}) exceeded at {pos}"
                            ));
                        }
                        if !active.is_empty() {
                            budget.nested_expansions += 1;
                            if budget.nested_expansions > MAX_TOTAL_NESTED_EXPANSIONS {
                                return Err(invalid!(
                                    "XML nested entity expansion budget ({MAX_TOTAL_NESTED_EXPANSIONS}) exceeded at {pos}"
                                ));
                            }
                        }
                        let before_len = out.len();
                        active.push(stored_key.as_str());
                        expand_xml_recursive(
                            repl,
                            is_attr,
                            true,
                            entities,
                            budget,
                            active,
                            local_expansions,
                            out,
                            pos,
                        )?;
                        active.pop();
                        let added = out
                            .len()
                            .saturating_sub(before_len)
                            .saturating_sub(ref_name.len() + 2);
                        budget.total_added_bytes = budget.total_added_bytes.saturating_add(added);
                        if budget.total_added_bytes > MAX_TOTAL_ADDED_BYTES {
                            return Err(invalid!(
                                "XML entity expansion total byte budget exceeded at {pos}"
                            ));
                        }
                    }
                }
                if out.len() > MAX_EXPANDED_VALUE_BYTES {
                    return Err(invalid!(
                        "XML entity expansion byte budget exceeded at {pos}"
                    ));
                }
                rest = &after_amp[semi + 1..];
            }
            _ => unreachable!(),
        }
    }
    Ok(())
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
    let reader: NsReader<R> = NsReader::from_reader(bufread);
    let mut ont: O = Default::default();
    let mapping = PrefixMapping::default();
    let mut buf = Vec::new();

    let mut r = Read {
        reader,
        build,
        mapping,
        base_stack: Vec::new(),
        empty_base: None,
        last_was_empty: false,
        entities: BTreeMap::new(),
        entity_budget: EntityBudget::default(),
    };

    loop {
        match r.read_owl_event_into(&mut buf)? {
            (true, Event::Start(ref e)) | (true, Event::Empty(ref e)) => {
                match e.local_name().as_ref() {
                    b"Ontology" => {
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
                        ont.insert(Import(IRI::from_xml(&mut r, b"Import")?));
                    }
                    _ => {
                        let aa = AnnotatedComponent::from_start(&mut r, e)?;
                        ont.insert(aa);
                    }
                }
            }
            (in_owl, Event::End(ref e)) if is_owl_name(in_owl, e, b"Ontology") => {
                break;
            }
            // this initially was in `read_event`.
            (_, Event::Eof) => {
                return Err(error_eof(&r));
            }
            _ => {}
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
    Ok(r.get_attr_value_str(event, iri_attr)?.map(|st| {
        let x = resolve_full_iri(r, Cow::Owned(st));
        r.build.iri(x)
    }))
}

/// Returns, if present, the abbreviated IRI included in the given attribute,
/// expanded via declared `<Prefix>` mappings.
fn get_abbreviated_iri_value_for<A: ForIRI, R: BufRead>(
    r: &mut Read<A, R>,
    event: &BytesStart,
    iri_attr: &[u8],
) -> Result<Option<IRI<A>>, HornedError> {
    match r.get_attr_value_str(event, iri_attr)? {
        Some(st) => {
            let x = expand_abbreviated_iri(r, Cow::Owned(st))?;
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

fn is_owl(res: &ResolveResult) -> bool {
    if let Bound(ns) = res {
        ns.as_ref() == OWL.as_bytes()
    } else {
        false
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
                        let decoded = r.reader.decoder().decode(t.as_ref())?.into_owned();
                        let unescaped = r.expand_text(&decoded)?;
                        literal.push_str(&unescaped);
                    }
                    Event::CData(ref c) => {
                        let decoded = r.reader.decoder().decode(c.as_ref())?.into_owned();
                        let pos = r.reader.buffer_position();
                        let norm = normalize_xml_eol_and_check_chars(&decoded, pos)?;
                        literal.push_str(&norm);
                    }
                    Event::Eof => return Err(error_eof(r)),
                    _ => {}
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
            _ => {}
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
                _ =>{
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
                _ =>{}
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
            _ => {}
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
            _ => {}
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
            _ => {}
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
                            let decoded = r.reader.decoder().decode(t.as_ref())?.into_owned();
                            let unescaped = r.expand_text(&decoded)?;
                            text.push_str(&unescaped);
                        }
                        (_, Event::CData(ref c)) => {
                            let decoded = r.reader.decoder().decode(c.as_ref())?.into_owned();
                            let pos = r.reader.buffer_position();
                            let norm = normalize_xml_eol_and_check_chars(&decoded, pos)?;
                            text.push_str(&norm);
                        }
                        (in_owl, Event::End(ref e))
                            if is_owl_name(in_owl, e, end) =>
                        {
                            break;
                        }
                        (_, Event::Eof) => {
                            return Err(error_eof(r));
                        }
                        _ => {}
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
