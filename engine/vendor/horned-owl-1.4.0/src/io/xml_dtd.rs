//! Shared fail-closed XML 1.0 DTD entity parser, character/normalization
//! checks, and DoS expansion budgets used by both the OWL/XML and RDF/XML
//! readers.
//!
//! Supported DTD subset (strictly):
//! - At most one `<!DOCTYPE Name>` or `<!DOCTYPE Name [ ... ]>` in the prolog,
//!   with no external subset (`SYSTEM`/`PUBLIC`) and no trailing content after `]`.
//! - Inside `[ ... ]`: comments (valid XML 1.0 §2.5, no `--`), processing
//!   instructions (valid target name, not `xml`), and internal general
//!   `<!ENTITY name "value">` declarations whose replacement text is character
//!   data only (no raw `<` after XML 1.0 §4.5 declaration-time character
//!   reference expansion and nested general-entity expansion).
//!
//! Refused with a clear error:
//! - Entity replacement text containing `<` markup.
//! - `<!ATTLIST>`, `<!ELEMENT>`, `<!NOTATION>`, conditional sections, or any
//!   unrecognized declaration.
//! - Parameter entity declarations (`<!ENTITY % ...>`) and `%...;` references.
//! - External subsets (`SYSTEM`/`PUBLIC`) and external entities.
//! - Duplicate or post-root `<!DOCTYPE>`, trailing tokens after `]`, bad
//!   comments (`--`), illegal XML 1.0 §2.2 characters, or `]]>` in text.
//! - Any entity expansion exceeding the hard DoS budgets below.

use crate::error::*;
use std::borrow::Cow;
use std::collections::BTreeMap;
use std::io::{self, BufRead, Read};

pub(crate) const MAX_ENTITY_DECLS: usize = 4096;
pub(crate) const MAX_ENTITY_DEPTH: usize = 32;
pub(crate) const MAX_EXPANSIONS_PER_VALUE: usize = 10_000;
pub(crate) const MAX_TOTAL_NESTED_EXPANSIONS: usize = 100_000;
pub(crate) const MAX_EXPANDED_VALUE_BYTES: usize = 16 * 1024 * 1024;
pub(crate) const MAX_TOTAL_ADDED_BYTES: usize = 64 * 1024 * 1024;
pub(crate) const MAX_PROLOG_BYTES: usize = 4 * 1024 * 1024;

#[derive(Default)]
pub(crate) struct EntityBudget {
    pub(crate) nested_expansions: usize,
    pub(crate) total_added_bytes: usize,
}

/// Pre-computed expansion cost for one declared internal general entity.
#[derive(Clone, Copy, Debug)]
pub(crate) struct EntityUsageStats {
    added_bytes: usize,
    nested_expansions: usize,
    direct_expansions: usize,
}

/// XML 1.0 Fifth Edition §2.2 [2] `Char`.
pub(crate) fn is_xml10_char(code: u32) -> bool {
    matches!(
        code,
        0x09 | 0x0A | 0x0D | 0x20..=0xD7FF | 0xE000..=0xFFFD | 0x10000..=0x10FFFF
    )
}

/// XML 1.0 Fifth Edition §2.3 [4] `NameStartChar`.
pub(crate) fn is_xml_name_start_char(c: char) -> bool {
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
pub(crate) fn is_xml_name_char(c: char) -> bool {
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

pub(crate) fn is_xml_name(s: &str) -> bool {
    let mut chars = s.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    is_xml_name_start_char(first) && chars.all(is_xml_name_char)
}

pub(crate) fn is_xml_space(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\r' | b'\n')
}

/// Validate all raw characters against XML 1.0 §2.2 [2] and normalize line
/// endings (`\r\n` and standalone `\r` -> `\n`) per XML 1.0 §2.11.
pub(crate) fn normalize_xml_eol_and_check_chars(
    raw: &str,
    pos: u64,
) -> Result<Cow<'_, str>, HornedError> {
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

/// Validate an XML 1.0 §2.5 [15] comment body (between `<!--` and `-->`).
pub(crate) fn check_xml_comment_body(body: &str, pos: u64) -> Result<(), HornedError> {
    let norm = normalize_xml_eol_and_check_chars(body, pos)?;
    if norm.contains("--") || norm.ends_with('-') {
        return Err(invalid!("Illegal `--` inside XML comment at {pos}"));
    }
    Ok(())
}

/// Validate an XML 1.0 §2.6 processing instruction content (between `<?` and `?>`).
pub(crate) fn check_xml_pi_content(content: &str, pos: u64) -> Result<(), HornedError> {
    let norm = normalize_xml_eol_and_check_chars(content, pos)?;
    let target_end = norm
        .as_bytes()
        .iter()
        .position(|&b| is_xml_space(b))
        .unwrap_or(norm.len());
    let target = &norm[..target_end];
    if !is_xml_name(target) || target.eq_ignore_ascii_case("xml") {
        return Err(invalid!(
            "Invalid XML processing instruction target `{target}` at {pos}"
        ));
    }
    Ok(())
}

/// Parse an XML 1.0 §4.1 [66] character reference body (starting with `#`,
/// without leading `&` or trailing `;`) into its validated XML 1.0 `char`.
pub(crate) fn parse_xml_char_ref(ref_name: &str, pos: u64) -> Result<char, HornedError> {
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

/// Construct internal general entity replacement text per XML 1.0 §4.5:
/// character references are expanded immediately at declaration time, general
/// entity references (`&Name;`) are bypassed verbatim (after syntax validation),
/// `%` is refused, and any raw `<` (markup) in the replacement text is refused.
fn build_entity_replacement_text(raw_val: &str, pos: u64) -> Result<String, HornedError> {
    let mut out = String::with_capacity(raw_val.len());
    let mut rest = raw_val;
    while !rest.is_empty() {
        let next_special = rest.find(['&', '%', '<']);
        let Some(idx) = next_special else {
            out.push_str(rest);
            break;
        };
        out.push_str(&rest[..idx]);
        let ch = rest.as_bytes()[idx];
        if ch == b'<' {
            return Err(invalid!(
                "DTD entity replacement text containing `<` markup is not supported at {pos}"
            ));
        }
        if ch == b'%' {
            return Err(invalid!(
                "Parameter entity reference or bare `%` is not supported in DTD entity value at {pos}"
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
            let decoded = parse_xml_char_ref(ref_name, pos)?;
            if decoded == '<' {
                return Err(invalid!(
                    "DTD entity replacement text containing `<` markup (`&{ref_name};`) is not supported at {pos}"
                ));
            }
            out.push(decoded);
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

/// Strictly parse internal general character-data-only entity declarations from
/// a `<!DOCTYPE ...>` payload. Refuses external subsets (`SYSTEM`/`PUBLIC`),
/// external entities, parameter entities, `<!ATTLIST>`, `<!ELEMENT>`,
/// `<!NOTATION>`, conditional sections, trailing tokens after `]`, bad
/// comments, and any markup-bearing entity value.
pub(crate) fn parse_doctype_entities(
    raw_doctype: &str,
    entities: &mut BTreeMap<String, String>,
    pos: u64,
) -> Result<(), HornedError> {
    let norm = normalize_xml_eol_and_check_chars(raw_doctype, pos)?;
    let bytes = norm.as_bytes();
    let n = bytes.len();
    let mut i = 0usize;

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

    // Header: `S? Name S? ('[' ... ']' S?)?`
    skip_ws(&mut i);
    let root_start = i;
    while i < n && !is_xml_space(bytes[i]) && bytes[i] != b'[' {
        i += 1;
    }
    let root_name = &norm[root_start..i];
    if !is_xml_name(root_name) {
        return Err(invalid!(
            "Invalid or missing DOCTYPE root name `{root_name}` at {pos}"
        ));
    }
    skip_ws(&mut i);
    if i == n {
        return Ok(());
    }
    if bytes[i] != b'[' {
        return Err(invalid!(
            "Unsupported DOCTYPE external subset or unexpected header syntax at {pos}"
        ));
    }
    i += 1;

    while i < n {
        skip_ws(&mut i);
        if i >= n {
            return Err(invalid!("Unterminated DOCTYPE internal subset at {pos}"));
        }
        if bytes[i] == b']' {
            i += 1;
            skip_ws(&mut i);
            if i != n {
                return Err(invalid!(
                    "Unexpected trailing content after `]` in DOCTYPE at {pos}"
                ));
            }
            return Ok(());
        }
        if norm[i..].starts_with("<!--") {
            let Some(rel) = norm[i + 4..].find("-->") else {
                return Err(invalid!("Unterminated comment in DOCTYPE at {pos}"));
            };
            check_xml_comment_body(&norm[i + 4..i + 4 + rel], pos)?;
            i += 4 + rel + 3;
            continue;
        }
        if norm[i..].starts_with("<?") {
            let Some(rel) = norm[i + 2..].find("?>") else {
                return Err(invalid!("Unterminated PI in DOCTYPE at {pos}"));
            };
            check_xml_pi_content(&norm[i + 2..i + 2 + rel], pos)?;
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
            if i < n && bytes[i] == b'%' {
                return Err(invalid!(
                    "DTD parameter entity declarations are not supported at {pos}"
                ));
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
            if bytes[i] == b'"' || bytes[i] == b'\'' {
                let raw_val = read_quoted(&mut i)?;
                skip_ws(&mut i);
                if bytes.get(i) != Some(&b'>') {
                    return Err(invalid!(
                        "Expected `>` closing DTD ENTITY `{name}` at {pos}"
                    ));
                }
                i += 1;
                let replacement = build_entity_replacement_text(raw_val, pos)?;
                // XML 1.0 §4.2 & §4.6: predefined entities retain their fixed
                // meaning; for all other entities the first declaration wins.
                if !matches!(name, "amp" | "lt" | "gt" | "quot" | "apos")
                    && !entities.contains_key(name)
                {
                    if entities.len() >= MAX_ENTITY_DECLS {
                        return Err(invalid!(
                            "DTD entity declaration limit ({MAX_ENTITY_DECLS}) exceeded at {pos}"
                        ));
                    }
                    entities.insert(name.to_string(), replacement);
                }
                continue;
            }
            if (norm[i..].starts_with("SYSTEM") || norm[i..].starts_with("PUBLIC"))
                && bytes.get(i + 6).is_some_and(|&b| is_xml_space(b))
            {
                return Err(invalid!(
                    "External DTD entity `{name}` is not supported at {pos}"
                ));
            }
            return Err(invalid!(
                "Malformed DTD ENTITY definition for `{name}` at {pos}"
            ));
        }
        if norm[i..].starts_with("<!ATTLIST")
            && bytes.get(i + 9).is_some_and(|&b| is_xml_space(b))
        {
            return Err(invalid!(
                "DTD `<!ATTLIST>` declarations are not supported at {pos}"
            ));
        }
        return Err(invalid!(
            "Unsupported or malformed declaration in DOCTYPE internal subset at {pos}"
        ));
    }
    Err(invalid!("Unterminated DOCTYPE internal subset at {pos}"))
}

/// Normalize line breaks (XML 1.0 §2.11), validate XML 1.0 §2.2 characters,
/// reject `]]>` in character data (XML 1.0 §2.4), apply attribute-value
/// whitespace normalization (§3.3.3 when `is_attr`), and expand predefined
/// entities, character references (§4.1), and internal general DTD entities
/// (§4.4-4.6) with recursion checks and hard budgets.
pub(crate) fn expand_xml_value(
    raw: &str,
    is_attr: bool,
    entities: &BTreeMap<String, String>,
    budget: &mut EntityBudget,
    pos: u64,
) -> Result<String, HornedError> {
    let norm = normalize_xml_eol_and_check_chars(raw, pos)?;
    if !is_attr && norm.contains("]]>") {
        return Err(invalid!(
            "Illegal `]]>` sequence in XML character data at {pos}"
        ));
    }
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
    entities: &'e BTreeMap<String, String>,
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
                        out.push(parse_xml_char_ref(ref_name, pos)?);
                    }
                    _ => {
                        if !is_xml_name(ref_name) {
                            return Err(invalid!(
                                "Malformed XML entity reference `&{ref_name};` at {pos}"
                            ));
                        }
                        let Some((stored_key, repl)) = entities.get_key_value(ref_name) else {
                            return Err(invalid!(
                                "Undefined XML entity reference `&{ref_name};` at {pos}"
                            ));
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

/// Pre-expand every declared internal entity under the exact same depth, count,
/// byte, cycle, and character-data-only budgets, returning per-entity expansion
/// costs for streaming enforcement (used to protect external XML parsers such
/// as `oxrdfxml`).
pub(crate) fn prevalidate_entities(
    entities: &BTreeMap<String, String>,
    pos: u64,
) -> Result<BTreeMap<String, EntityUsageStats>, HornedError> {
    let mut stats = BTreeMap::new();
    for (name, repl) in entities {
        let mut out = String::new();
        let mut active = vec![name.as_str()];
        let mut local_expansions = 1usize;
        let mut local_budget = EntityBudget::default();
        expand_xml_recursive(
            repl,
            false,
            true,
            entities,
            &mut local_budget,
            &mut active,
            &mut local_expansions,
            &mut out,
            pos,
        )?;
        let ref_len = name.len() + 2;
        let added_bytes = out.len().saturating_sub(ref_len);
        stats.insert(
            name.clone(),
            EntityUsageStats {
                added_bytes,
                nested_expansions: local_budget.nested_expansions,
                direct_expansions: local_expansions,
            },
        );
    }
    Ok(stats)
}

/// Streaming `Read` guard for XML inputs fed to third-party parsers (such as
/// `oxrdfxml`): validates the XML prolog and any `<!DOCTYPE>` under the exact
/// same rules as OWL/XML, eagerly rejects DTD entity bombs / external entities /
/// unsupported declarations / markup entities before the root element, and
/// enforces the total added-byte and expansion budgets on the fly while
/// streaming the body (zero per-byte overhead when no DTD entities exist).
pub(crate) struct XmlDtdGuardReader<R> {
    inner: R,
    prolog: Vec<u8>,
    prolog_pos: usize,
    entity_stats: BTreeMap<String, EntityUsageStats>,
    total_added_bytes: usize,
    total_nested_expansions: usize,
    local_expansions: usize,
    pending_amp: Option<Vec<u8>>,
}

impl<R: BufRead> XmlDtdGuardReader<R> {
    pub(crate) fn new(mut inner: R) -> Result<Self, HornedError> {
        let mut prolog: Vec<u8> = Vec::new();
        let mut entities: BTreeMap<String, String> = BTreeMap::new();
        let mut seen_doctype = false;

        let pull_more = |inner: &mut R, prolog: &mut Vec<u8>| -> Result<bool, HornedError> {
            let chunk = inner
                .fill_buf()
                .map_err(|e| HornedError::invalid(format!("I/O error reading XML prolog: {e}")))?;
            if chunk.is_empty() {
                return Ok(false);
            }
            let take = chunk.len().min(MAX_PROLOG_BYTES.saturating_sub(prolog.len()) + 1);
            prolog.extend_from_slice(&chunk[..take]);
            inner.consume(take);
            if prolog.len() > MAX_PROLOG_BYTES {
                return Err(invalid!(
                    "XML prolog exceeds maximum allowed size ({MAX_PROLOG_BYTES} bytes)"
                ));
            }
            Ok(true)
        };

        let ensure = |inner: &mut R, prolog: &mut Vec<u8>, needed: usize| -> Result<bool, HornedError> {
            while prolog.len() < needed {
                if !pull_more(inner, prolog)? {
                    return Ok(false);
                }
            }
            Ok(true)
        };

        let mut i = 0usize;
        if ensure(&mut inner, &mut prolog, 3)? && prolog.starts_with(&[0xEF, 0xBB, 0xBF]) {
            i = 3;
        }

        let mut body_scan_start = i;
        loop {
            while {
                while i < prolog.len() && is_xml_space(prolog[i]) {
                    i += 1;
                }
                i == prolog.len()
            } {
                if !pull_more(&mut inner, &mut prolog)? {
                    break;
                }
            }
            if i >= prolog.len() {
                body_scan_start = i;
                break;
            }
            if prolog[i] != b'<' {
                body_scan_start = i;
                break;
            }
            if !ensure(&mut inner, &mut prolog, i + 2)? {
                body_scan_start = i;
                break;
            }
            match prolog[i + 1] {
                b'?' => {
                    // XML declaration or PI: scan to `?>`.
                    let mut j = i + 2;
                    loop {
                        while j + 1 >= prolog.len() {
                            if !pull_more(&mut inner, &mut prolog)? {
                                return Err(invalid!("Unterminated XML declaration or PI at {i}"));
                            }
                        }
                        if prolog[j] == b'?' && prolog[j + 1] == b'>' {
                            i = j + 2;
                            break;
                        }
                        j += 1;
                    }
                }
                b'!' => {
                    if !ensure(&mut inner, &mut prolog, i + 4)? {
                        body_scan_start = i;
                        break;
                    }
                    if &prolog[i..i + 4] == b"<!--" {
                        let start_body = i + 4;
                        let mut j = start_body;
                        loop {
                            while j + 2 >= prolog.len() {
                                if !pull_more(&mut inner, &mut prolog)? {
                                    return Err(invalid!("Unterminated XML comment in prolog at {i}"));
                                }
                            }
                            if prolog[j] == b'-' && prolog[j + 1] == b'-' && prolog[j + 2] == b'>' {
                                let body_bytes = &prolog[start_body..j];
                                if body_bytes.windows(2).any(|w| w == b"--")
                                    || body_bytes.ends_with(b"-")
                                {
                                    return Err(invalid!(
                                        "Illegal `--` inside XML comment in prolog at {i}"
                                    ));
                                }
                                if let Ok(body_str) = std::str::from_utf8(body_bytes) {
                                    check_xml_comment_body(body_str, i as u64)?;
                                }
                                i = j + 3;
                                break;
                            }
                            j += 1;
                        }
                        continue;
                    }
                    if ensure(&mut inner, &mut prolog, i + 10)?
                        && &prolog[i..i + 9] == b"<!DOCTYPE"
                        && is_xml_space(prolog[i + 9])
                    {
                        if seen_doctype {
                            return Err(invalid!("Duplicate DOCTYPE declaration at {i}"));
                        }
                        seen_doctype = true;
                        let dt_start = i + 9;
                        let mut j = dt_start;
                        let mut in_subset = false;
                        let mut quote: Option<u8> = None;
                        let dt_end = loop {
                            while j >= prolog.len() {
                                if !pull_more(&mut inner, &mut prolog)? {
                                    return Err(invalid!("Unterminated DOCTYPE declaration at {i}"));
                                }
                            }
                            let b = prolog[j];
                            if let Some(q) = quote {
                                if b == q {
                                    quote = None;
                                }
                                j += 1;
                                continue;
                            }
                            if in_subset && b == b'<' {
                                if ensure(&mut inner, &mut prolog, j + 4)?
                                    && &prolog[j..j + 4] == b"<!--"
                                {
                                    let mut k = j + 4;
                                    loop {
                                        while k + 2 >= prolog.len() {
                                            if !pull_more(&mut inner, &mut prolog)? {
                                                return Err(invalid!(
                                                    "Unterminated comment in DOCTYPE at {j}"
                                                ));
                                            }
                                        }
                                        if prolog[k] == b'-'
                                            && prolog[k + 1] == b'-'
                                            && prolog[k + 2] == b'>'
                                        {
                                            j = k + 3;
                                            break;
                                        }
                                        k += 1;
                                    }
                                    continue;
                                }
                                if ensure(&mut inner, &mut prolog, j + 2)?
                                    && prolog[j + 1] == b'?'
                                {
                                    let mut k = j + 2;
                                    loop {
                                        while k + 1 >= prolog.len() {
                                            if !pull_more(&mut inner, &mut prolog)? {
                                                return Err(invalid!(
                                                    "Unterminated PI in DOCTYPE at {j}"
                                                ));
                                            }
                                        }
                                        if prolog[k] == b'?' && prolog[k + 1] == b'>' {
                                            j = k + 2;
                                            break;
                                        }
                                        k += 1;
                                    }
                                    continue;
                                }
                            }
                            match b {
                                b'"' | b'\'' => {
                                    quote = Some(b);
                                    j += 1;
                                }
                                b'[' if !in_subset => {
                                    in_subset = true;
                                    j += 1;
                                }
                                b']' if in_subset => {
                                    in_subset = false;
                                    j += 1;
                                }
                                b'>' if !in_subset => {
                                    break j;
                                }
                                _ => j += 1,
                            }
                        };
                        let dt_str = std::str::from_utf8(&prolog[dt_start..dt_end]).map_err(|_| {
                            invalid!("Non-UTF-8 DOCTYPE declaration at {i}")
                        })?;
                        parse_doctype_entities(dt_str, &mut entities, i as u64)?;
                        i = dt_end + 1;
                        continue;
                    }
                    body_scan_start = i;
                    break;
                }
                _ => {
                    // Start of root element: stop scanning prolog.
                    body_scan_start = i;
                    break;
                }
            }
        }

        let entity_stats = if entities.is_empty() {
            BTreeMap::new()
        } else {
            prevalidate_entities(&entities, 0)?
        };

        let mut guard = XmlDtdGuardReader {
            inner,
            prolog,
            prolog_pos: 0,
            entity_stats,
            total_added_bytes: 0,
            total_nested_expansions: 0,
            local_expansions: 0,
            pending_amp: None,
        };
        if !guard.entity_stats.is_empty() && body_scan_start < guard.prolog.len() {
            let tail = guard.prolog[body_scan_start..].to_vec();
            guard
                .account_bytes(&tail)
                .map_err(|e| HornedError::invalid(e.to_string()))?;
        }
        Ok(guard)
    }

    fn account_entity_ref(&mut self, name_bytes: &[u8]) -> io::Result<()> {
        let Ok(name) = std::str::from_utf8(name_bytes) else {
            return Ok(());
        };
        if let Some(stats) = self.entity_stats.get(name) {
            self.local_expansions = self
                .local_expansions
                .saturating_add(stats.direct_expansions);
            if self.local_expansions > MAX_EXPANSIONS_PER_VALUE {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!(
                        "XML entity expansion count budget ({MAX_EXPANSIONS_PER_VALUE}) exceeded"
                    ),
                ));
            }
            self.total_nested_expansions = self
                .total_nested_expansions
                .saturating_add(stats.nested_expansions);
            if self.total_nested_expansions > MAX_TOTAL_NESTED_EXPANSIONS {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!(
                        "XML nested entity expansion budget ({MAX_TOTAL_NESTED_EXPANSIONS}) exceeded"
                    ),
                ));
            }
            self.total_added_bytes = self.total_added_bytes.saturating_add(stats.added_bytes);
            if self.total_added_bytes > MAX_TOTAL_ADDED_BYTES {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "XML entity expansion total byte budget exceeded",
                ));
            }
        }
        Ok(())
    }

    fn account_bytes(&mut self, bytes: &[u8]) -> io::Result<()> {
        const MAX_ENTITY_NAME_SCAN: usize = 4096;
        for &b in bytes {
            if let Some(mut pending) = self.pending_amp.take() {
                if b == b';' {
                    self.account_entity_ref(&pending)?;
                    continue;
                }
                if b == b'&' {
                    self.pending_amp = Some(Vec::new());
                    continue;
                }
                if b == b'<' || b == b'>' || b == b'"' || b == b'\'' || is_xml_space(b) {
                    self.local_expansions = 0;
                    continue;
                }
                if pending.len() < MAX_ENTITY_NAME_SCAN {
                    pending.push(b);
                    self.pending_amp = Some(pending);
                }
                continue;
            }
            match b {
                b'&' => self.pending_amp = Some(Vec::new()),
                b'<' | b'>' | b'"' | b'\'' => self.local_expansions = 0,
                _ => {}
            }
        }
        Ok(())
    }
}

impl<R: BufRead> Read for XmlDtdGuardReader<R> {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        if self.prolog_pos < self.prolog.len() {
            let rem = &self.prolog[self.prolog_pos..];
            let n = rem.len().min(buf.len());
            buf[..n].copy_from_slice(&rem[..n]);
            self.prolog_pos += n;
            return Ok(n);
        }
        let n = self.inner.read(buf)?;
        if n > 0 && !self.entity_stats.is_empty() {
            self.account_bytes(&buf[..n])?;
        }
        Ok(n)
    }
}
