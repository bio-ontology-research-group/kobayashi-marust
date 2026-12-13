//! Single unified XML 1.0 streaming guard, line-break normalizer, well-formedness
//! checker, and strict non-recursive DTD entity parser shared across all 5 XML
//! reader sites in KM (OWL/XML reader, RDF/XML try/infallible readers, XML root
//! sniffer, and `rdf:XMLLiteral` validator).
//!
//! ## DTD Policy (Budget-Free, Non-Recursive)
//! - At most one `<!DOCTYPE Name>` or `<!DOCTYPE Name [ ... ]>` in the prolog
//!   (no external subset `SYSTEM`/`PUBLIC`, no trailing tokens after `]`).
//! - Inside `[ ... ]`, ONLY:
//!   - XML whitespace,
//!   - XML 1.0 §2.5 comments (`<!-- ... -->`, no `--` or trailing `-`), and
//!   - general entity declarations `<!ENTITY name "value">` (or `'value'`), at
//!     most `MAX_DTD_ENTITIES` (1,024) declarations, where:
//!     - `name` is an XML 1.0 Name of at most `MAX_ENTITY_NAME_BYTES` (256) bytes,
//!     - `value` is at most `MAX_ENTITY_VALUE_BYTES` (4,096) bytes (raw and
//!       decoded) and contains NONE of `%`, `<`, `>`, `]`, CR, LF, or its own
//!       quote delimiter.
//!     - Exact real-corpus extension (needed by BioPortal `EPILONT` `&#39;` and
//!       `SHR` `&apos;`, verified across all 214 real DOCTYPE files in the
//!       6,290-file corpus): inside `value`, `&` is permitted ONLY as a
//!       one-pass, non-recursive safe character reference (`&#...;` / `&#x...;`
//!       whose decoded XML 1.0 `Char` is not in `{&, %, <, >, ], \r, \n}`) or
//!       `&apos;`. Thus decoded values never contain `{&, %, <, >, ], \r, \n}`.
//! - EVERYTHING else in a DOCTYPE (nested general entity references, parameter
//!   entities, `<!ELEMENT>`, `<!ATTLIST>`, `<!NOTATION>`, PIs, external IDs,
//!   markup/character refs decoding to `<`, `>`, `]`, `&`, `%`, CR, LF, longer
//!   names/values, > 1,024 declarations) is refused immediately before any
//!   expansion. Expansion is therefore strictly linear and cannot nest.
//!
//! ## XML 1.0 Input Normalization & Well-Formedness
//! - Strips an optional leading UTF-8 BOM at byte 0 and rejects UTF-16 BOMs.
//! - Normalizes raw `\r\n` and standalone `\r` to `\n` everywhere in the input
//!   stream BEFORE parsing (XML 1.0 §2.11), fixing CDATA and text CRLF
//!   handling without altering character references like `&#13;`.
//! - Enforces XML 1.0 §2.2 legal characters, §2.8 `<?xml ...?>` position and
//!   syntax (only at byte 0 after optional BOM; rejects duplicate/leading-space/
//!   malformed declarations), §2.5 comments (`--` forbidden in prolog, DTD, and
//!   body), §2.6 PI target names (not `xml` in any case), §2.4 `]]>` forbidden
//!   in character data outside CDATA, and `<` forbidden in attribute values.

use crate::error::*;
use std::borrow::Cow;
use std::collections::BTreeMap;
use std::io::{self, BufRead, Read};

pub const MAX_DTD_ENTITIES: usize = 1024;
pub const MAX_ENTITY_NAME_BYTES: usize = 256;
pub const MAX_ENTITY_VALUE_BYTES: usize = 4096;
pub const MAX_DOCTYPE_BYTES: usize = 8 * 1024 * 1024;
pub const MAX_XML_DECL_BYTES: usize = 4096;
/// Flat linear output safety bound for documents declaring DTD entities:
/// allows up to `max(32 MiB, 4 * input_bytes)` expanded entity bytes so even
/// flat repetition of a 4 KiB plain-string entity in a <1 MiB input stays well
/// below 256 MiB RSS while never affecting real ontologies.
const MAX_FLAT_ENTITY_EXPANSION_BASE: usize = 32 * 1024 * 1024;
/// Maximum prolog bytes scanned by `sniff_xml_root` (streamed in O(1) memory).
const MAX_SNIFF_PROLOG_BYTES: usize = 64 * 1024 * 1024;
/// Maximum size of the root start tag captured by `sniff_xml_root`.
const MAX_SNIFF_ROOT_TAG_BYTES: usize = 256 * 1024;

/// XML 1.0 Fifth Edition §2.2 [2] `Char`.
#[inline]
pub fn is_xml10_char(code: u32) -> bool {
    matches!(
        code,
        0x09 | 0x0A | 0x0D | 0x20..=0xD7FF | 0xE000..=0xFFFD | 0x10000..=0x10FFFF
    )
}

/// XML 1.0 Fifth Edition §2.3 [4] `NameStartChar`.
#[inline]
pub fn is_xml_name_start_char(c: char) -> bool {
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
#[inline]
pub fn is_xml_name_char(c: char) -> bool {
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

#[inline]
pub fn is_xml_name(s: &str) -> bool {
    let mut chars = s.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    is_xml_name_start_char(first) && chars.all(is_xml_name_char)
}

#[inline]
pub fn is_xml_space(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\r' | b'\n')
}

/// Validate an XML 1.0 §2.5 [15] comment body (between `<!--` and `-->`).
pub fn check_xml_comment_body(body: &str, pos: u64) -> Result<(), HornedError> {
    for ch in body.chars() {
        if !is_xml10_char(ch as u32) {
            return Err(invalid!(
                "Illegal XML 1.0 character U+{:04X} in comment at {pos}",
                ch as u32
            ));
        }
    }
    if body.contains("--") || body.ends_with('-') {
        return Err(invalid!("Illegal `--` inside XML comment at {pos}"));
    }
    Ok(())
}

/// Validate an XML 1.0 §2.6 processing instruction content (between `<?` and `?>`).
pub fn check_xml_pi_content(content: &str, pos: u64) -> Result<(), HornedError> {
    for ch in content.chars() {
        if !is_xml10_char(ch as u32) {
            return Err(invalid!(
                "Illegal XML 1.0 character U+{:04X} in PI at {pos}",
                ch as u32
            ));
        }
    }
    let target_end = content
        .as_bytes()
        .iter()
        .position(|&b| is_xml_space(b))
        .unwrap_or(content.len());
    let target = &content[..target_end];
    if !is_xml_name(target) || target.eq_ignore_ascii_case("xml") {
        return Err(invalid!(
            "Invalid XML processing instruction target `{target}` at {pos}"
        ));
    }
    Ok(())
}

/// Parse an XML 1.0 §4.1 [66] character reference body (starting with `#`,
/// without leading `&` or trailing `;`) into its validated XML 1.0 `char`.
pub fn parse_xml_char_ref(ref_name: &str, pos: u64) -> Result<char, HornedError> {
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

#[inline]
fn is_forbidden_entity_value_char(c: char) -> bool {
    matches!(c, '&' | '%' | '<' | '>' | ']' | '\r' | '\n')
}

/// One-pass, non-recursive decoding of a DTD `<!ENTITY name "value">` literal:
/// rejects raw `%`, `<`, `>`, `]`, `\r`, `\n`, and permits `&` ONLY for the
/// exact real-corpus extension: `&apos;` (BioPortal `SHR`) or safe XML 1.0
/// character references (`&#...;` / `&#x...;`, BioPortal `EPILONT` / `SPO`)
/// whose decoded character is not in `{&, %, <, >, ], \r, \n}`. Any nested
/// entity reference (`&other;`), `&lt;`, `&gt;`, `&amp;`, or forbidden
/// character is refused before any expansion.
fn decode_entity_value_one_pass(raw_val: &str, pos: u64) -> Result<String, HornedError> {
    if raw_val.len() > MAX_ENTITY_VALUE_BYTES {
        return Err(invalid!(
            "DTD entity value exceeds maximum allowed length ({MAX_ENTITY_VALUE_BYTES} bytes) at {pos}"
        ));
    }
    let mut out = String::with_capacity(raw_val.len());
    let mut rest = raw_val;
    while !rest.is_empty() {
        let Some(idx) = rest.find(['&', '%', '<', '>', ']', '\r', '\n']) else {
            out.push_str(rest);
            break;
        };
        out.push_str(&rest[..idx]);
        let ch = rest.as_bytes()[idx];
        if ch != b'&' {
            return Err(invalid!(
                "Forbidden character `{}` in DTD entity value at {pos}",
                ch as char
            ));
        }
        let after_amp = &rest[idx + 1..];
        let Some(semi) = after_amp.find(';') else {
            return Err(invalid!(
                "Malformed reference in DTD entity value at {pos}"
            ));
        };
        let ref_name = &after_amp[..semi];
        if ref_name.starts_with('#') {
            let decoded = parse_xml_char_ref(ref_name, pos)?;
            if is_forbidden_entity_value_char(decoded) {
                return Err(invalid!(
                    "DTD entity character reference `&{ref_name};` decodes to forbidden character at {pos}"
                ));
            }
            out.push(decoded);
        } else if ref_name == "apos" {
            out.push('\'');
        } else {
            return Err(invalid!(
                "Nested or unsupported entity reference `&{ref_name};` in DTD entity value is not supported at {pos}"
            ));
        }
        rest = &after_amp[semi + 1..];
    }
    if out.len() > MAX_ENTITY_VALUE_BYTES {
        return Err(invalid!(
            "Decoded DTD entity value exceeds maximum allowed length ({MAX_ENTITY_VALUE_BYTES} bytes) at {pos}"
        ));
    }
    Ok(out)
}

/// Strictly parse internal general plain-string entity declarations from a
/// `<!DOCTYPE ...>` payload (between `<!DOCTYPE` and its closing `>`).
/// Refuses external subsets (`SYSTEM`/`PUBLIC`), external entities, parameter
/// entities, `<!ELEMENT>`, `<!ATTLIST>`, `<!NOTATION>`, PIs, conditional
/// sections, nested entity references, names > 256 bytes, values > 4,096 bytes,
/// > 1,024 declarations, trailing tokens after `]`, and bad comments.
pub fn parse_doctype_entities(
    raw_doctype: &str,
    entities: &mut BTreeMap<String, String>,
    pos: u64,
) -> Result<(), HornedError> {
    if raw_doctype.len() > MAX_DOCTYPE_BYTES {
        return Err(invalid!(
            "DOCTYPE declaration exceeds maximum allowed size ({MAX_DOCTYPE_BYTES} bytes) at {pos}"
        ));
    }
    let bytes = raw_doctype.as_bytes();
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
            return Err(invalid!(
                "Unterminated quoted string in DTD declaration at {pos}"
            ));
        }
        let val = &raw_doctype[start..*idx];
        *idx += 1;
        Ok(val)
    };

    // Header: `S? Name S? ('[' ... ']' S?)?`
    skip_ws(&mut i);
    let root_start = i;
    while i < n && !is_xml_space(bytes[i]) && bytes[i] != b'[' {
        i += 1;
    }
    let root_name = &raw_doctype[root_start..i];
    if !is_xml_name(root_name) || root_name.len() > MAX_ENTITY_NAME_BYTES {
        return Err(invalid!(
            "Invalid or oversized DOCTYPE root name `{root_name}` at {pos}"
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

    let mut decl_count = 0usize;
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
        if raw_doctype[i..].starts_with("<!--") {
            let Some(rel) = raw_doctype[i + 4..].find("-->") else {
                return Err(invalid!("Unterminated comment in DOCTYPE at {pos}"));
            };
            check_xml_comment_body(&raw_doctype[i + 4..i + 4 + rel], pos)?;
            i += 4 + rel + 3;
            continue;
        }
        if bytes[i] == b'%' {
            return Err(invalid!(
                "Parameter entity references in DTD internal subset are not supported at {pos}"
            ));
        }
        if raw_doctype[i..].starts_with("<!ENTITY")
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
            let name = &raw_doctype[name_start..i];
            if !is_xml_name(name) {
                return Err(invalid!(
                    "Invalid entity name `{name}` in DTD declaration at {pos}"
                ));
            }
            if name.len() > MAX_ENTITY_NAME_BYTES {
                return Err(invalid!(
                    "DTD entity name exceeds maximum allowed length ({MAX_ENTITY_NAME_BYTES} bytes) at {pos}"
                ));
            }
            decl_count += 1;
            if decl_count > MAX_DTD_ENTITIES {
                return Err(invalid!(
                    "DTD entity declaration limit ({MAX_DTD_ENTITIES}) exceeded at {pos}"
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
                let decoded = decode_entity_value_one_pass(raw_val, pos)?;
                // XML 1.0 §4.2 & §4.6: refuse redeclaring predefined entities
                // (`amp`, `lt`, `gt`, `quot`, `apos`) so all downstream XML
                // parsers agree with expat; for all other entities the first
                // declaration wins.
                if matches!(name, "amp" | "lt" | "gt" | "quot" | "apos") {
                    return Err(invalid!(
                        "Redeclaring predefined XML entity `{name}` in DOCTYPE is not supported at {pos}"
                    ));
                }
                if !entities.contains_key(name) {
                    entities.insert(name.to_string(), decoded);
                }
                continue;
            }
            if (raw_doctype[i..].starts_with("SYSTEM") || raw_doctype[i..].starts_with("PUBLIC"))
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
        return Err(invalid!(
            "Unsupported or malformed declaration in DOCTYPE internal subset at {pos}"
        ));
    }
    Err(invalid!("Unterminated DOCTYPE internal subset at {pos}"))
}

/// Validate XML 1.0 §2.8 [23] `XMLDecl` body (between `<?xml` and `?>`,
/// already EOL-normalized to `\n` and UTF-8 / XML 1.0 char-validated).
/// Grammar: `S 'version' Eq ('"1.' [0-9]+ '"' | "'1." [0-9]+ "'")
///           (S 'encoding' Eq ('"' EncName '"' | "'" EncName "'"))?
///           (S 'standalone' Eq ('"yes"'|'"no"'|"'yes'"|"'no'"))? S?`
pub fn validate_xml_decl_body(body: &[u8]) -> Result<(), String> {
    let s = std::str::from_utf8(body).map_err(|_| "Non-UTF-8 XML declaration".to_string())?;
    let bytes = s.as_bytes();
    let n = bytes.len();
    let mut i = 0usize;

    let skip_req_ws = |idx: &mut usize| -> bool {
        let start = *idx;
        while *idx < n && is_xml_space(bytes[*idx]) {
            *idx += 1;
        }
        *idx > start
    };
    let skip_opt_ws = |idx: &mut usize| {
        while *idx < n && is_xml_space(bytes[*idx]) {
            *idx += 1;
        }
    };
    let read_eq_val = |idx: &mut usize| -> Result<&str, String> {
        skip_opt_ws(idx);
        if bytes.get(*idx) != Some(&b'=') {
            return Err("Expected `=` in XML declaration".into());
        }
        *idx += 1;
        skip_opt_ws(idx);
        let q = match bytes.get(*idx) {
            Some(&b'"') => b'"',
            Some(&b'\'') => b'\'',
            _ => return Err("Expected quoted value in XML declaration".into()),
        };
        *idx += 1;
        let start = *idx;
        while *idx < n && bytes[*idx] != q {
            *idx += 1;
        }
        if *idx >= n {
            return Err("Unterminated quoted value in XML declaration".into());
        }
        let val = &s[start..*idx];
        *idx += 1;
        Ok(val)
    };

    // 1. Required `S 'version' Eq VersionNum`
    if !skip_req_ws(&mut i) || !s[i..].starts_with("version") {
        return Err("XML declaration must begin with `version` attribute".into());
    }
    i += 7;
    let ver = read_eq_val(&mut i)?;
    let Some(minor) = ver.strip_prefix("1.") else {
        return Err(format!("Unsupported XML version `{ver}` in XML declaration"));
    };
    if minor.is_empty() || !minor.bytes().all(|b| b.is_ascii_digit()) {
        return Err(format!("Invalid XML version `{ver}` in XML declaration"));
    }

    // 2. Optional `S 'encoding' Eq EncName`
    let mut has_ws = skip_req_ws(&mut i);
    if has_ws && s[i..].starts_with("encoding") {
        i += 8;
        let enc = read_eq_val(&mut i)?;
        let eb = enc.as_bytes();
        let valid_enc = eb.first().is_some_and(u8::is_ascii_alphabetic)
            && eb
                .iter()
                .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-'));
        if !valid_enc {
            return Err(format!("Invalid XML encoding name `{enc}`"));
        }
        let enc_lc = enc.to_ascii_lowercase();
        if enc_lc.starts_with("utf-16")
            || enc_lc.starts_with("utf16")
            || enc_lc.starts_with("utf-32")
            || enc_lc.starts_with("utf32")
            || enc_lc.starts_with("ucs-2")
            || enc_lc.starts_with("ucs-4")
        {
            return Err(format!(
                "Incompatible multi-byte XML encoding declaration `{enc}` on UTF-8 input"
            ));
        }
        has_ws = skip_req_ws(&mut i);
    }

    // 3. Optional `S 'standalone' Eq ('yes' | 'no')`
    if has_ws && s[i..].starts_with("standalone") {
        i += 10;
        let sd = read_eq_val(&mut i)?;
        if sd != "yes" && sd != "no" {
            return Err(format!(
                "Invalid XML standalone value `{sd}` (expected `yes` or `no`)"
            ));
        }
        skip_opt_ws(&mut i);
    }

    if i != n {
        return Err(format!(
            "Invalid or unexpected content `{}` in XML declaration",
            &s[i..n.min(i + 32)]
        ));
    }
    Ok(())
}

/// Linear, non-recursive expansion of predefined entities, character references,
/// and plain-string DTD entities in an already-normalized XML text or attribute
/// value (XML 1.0 §3.3.3 when `is_attr`). Returns `Cow::Borrowed` with zero
/// allocation on the common fast path (no `&` and no attribute whitespace).
pub fn expand_xml_value_linear<'a>(
    raw: &'a str,
    is_attr: bool,
    entities: &BTreeMap<String, String>,
    pos: u64,
) -> Result<Cow<'a, str>, HornedError> {
    let bytes = raw.as_bytes();
    let needs_work = if is_attr {
        bytes
            .iter()
            .any(|&b| matches!(b, b'&' | b'<' | b'\t' | b'\n' | b'\r'))
    } else {
        bytes.contains(&b'&')
    };
    if !needs_work {
        return Ok(Cow::Borrowed(raw));
    }
    let mut out = String::with_capacity(raw.len());
    let mut rest = raw;
    while !rest.is_empty() {
        let next_idx = if is_attr {
            rest.find(['&', '<', '\t', '\n', '\r'])
        } else {
            rest.find('&')
        };
        let Some(idx) = next_idx else {
            out.push_str(rest);
            break;
        };
        if idx > 0 {
            out.push_str(&rest[..idx]);
        }
        let b = rest.as_bytes()[idx];
        match b {
            b'<' => {
                return Err(invalid!("Illegal `<` in XML attribute value at {pos}"));
            }
            b'\t' | b'\n' | b'\r' => {
                out.push(' ');
                rest = &rest[idx + 1..];
            }
            b'&' => {
                let after_amp = &rest[idx + 1..];
                let Some(semi) = after_amp.find(';') else {
                    return Err(invalid!("Malformed XML entity reference at {pos}"));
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
                        let Some(val) = entities.get(ref_name) else {
                            return Err(invalid!(
                                "Undefined XML entity reference `&{ref_name};` at {pos}"
                            ));
                        };
                        // Plain-string value: already decoded once at DOCTYPE
                        // parse time, cannot nest, cannot contain `<`/`]]>`/CR/LF.
                        // In attributes, XML 1.0 §3.3.3 normalizes `\t` to `' '`.
                        if is_attr && val.as_bytes().contains(&b'\t') {
                            for ch in val.chars() {
                                out.push(if ch == '\t' { ' ' } else { ch });
                            }
                        } else {
                            out.push_str(val);
                        }
                    }
                }
                rest = &after_amp[semi + 1..];
            }
            _ => unreachable!(),
        }
    }
    Ok(Cow::Owned(out))
}

#[derive(Debug)]
enum ScanState {
    /// Byte 0 (after optional UTF-8 BOM): checking for `<?xml` + (S | `?`).
    Start { buf: Vec<u8> },
    /// Inside `<?xml ...?>` at byte 0.
    XmlDecl { buf: Vec<u8>, prev_q: bool },
    /// Prolog before the root element.
    Prolog,
    /// Just saw `<` in prolog or body; distinguishing `<!--`, `<![CDATA[`, `<!DOCTYPE`, `<?`, tag.
    AfterLt { in_prolog: bool, buf: Vec<u8> },
    /// Inside `<!-- ... -->` (O(1) memory).
    Comment { return_prolog: bool, dash_run: u8 },
    /// Inside `<?target ...?>` (O(1) memory).
    Pi {
        return_prolog: bool,
        target: Vec<u8>,
        in_target: bool,
        must_close: bool,
        prev_q: bool,
    },
    /// Inside `<!DOCTYPE ...>` in prolog (bounded by `MAX_DOCTYPE_BYTES`).
    DocType {
        buf: Vec<u8>,
        in_subset: bool,
        quote: Option<u8>,
        in_comment: bool,
        dash_run: u8,
        comment_prefix: u8,
    },
    /// Inside `<tag ...>` or `</tag>`.
    Tag { quote: Option<u8> },
    /// Inside `<![CDATA[ ... ]]>`.
    CData { rbracket_run: u8 },
    /// Inside document body / epilog character data.
    Body { rbracket_run: u8 },
}

fn invalid_io(msg: impl Into<String>) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, msg.into())
}

struct XmlStreamValidator {
    seen_doctype: bool,
    seen_root: bool,
    bytes_seen: usize,
    entities: BTreeMap<String, String>,
    total_entity_expanded: usize,
    pending_amp: Option<Vec<u8>>,
    state: ScanState,
}

impl XmlStreamValidator {
    fn new() -> Self {
        Self {
            seen_doctype: false,
            seen_root: false,
            bytes_seen: 0,
            entities: BTreeMap::new(),
            total_entity_expanded: 0,
            pending_amp: None,
            state: ScanState::Start {
                buf: Vec::with_capacity(6),
            },
        }
    }

    fn track_entity_byte(&mut self, b: u8) -> io::Result<()> {
        if self.entities.is_empty() {
            return Ok(());
        }
        if let Some(mut pending) = self.pending_amp.take() {
            if b == b';' {
                if let Ok(name) = std::str::from_utf8(&pending) {
                    if let Some(val) = self.entities.get(name) {
                        self.total_entity_expanded =
                            self.total_entity_expanded.saturating_add(val.len());
                        let limit = MAX_FLAT_ENTITY_EXPANSION_BASE
                            .max(self.bytes_seen.saturating_mul(4));
                        if self.total_entity_expanded > limit {
                            return Err(invalid_io("XML entity expansion limit exceeded"));
                        }
                    }
                }
                return Ok(());
            }
            if b == b'&' {
                self.pending_amp = Some(Vec::new());
                return Ok(());
            }
            if b == b'<' || b == b'>' || b == b'"' || b == b'\'' || is_xml_space(b) {
                return Ok(());
            }
            // Every declared entity name is <= MAX_ENTITY_NAME_BYTES (256), so
            // any longer reference cannot match any declared entity.
            if pending.len() < MAX_ENTITY_NAME_BYTES {
                pending.push(b);
                self.pending_amp = Some(pending);
            }
            return Ok(());
        }
        if b == b'&' {
            self.pending_amp = Some(Vec::new());
        }
        Ok(())
    }

    fn step_prolog_byte(&mut self, b: u8) -> io::Result<()> {
        if is_xml_space(b) {
            return Ok(());
        }
        if b == b'<' {
            self.state = ScanState::AfterLt {
                in_prolog: true,
                buf: Vec::with_capacity(10),
            };
            return Ok(());
        }
        Err(invalid_io(format!(
            "Unexpected character data before XML root element at {}",
            self.bytes_seen
        )))
    }

    fn step_byte(&mut self, b: u8) -> io::Result<()> {
        self.bytes_seen += 1;
        match &mut self.state {
            ScanState::Body { rbracket_run } => {
                if b == b'<' {
                    *rbracket_run = 0;
                    self.pending_amp = None;
                    self.state = ScanState::AfterLt {
                        in_prolog: false,
                        buf: Vec::with_capacity(10),
                    };
                    return Ok(());
                }
                if b == b']' {
                    *rbracket_run = (*rbracket_run + 1).min(2);
                    return self.track_entity_byte(b);
                }
                if b == b'>' && *rbracket_run == 2 {
                    return Err(invalid_io(format!(
                        "Illegal `]]>` sequence in XML character data at {}",
                        self.bytes_seen
                    )));
                }
                *rbracket_run = 0;
                return self.track_entity_byte(b);
            }
            ScanState::Tag { quote } => {
                if let Some(q) = *quote {
                    if b == q {
                        *quote = None;
                        self.pending_amp = None;
                        return Ok(());
                    }
                    if b == b'<' {
                        return Err(invalid_io(format!(
                            "Illegal `<` in XML attribute value at {}",
                            self.bytes_seen
                        )));
                    }
                    return self.track_entity_byte(b);
                } else {
                    match b {
                        b'"' | b'\'' => *quote = Some(b),
                        b'>' => {
                            self.state = ScanState::Body { rbracket_run: 0 };
                        }
                        b'<' => {
                            return Err(invalid_io(format!(
                                "Unexpected `<` inside XML tag at {}",
                                self.bytes_seen
                            )));
                        }
                        _ => {}
                    }
                    return Ok(());
                }
            }
            ScanState::Comment {
                return_prolog,
                dash_run,
            } => {
                if b == b'-' {
                    *dash_run = dash_run.saturating_add(1);
                } else if b == b'>' && *dash_run == 2 {
                    let rp = *return_prolog;
                    self.state = if rp {
                        ScanState::Prolog
                    } else {
                        ScanState::Body { rbracket_run: 0 }
                    };
                } else if *dash_run >= 2 {
                    return Err(invalid_io(format!(
                        "Illegal `--` inside XML comment at {}",
                        self.bytes_seen
                    )));
                } else {
                    *dash_run = 0;
                }
                return Ok(());
            }
            ScanState::CData { rbracket_run } => {
                if b == b']' {
                    *rbracket_run = (*rbracket_run + 1).min(2);
                } else if b == b'>' && *rbracket_run == 2 {
                    self.state = ScanState::Body { rbracket_run: 0 };
                } else {
                    *rbracket_run = 0;
                }
                return Ok(());
            }
            ScanState::Prolog => return self.step_prolog_byte(b),
            _ => {}
        }

        let state = std::mem::replace(&mut self.state, ScanState::Prolog);
        match state {
            ScanState::Start { mut buf } => {
                buf.push(b);
                let target = b"<?xml";
                let len = buf.len();
                if len <= 5 {
                    if buf[len - 1] != target[len - 1] {
                        self.state = ScanState::Prolog;
                        self.bytes_seen -= len;
                        for byte in buf {
                            self.step_byte(byte)?;
                        }
                    } else {
                        self.state = ScanState::Start { buf };
                    }
                } else if is_xml_space(b) || b == b'?' {
                    self.state = ScanState::XmlDecl {
                        buf: vec![b],
                        prev_q: b == b'?',
                    };
                } else {
                    // Valid PI target starting with `xml` (e.g. `<?xml-stylesheet ...?>`).
                    self.state = ScanState::Prolog;
                    self.bytes_seen -= len;
                    for byte in buf {
                        self.step_byte(byte)?;
                    }
                }
                Ok(())
            }
            ScanState::XmlDecl { mut buf, prev_q } => {
                if prev_q && b == b'>' {
                    buf.pop();
                    validate_xml_decl_body(&buf).map_err(invalid_io)?;
                    self.state = ScanState::Prolog;
                    return Ok(());
                }
                if buf.len() >= MAX_XML_DECL_BYTES {
                    return Err(invalid_io("XML declaration exceeds maximum allowed size"));
                }
                buf.push(b);
                self.state = ScanState::XmlDecl {
                    buf,
                    prev_q: b == b'?',
                };
                Ok(())
            }
            ScanState::AfterLt { in_prolog, mut buf } => {
                if buf.is_empty() {
                    if b == b'?' {
                        self.state = ScanState::Pi {
                            return_prolog: in_prolog,
                            target: Vec::with_capacity(16),
                            in_target: true,
                            must_close: false,
                            prev_q: false,
                        };
                        return Ok(());
                    }
                    if b == b'!' {
                        buf.push(b'!');
                        self.state = ScanState::AfterLt { in_prolog, buf };
                        return Ok(());
                    }
                    if in_prolog && b == b'/' {
                        return Err(invalid_io(format!(
                            "Unexpected closing tag before XML root element at {}",
                            self.bytes_seen
                        )));
                    }
                    self.seen_root = true;
                    self.state = ScanState::Tag { quote: None };
                    self.bytes_seen -= 1;
                    return self.step_byte(b);
                }
                buf.push(b);
                if buf == b"!--" {
                    self.state = ScanState::Comment {
                        return_prolog: in_prolog,
                        dash_run: 0,
                    };
                    return Ok(());
                }
                if buf == b"![CDATA[" {
                    if in_prolog {
                        return Err(invalid_io(format!(
                            "CDATA section not allowed in XML prolog at {}",
                            self.bytes_seen
                        )));
                    }
                    self.state = ScanState::CData { rbracket_run: 0 };
                    return Ok(());
                }
                if buf.len() == 9 && &buf[..8] == b"!DOCTYPE" && is_xml_space(buf[8]) {
                    if !in_prolog {
                        return Err(invalid_io(format!(
                            "DOCTYPE declaration not allowed after root element at {}",
                            self.bytes_seen
                        )));
                    }
                    if self.seen_doctype {
                        return Err(invalid_io(format!(
                            "Duplicate DOCTYPE declaration at {}",
                            self.bytes_seen
                        )));
                    }
                    self.seen_doctype = true;
                    self.state = ScanState::DocType {
                        buf: vec![buf[8]],
                        in_subset: false,
                        quote: None,
                        in_comment: false,
                        dash_run: 0,
                        comment_prefix: 0,
                    };
                    return Ok(());
                }
                let maybe_comment = b"!--".starts_with(&buf);
                let maybe_cdata = !in_prolog && b"![CDATA[".starts_with(&buf);
                let maybe_doctype = in_prolog
                    && (b"!DOCTYPE".starts_with(&buf)
                        || (buf.len() == 9 && &buf[..8] == b"!DOCTYPE" && is_xml_space(buf[8])));
                if maybe_comment || maybe_cdata || maybe_doctype {
                    self.state = ScanState::AfterLt { in_prolog, buf };
                    return Ok(());
                }
                Err(invalid_io(format!(
                    "Unsupported or malformed XML markup declaration `<!` at {}",
                    self.bytes_seen
                )))
            }
            ScanState::Pi {
                return_prolog,
                mut target,
                in_target,
                must_close,
                prev_q,
            } => {
                if in_target {
                    if is_xml_space(b) || b == b'?' {
                        let t = std::str::from_utf8(&target)
                            .map_err(|_| invalid_io("Non-UTF-8 XML PI target"))?;
                        if !is_xml_name(t) || t.eq_ignore_ascii_case("xml") {
                            return Err(invalid_io(format!(
                                "Invalid or misplaced XML processing instruction target `{t}` at {}",
                                self.bytes_seen
                            )));
                        }
                        self.state = ScanState::Pi {
                            return_prolog,
                            target,
                            in_target: false,
                            must_close: b == b'?',
                            prev_q: b == b'?',
                        };
                        return Ok(());
                    }
                    if target.len() >= MAX_ENTITY_NAME_BYTES {
                        return Err(invalid_io("XML processing instruction target too long"));
                    }
                    target.push(b);
                    self.state = ScanState::Pi {
                        return_prolog,
                        target,
                        in_target: true,
                        must_close: false,
                        prev_q: false,
                    };
                    return Ok(());
                }
                if must_close && b != b'>' {
                    return Err(invalid_io(format!(
                        "Invalid XML processing instruction: missing whitespace after target at {}",
                        self.bytes_seen
                    )));
                }
                if prev_q && b == b'>' {
                    self.state = if return_prolog {
                        ScanState::Prolog
                    } else {
                        ScanState::Body { rbracket_run: 0 }
                    };
                    return Ok(());
                }
                self.state = ScanState::Pi {
                    return_prolog,
                    target,
                    in_target: false,
                    must_close: false,
                    prev_q: b == b'?',
                };
                Ok(())
            }
            ScanState::DocType {
                mut buf,
                mut in_subset,
                mut quote,
                mut in_comment,
                mut dash_run,
                mut comment_prefix,
            } => {
                if in_comment {
                    if buf.len() >= MAX_DOCTYPE_BYTES {
                        return Err(invalid_io(format!(
                            "DOCTYPE declaration exceeds maximum allowed size ({MAX_DOCTYPE_BYTES} bytes)"
                        )));
                    }
                    buf.push(b);
                    if b == b'-' {
                        dash_run = dash_run.saturating_add(1);
                    } else if b == b'>' && dash_run == 2 {
                        in_comment = false;
                        dash_run = 0;
                    } else if dash_run >= 2 {
                        return Err(invalid_io(format!(
                            "Illegal `--` inside XML comment in DOCTYPE at {}",
                            self.bytes_seen
                        )));
                    } else {
                        dash_run = 0;
                    }
                    self.state = ScanState::DocType {
                        buf,
                        in_subset,
                        quote,
                        in_comment,
                        dash_run,
                        comment_prefix,
                    };
                    return Ok(());
                }
                if let Some(q) = quote {
                    if buf.len() >= MAX_DOCTYPE_BYTES {
                        return Err(invalid_io(format!(
                            "DOCTYPE declaration exceeds maximum allowed size ({MAX_DOCTYPE_BYTES} bytes)"
                        )));
                    }
                    buf.push(b);
                    if b == q {
                        quote = None;
                    }
                    self.state = ScanState::DocType {
                        buf,
                        in_subset,
                        quote,
                        in_comment,
                        dash_run,
                        comment_prefix,
                    };
                    return Ok(());
                }
                if !in_subset && b == b'>' {
                    let dt_str = std::str::from_utf8(&buf)
                        .map_err(|_| invalid_io("Non-UTF-8 DOCTYPE declaration"))?;
                    parse_doctype_entities(dt_str, &mut self.entities, self.bytes_seen as u64)
                        .map_err(|e| invalid_io(e.to_string()))?;
                    self.state = ScanState::Prolog;
                    return Ok(());
                }
                if buf.len() >= MAX_DOCTYPE_BYTES {
                    return Err(invalid_io(format!(
                        "DOCTYPE declaration exceeds maximum allowed size ({MAX_DOCTYPE_BYTES} bytes)"
                    )));
                }
                buf.push(b);
                if in_subset {
                    match (comment_prefix, b) {
                        (_, b'<') => comment_prefix = 1,
                        (1, b'!') => comment_prefix = 2,
                        (2, b'-') => comment_prefix = 3,
                        (3, b'-') => {
                            in_comment = true;
                            comment_prefix = 0;
                            dash_run = 0;
                        }
                        _ => {
                            comment_prefix = 0;
                            match b {
                                b'"' | b'\'' => quote = Some(b),
                                b']' => in_subset = false,
                                _ => {}
                            }
                        }
                    }
                } else {
                    match b {
                        b'"' | b'\'' => quote = Some(b),
                        b'[' => in_subset = true,
                        _ => {}
                    }
                }
                self.state = ScanState::DocType {
                    buf,
                    in_subset,
                    quote,
                    in_comment,
                    dash_run,
                    comment_prefix,
                };
                Ok(())
            }
            _ => unreachable!(),
        }
    }

    /// Validate a slice of already-normalized UTF-8 bytes with tight inner loops
    /// for Body and Tag when no DTD entities are declared (96%+ of real files).
    fn validate_normalized(&mut self, bytes: &[u8]) -> io::Result<()> {
        let mut i = 0usize;
        let n = bytes.len();
        while i < n {
            if self.entities.is_empty() {
                match &mut self.state {
                    ScanState::Body { rbracket_run } if *rbracket_run == 0 => {
                        let start = i;
                        while i < n {
                            let b = bytes[i];
                            if b == b'<' || b == b']' {
                                break;
                            }
                            i += 1;
                        }
                        self.bytes_seen += i - start;
                        if i < n {
                            let b = bytes[i];
                            i += 1;
                            self.step_byte(b)?;
                        }
                        continue;
                    }
                    ScanState::Tag { quote: Some(q) } => {
                        let qv = *q;
                        let start = i;
                        while i < n {
                            let b = bytes[i];
                            if b == qv || b == b'<' {
                                break;
                            }
                            i += 1;
                        }
                        self.bytes_seen += i - start;
                        if i < n {
                            let b = bytes[i];
                            i += 1;
                            self.step_byte(b)?;
                        }
                        continue;
                    }
                    ScanState::Tag { quote: None } => {
                        let start = i;
                        while i < n {
                            let b = bytes[i];
                            if b == b'>' || b == b'"' || b == b'\'' || b == b'<' {
                                break;
                            }
                            i += 1;
                        }
                        self.bytes_seen += i - start;
                        if i < n {
                            let b = bytes[i];
                            i += 1;
                            self.step_byte(b)?;
                        }
                        continue;
                    }
                    _ => {}
                }
            }
            let b = bytes[i];
            i += 1;
            self.step_byte(b)?;
        }
        Ok(())
    }

    fn finish_eof(&mut self) -> io::Result<()> {
        if matches!(self.state, ScanState::Start { .. }) {
            if let ScanState::Start { buf } =
                std::mem::replace(&mut self.state, ScanState::Prolog)
            {
                self.bytes_seen = self.bytes_seen.saturating_sub(buf.len());
                for b in buf {
                    self.step_byte(b)?;
                }
            }
        }
        match &self.state {
            ScanState::Prolog | ScanState::Body { .. } | ScanState::Start { .. } => Ok(()),
            ScanState::XmlDecl { .. } => Err(invalid_io("Unterminated XML declaration")),
            ScanState::Comment { .. } => Err(invalid_io("Unterminated XML comment")),
            ScanState::Pi { .. } => Err(invalid_io("Unterminated XML processing instruction")),
            ScanState::DocType { .. } => Err(invalid_io("Unterminated DOCTYPE declaration")),
            ScanState::Tag { .. } | ScanState::AfterLt { .. } => {
                Err(invalid_io("Unterminated XML tag"))
            }
            ScanState::CData { .. } => Err(invalid_io("Unterminated XML CDATA section")),
        }
    }
}

/// Unified streaming `BufRead` / `Read` XML 1.0 guard used by Sites 1, 2, 3, and 4:
/// - Strips optional leading UTF-8 BOM and rejects UTF-16 BOMs.
/// - Validates UTF-8 and XML 1.0 §2.2 characters in a single streaming pass.
/// - Normalizes raw `\r\n` and standalone `\r` to `\n` everywhere (XML 1.0 §2.11),
///   including inside CDATA sections, before downstream XML parsers see any bytes.
/// - Strictly validates `<?xml ...?>` (byte 0 only), comments (`--` forbidden in
///   prolog, DTD, and body), PIs (`xml` target forbidden), `<!DOCTYPE>` (plain-string
///   entities with exact real-corpus one-pass extension), `]]>` in content, and `<`
///   in attribute values.
/// - Zero heap accumulation for prolog comments (handles 20 MiB comments in O(1) RAM)
///   and zero extra per-chunk allocations on the streaming hot path.
pub struct XmlGuardReader<R: BufRead> {
    inner: R,
    out_buf: Vec<u8>,
    out_pos: usize,
    raw_carry: Vec<u8>,
    at_stream_start: bool,
    bom_buf: [u8; 3],
    bom_len: usize,
    pending_cr: bool,
    eof_reached: bool,
    validator: XmlStreamValidator,
}

impl<R: BufRead> XmlGuardReader<R> {
    pub fn new(inner: R) -> Self {
        Self {
            inner,
            out_buf: Vec::with_capacity(64 * 1024),
            out_pos: 0,
            raw_carry: Vec::new(),
            at_stream_start: true,
            bom_buf: [0; 3],
            bom_len: 0,
            pending_cr: false,
            eof_reached: false,
            validator: XmlStreamValidator::new(),
        }
    }

    /// Decoded plain-string internal general entities from the validated DOCTYPE.
    #[inline]
    pub fn entities(&self) -> &BTreeMap<String, String> {
        &self.validator.entities
    }

    #[inline]
    fn check_xml10_utf8_bytes(bytes: &[u8], base_pos: usize) -> io::Result<()> {
        for (idx, &b) in bytes.iter().enumerate() {
            if b >= 0x20 && b != 0xEF {
                continue;
            }
            if b < 0x20 && !matches!(b, b'\t' | b'\n' | b'\r') {
                return Err(invalid_io(format!(
                    "Illegal XML 1.0 control byte 0x{b:02X} at {}",
                    base_pos + idx
                )));
            }
            if b == 0xEF
                && idx + 2 < bytes.len()
                && bytes[idx + 1] == 0xBF
                && matches!(bytes[idx + 2], 0xBE | 0xBF)
            {
                let cp = if bytes[idx + 2] == 0xBE {
                    0xFFFE
                } else {
                    0xFFFF
                };
                return Err(invalid_io(format!(
                    "Illegal XML 1.0 character U+{cp:04X} at {}",
                    base_pos + idx
                )));
            }
        }
        Ok(())
    }

    #[inline]
    fn normalize_eol_into(valid: &[u8], pending_cr: &mut bool, out_buf: &mut Vec<u8>) {
        if !*pending_cr && !valid.contains(&b'\r') {
            out_buf.extend_from_slice(valid);
            return;
        }
        out_buf.reserve(valid.len());
        let mut i = 0usize;
        if *pending_cr {
            *pending_cr = false;
            if valid.first() == Some(&b'\n') {
                i = 1;
            }
        }
        while i < valid.len() {
            let b = valid[i];
            if b == b'\r' {
                out_buf.push(b'\n');
                if i + 1 < valid.len() {
                    if valid[i + 1] == b'\n' {
                        i += 2;
                    } else {
                        i += 1;
                    }
                } else {
                    *pending_cr = true;
                    i += 1;
                }
            } else {
                out_buf.push(b);
                i += 1;
            }
        }
    }

    fn process_valid_utf8(&mut self, valid: &[u8]) -> io::Result<()> {
        Self::check_xml10_utf8_bytes(valid, self.validator.bytes_seen)?;
        let out_start = self.out_buf.len();
        Self::normalize_eol_into(valid, &mut self.pending_cr, &mut self.out_buf);
        self.validator
            .validate_normalized(&self.out_buf[out_start..])
    }

    fn check_eof_state(&mut self) -> io::Result<()> {
        if !self.raw_carry.is_empty() {
            return Err(invalid_io("Truncated UTF-8 sequence at end of XML input"));
        }
        if self.at_stream_start && self.bom_len > 0 {
            let len = self.bom_len;
            let leftover = self.bom_buf;
            self.bom_len = 0;
            self.at_stream_start = false;
            let slice = &leftover[..len];
            if slice.starts_with(&[0xFF, 0xFE]) || slice.starts_with(&[0xFE, 0xFF]) {
                return Err(invalid_io("Non-UTF-8 (UTF-16) XML encoding is not supported"));
            }
            let s = std::str::from_utf8(slice)
                .map_err(|_| invalid_io("Invalid UTF-8 in XML input"))?;
            self.process_valid_utf8(s.as_bytes())?;
        }
        self.validator.finish_eof()
    }

    fn refill(&mut self) -> io::Result<()> {
        self.out_buf.clear();
        self.out_pos = 0;
        while self.out_buf.is_empty() && !self.eof_reached {
            let chunk = self.inner.fill_buf()?;
            if chunk.is_empty() {
                self.eof_reached = true;
                self.check_eof_state()?;
                break;
            }
            let chunk_len = chunk.len();
            let mut slice_start = 0usize;
            if self.at_stream_start {
                while self.bom_len < 3 && slice_start < chunk_len {
                    self.bom_buf[self.bom_len] = chunk[slice_start];
                    self.bom_len += 1;
                    slice_start += 1;
                }
                if self.bom_len < 3 {
                    self.inner.consume(chunk_len);
                    continue;
                }
                self.at_stream_start = false;
                if self.bom_buf.starts_with(&[0xFF, 0xFE])
                    || self.bom_buf.starts_with(&[0xFE, 0xFF])
                {
                    self.inner.consume(chunk_len);
                    return Err(invalid_io(
                        "Non-UTF-8 (UTF-16) XML encoding is not supported",
                    ));
                }
                if self.bom_buf != [0xEF, 0xBB, 0xBF] {
                    self.raw_carry.extend_from_slice(&self.bom_buf);
                }
                self.bom_len = 0;
            }

            let rem = &chunk[slice_start..];
            if self.raw_carry.is_empty() {
                match std::str::from_utf8(rem) {
                    Ok(_) => {
                        // Zero-copy fast path: validate and copy directly from
                        // `rem` into `self.out_buf`, release `self.inner`, then
                        // run the state machine in place over `self.out_buf`.
                        Self::check_xml10_utf8_bytes(rem, self.validator.bytes_seen)?;
                        let out_start = self.out_buf.len();
                        Self::normalize_eol_into(rem, &mut self.pending_cr, &mut self.out_buf);
                        self.inner.consume(chunk_len);
                        self.validator
                            .validate_normalized(&self.out_buf[out_start..])?;
                    }
                    Err(e) => {
                        let valid_len = e.valid_up_to();
                        if e.error_len().is_some() {
                            self.inner.consume(chunk_len);
                            return Err(invalid_io("Invalid UTF-8 in XML input"));
                        }
                        let out_start = self.out_buf.len();
                        if valid_len > 0 {
                            let valid = &rem[..valid_len];
                            Self::check_xml10_utf8_bytes(valid, self.validator.bytes_seen)?;
                            Self::normalize_eol_into(valid, &mut self.pending_cr, &mut self.out_buf);
                        }
                        self.raw_carry.extend_from_slice(&rem[valid_len..]);
                        self.inner.consume(chunk_len);
                        if valid_len > 0 {
                            self.validator
                                .validate_normalized(&self.out_buf[out_start..])?;
                        }
                    }
                }
            } else {
                // Stitch up to 3 carried UTF-8 bytes (or first 3 non-BOM bytes) with `rem`.
                let mut combined = std::mem::take(&mut self.raw_carry);
                combined.extend_from_slice(rem);
                self.inner.consume(chunk_len);
                match std::str::from_utf8(&combined) {
                    Ok(_) => {
                        self.process_valid_utf8(&combined)?;
                    }
                    Err(e) => {
                        let valid_len = e.valid_up_to();
                        if e.error_len().is_some() {
                            return Err(invalid_io("Invalid UTF-8 in XML input"));
                        }
                        self.raw_carry.extend_from_slice(&combined[valid_len..]);
                        if valid_len > 0 {
                            self.process_valid_utf8(&combined[..valid_len])?;
                        }
                    }
                }
            }
        }
        Ok(())
    }
}

impl<R: BufRead> BufRead for XmlGuardReader<R> {
    fn fill_buf(&mut self) -> io::Result<&[u8]> {
        if self.out_pos >= self.out_buf.len() {
            self.refill()?;
        }
        Ok(&self.out_buf[self.out_pos..])
    }

    fn consume(&mut self, amt: usize) {
        self.out_pos = (self.out_pos + amt).min(self.out_buf.len());
    }
}

impl<R: BufRead> Read for XmlGuardReader<R> {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        let avail = self.fill_buf()?;
        if avail.is_empty() {
            return Ok(0);
        }
        let n = avail.len().min(buf.len());
        buf[..n].copy_from_slice(&avail[..n]);
        self.consume(n);
        Ok(n)
    }
}

/// Detected root-element kind returned by [`sniff_xml_root`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum XmlRootKind {
    OwlXml,
    RdfXml,
}

pub(crate) fn is_xml_ncname_bytes(name: &[u8]) -> bool {
    let Ok(s) = std::str::from_utf8(name) else {
        return false;
    };
    !s.contains(':') && is_xml_name(s)
}

pub(crate) fn is_xml_qname_bytes(name: &[u8]) -> bool {
    let Ok(s) = std::str::from_utf8(name) else {
        return false;
    };
    let mut parts = s.split(':');
    match (parts.next(), parts.next(), parts.next()) {
        (Some(a), None, None) => is_xml_name(a),
        (Some(a), Some(b), None) => is_xml_name(a) && is_xml_name(b),
        _ => false,
    }
}

#[derive(Debug)]
enum SniffState {
    Prolog,
    AfterLt { buf: [u8; 9], len: usize },
    Comment { dash_run: u8 },
    Pi { prev_q: bool },
    DocType {
        in_subset: bool,
        quote: Option<u8>,
        in_comment: bool,
        dash_run: u8,
        comment_prefix: u8,
    },
    RootTag { quote: Option<u8> },
}

/// Streaming O(1)-memory XML root-element sniffer (Site 4) built directly on
/// [`XmlGuardReader`]. Skips arbitrarily large prolog comments/PIs/DOCTYPEs
/// (up to 64 MiB) in O(1) memory without buffering them, captures only the
/// root opening tag (up to 256 KiB), and resolves its namespace and attributes.
pub fn sniff_xml_root<R: BufRead>(reader: R) -> io::Result<Option<XmlRootKind>> {
    let mut guard = XmlGuardReader::new(reader);
    let mut saw_xml_prolog = false;
    let mut state = SniffState::Prolog;
    let mut root_tag: Vec<u8> = Vec::new();
    let mut prolog_bytes = 0usize;
    let mut captured_complete = false;

    'outer: loop {
        let buf = match guard.fill_buf() {
            Ok(b) => b,
            Err(_) => return Ok(None),
        };
        if buf.is_empty() {
            return Ok(None);
        }
        let chunk_len = buf.len();
        for &b in buf {
            match &mut state {
                SniffState::Prolog => {
                    prolog_bytes += 1;
                    if prolog_bytes > MAX_SNIFF_PROLOG_BYTES {
                        return Ok(None);
                    }
                    if b == b'<' {
                        state = SniffState::AfterLt {
                            buf: [0; 9],
                            len: 0,
                        };
                    } else if !is_xml_space(b) {
                        return Ok(None);
                    }
                }
                SniffState::AfterLt { buf: ab, len } => {
                    prolog_bytes += 1;
                    if prolog_bytes > MAX_SNIFF_PROLOG_BYTES {
                        return Ok(None);
                    }
                    if *len == 0 {
                        if b == b'?' {
                            saw_xml_prolog = true;
                            state = SniffState::Pi { prev_q: false };
                            continue;
                        }
                        if b == b'!' {
                            ab[0] = b'!';
                            *len = 1;
                            continue;
                        }
                        if b == b'/' {
                            return Ok(None);
                        }
                        // Found root opening tag!
                        root_tag.push(b'<');
                        root_tag.push(b);
                        if b == b'>' {
                            captured_complete = true;
                            break 'outer;
                        }
                        let quote = if b == b'"' || b == b'\'' {
                            Some(b)
                        } else {
                            None
                        };
                        state = SniffState::RootTag { quote };
                        continue;
                    }
                    if *len >= ab.len() {
                        return Ok(None);
                    }
                    ab[*len] = b;
                    *len += 1;
                    let slice = &ab[..*len];
                    if slice == b"!--" {
                        saw_xml_prolog = true;
                        state = SniffState::Comment { dash_run: 0 };
                    } else if slice.len() == 9
                        && &slice[..8] == b"!DOCTYPE"
                        && is_xml_space(slice[8])
                    {
                        saw_xml_prolog = true;
                        state = SniffState::DocType {
                            in_subset: false,
                            quote: None,
                            in_comment: false,
                            dash_run: 0,
                            comment_prefix: 0,
                        };
                    } else if !(b"!--".starts_with(slice) || b"!DOCTYPE".starts_with(slice)) {
                        return Ok(None);
                    }
                }
                SniffState::Comment { dash_run } => {
                    prolog_bytes += 1;
                    if prolog_bytes > MAX_SNIFF_PROLOG_BYTES {
                        return Ok(None);
                    }
                    if b == b'-' {
                        *dash_run = dash_run.saturating_add(1);
                    } else if b == b'>' && *dash_run == 2 {
                        state = SniffState::Prolog;
                    } else {
                        *dash_run = 0;
                    }
                }
                SniffState::Pi { prev_q } => {
                    prolog_bytes += 1;
                    if prolog_bytes > MAX_SNIFF_PROLOG_BYTES {
                        return Ok(None);
                    }
                    if *prev_q && b == b'>' {
                        state = SniffState::Prolog;
                    } else {
                        *prev_q = b == b'?';
                    }
                }
                SniffState::DocType {
                    in_subset,
                    quote,
                    in_comment,
                    dash_run,
                    comment_prefix,
                } => {
                    prolog_bytes += 1;
                    if prolog_bytes > MAX_SNIFF_PROLOG_BYTES {
                        return Ok(None);
                    }
                    if *in_comment {
                        if b == b'-' {
                            *dash_run = dash_run.saturating_add(1);
                        } else if b == b'>' && *dash_run == 2 {
                            *in_comment = false;
                            *dash_run = 0;
                        } else {
                            *dash_run = 0;
                        }
                        continue;
                    }
                    if let Some(q) = *quote {
                        if b == q {
                            *quote = None;
                        }
                        continue;
                    }
                    if !*in_subset && b == b'>' {
                        state = SniffState::Prolog;
                        continue;
                    }
                    if *in_subset {
                        match (*comment_prefix, b) {
                            (_, b'<') => *comment_prefix = 1,
                            (1, b'!') => *comment_prefix = 2,
                            (2, b'-') => *comment_prefix = 3,
                            (3, b'-') => {
                                *in_comment = true;
                                *comment_prefix = 0;
                                *dash_run = 0;
                            }
                            _ => {
                                *comment_prefix = 0;
                                match b {
                                    b'"' | b'\'' => *quote = Some(b),
                                    b']' => *in_subset = false,
                                    _ => {}
                                }
                            }
                        }
                    } else {
                        match b {
                            b'"' | b'\'' => *quote = Some(b),
                            b'[' => *in_subset = true,
                            _ => {}
                        }
                    }
                }
                SniffState::RootTag { quote } => {
                    if root_tag.len() >= MAX_SNIFF_ROOT_TAG_BYTES {
                        return Ok(None);
                    }
                    root_tag.push(b);
                    if let Some(q) = *quote {
                        if b == q {
                            *quote = None;
                        }
                    } else {
                        match b {
                            b'"' | b'\'' => *quote = Some(b),
                            b'>' => {
                                captured_complete = true;
                                break 'outer;
                            }
                            _ => {}
                        }
                    }
                }
            }
        }
        guard.consume(chunk_len);
    }

    if !captured_complete || root_tag.len() < 3 {
        return Ok(None);
    }
    // Convert `<Name ...>` into self-closing `<Name .../>` so NsReader parses
    // the single opening tag cleanly without expecting a closing tag.
    if !root_tag.ends_with(b"/>") {
        let len = root_tag.len();
        root_tag[len - 1] = b'/';
        root_tag.push(b'>');
    }

    let mut ns_reader = quick_xml::NsReader::from_reader(root_tag.as_slice());
    let mut ev_buf = Vec::new();
    match ns_reader.read_resolved_event_into(&mut ev_buf) {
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
                    let (ans, alocal) = ns_reader.resolve_attribute(attr.key);
                    alocal.as_ref() == b"about"
                        && matches!(
                            ans,
                            quick_xml::name::ResolveResult::Bound(n)
                                if n.into_inner() == b"http://www.w3.org/1999/02/22-rdf-syntax-ns#"
                        )
                });
                return Ok(Some(if has_rdf_about {
                    XmlRootKind::RdfXml
                } else {
                    XmlRootKind::OwlXml
                }));
            }
            if local.as_ref() == b"RDF"
                && ns_bytes == Some(b"http://www.w3.org/1999/02/22-rdf-syntax-ns#".as_slice())
            {
                return Ok(Some(XmlRootKind::RdfXml));
            }
            let has_xmlns = e.attributes().flatten().any(|attr| {
                let key = attr.key.as_ref();
                key == b"xmlns" || key.starts_with(b"xmlns:")
            });
            if is_xml_qname_bytes(e.name().as_ref()) && (saw_xml_prolog || has_xmlns) {
                return Ok(Some(XmlRootKind::RdfXml));
            }
            Ok(None)
        }
        _ => Ok(None),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Cursor;

    fn read_guarded(input: &[u8]) -> io::Result<(String, BTreeMap<String, String>)> {
        let mut g = XmlGuardReader::new(Cursor::new(input));
        let mut out = String::new();
        g.read_to_string(&mut out)?;
        Ok((out, g.entities().clone()))
    }

    #[test]
    fn accepts_plain_string_and_real_corpus_doctype_extensions() {
        let xml = concat!(
            "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n",
            "<!DOCTYPE Ontology [\n",
            "  <!-- valid comment -->\n",
            "  <!ENTITY xsd \"http://www.w3.org/2001/XMLSchema#\">\n",
            "  <!ENTITY Dravet \"http://ex.org/#Dravet&#39;\">\n",
            "  <!ENTITY Women \"http://ex.org/#Women&apos;\">\n",
            "  <!ENTITY Meissner \"http://ex.org/#Meissner&#8217;\">\n",
            "]>\n",
            "<Ontology/>",
        );
        let (_, ents) = read_guarded(xml.as_bytes()).expect("valid DOCTYPE");
        assert_eq!(ents.get("xsd").map(String::as_str), Some("http://www.w3.org/2001/XMLSchema#"));
        assert_eq!(ents.get("Dravet").map(String::as_str), Some("http://ex.org/#Dravet'"));
        assert_eq!(ents.get("Women").map(String::as_str), Some("http://ex.org/#Women'"));
        assert_eq!(
            ents.get("Meissner").map(String::as_str),
            Some("http://ex.org/#Meissner\u{2019}")
        );
    }

    #[test]
    fn refuses_nested_markup_and_oversized_dtd_constructs() {
        let bad_cases = [
            "<!DOCTYPE Ontology [ <!ENTITY a \"x\"><!ENTITY b \"&a;\"> ]><Ontology/>",
            "<!DOCTYPE Ontology [ <!ENTITY a \"&#38;b;\"> ]><Ontology/>",
            "<!DOCTYPE Ontology [ <!ENTITY a \"&#60;tag/\"> ]><Ontology/>",
            "<!DOCTYPE Ontology [ <!ENTITY a \"]]&#62;\"> ]><Ontology/>",
            "<!DOCTYPE Ontology [ <!ENTITY a \">\"> ]><Ontology/>",
            "<!DOCTYPE Ontology [ <!ENTITY a \"]\"> ]><Ontology/>",
            "<!DOCTYPE Ontology [ <!ENTITY a \"a\r\nb\"> ]><Ontology/>",
            "<!DOCTYPE Ontology [ <!ENTITY a \"a\nb\"> ]><Ontology/>",
            "<!DOCTYPE Ontology [ <!ENTITY % p \"x\"> ]><Ontology/>",
            "<!DOCTYPE Ontology [ <!ELEMENT Ontology ANY> ]><Ontology/>",
            "<!DOCTYPE Ontology [ <!ATTLIST Literal datatypeIRI CDATA \"x\"> ]><Ontology/>",
            "<!DOCTYPE Ontology [ <?pi x?> ]><Ontology/>",
            "<!DOCTYPE Ontology SYSTEM \"http://ex.org/a.dtd\"><Ontology/>",
            "<!DOCTYPE Ontology [ <!ENTITY a SYSTEM \"file:///etc/passwd\"> ]><Ontology/>",
            "<!DOCTYPE Ontology [ <!ENTITY lt \"foo\"> ]><Ontology/>",
            "<!DOCTYPE Ontology [] trailing><Ontology/>",
        ];
        for case in bad_cases {
            assert!(read_guarded(case.as_bytes()).is_err(), "expected refusal: {case}");
        }
        // Oversized entity name (> 256 bytes)
        let long_name = "a".repeat(257);
        let s = format!("<!DOCTYPE r [ <!ENTITY {long_name} \"x\"> ]><r/>");
        assert!(read_guarded(s.as_bytes()).is_err());
        // Oversized entity value (> 4096 bytes)
        let long_val = "x".repeat(4097);
        let s = format!("<!DOCTYPE r [ <!ENTITY a \"{long_val}\"> ]><r/>");
        assert!(read_guarded(s.as_bytes()).is_err());
        // Too many entities (> 1024)
        let mut many = String::from("<!DOCTYPE r [\n");
        for i in 0..1025 {
            many.push_str(&format!("<!ENTITY e{i} \"v\">\n"));
        }
        many.push_str("]><r/>");
        assert!(read_guarded(many.as_bytes()).is_err());
    }

    #[test]
    fn enforces_xml_decl_comments_cdata_and_eol_normalization() {
        // BOM + XMLDecl + CDATA CRLF + standalone CR normalized to LF, &#13; untouched.
        let mut raw = vec![0xEF, 0xBB, 0xBF];
        raw.extend_from_slice(b"<?xml version=\"1.0\" encoding=\"UTF-8\"?>\r\n<r><![CDATA[a\r\nb\rc]]>d&#13;e</r>");
        let (out, _) = read_guarded(&raw).expect("valid XML");
        assert_eq!(out, "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n<r><![CDATA[a\nb\nc]]>d&#13;e</r>");

        // Well-formedness rejections
        for bad in [
            " <?xml version=\"1.0\"?><r/>",
            "<!-- c --><?xml version=\"1.0\"?><r/>",
            "<?xml version=\"1.0\"?><?xml version=\"1.0\"?><r/>",
            "<?xml version=\"1.0\" bogus=\"1\"?><r/>",
            "<?xml ?><r/>",
            "<?xMl ok?><r/>",
            "<?pi?foo?><r/>",
            "<r><!-- a -- b --></r>",
            "<r><!---></r>",
            "<r><!-----></r>",
            "<r>a]]>b</r>",
            "<r a=\"x<y\"/>",
        ] {
            assert!(read_guarded(bad.as_bytes()).is_err(), "expected reject: {bad}");
        }
        // `]]>` in attribute values is legal XML 1.0 §2.4
        assert!(read_guarded(b"<r a=\"x]]>y\"/>").is_ok());
        // Empty comment `<!---->` is legal
        assert!(read_guarded(b"<r><!----></r>").is_ok());
        // `<?xml-stylesheet ...?>` and `<?pi?>` are legal PIs
        assert!(read_guarded(b"<?xml-stylesheet type=\"text/xsl\" href=\"a.xsl\"?><r/>").is_ok());
        assert!(read_guarded(b"<?pi?><r/>").is_ok());
    }

    #[test]
    fn sniff_xml_root_handles_large_prolog_and_formats() {
        let mut big = String::from("<?xml version=\"1.0\"?>\n<!-- ");
        big.push_str(&"x".repeat(5 * 1024 * 1024));
        big.push_str(" -->\n<Ontology xmlns=\"http://www.w3.org/2002/07/owl#\"/>");
        assert_eq!(
            sniff_xml_root(Cursor::new(big.as_bytes())).unwrap(),
            Some(XmlRootKind::OwlXml)
        );
        let rdf_ont = b"<owl:Ontology xmlns:owl=\"http://www.w3.org/2002/07/owl#\" xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\" rdf:about=\"http://ex.org/o\"/>";
        assert_eq!(
            sniff_xml_root(Cursor::new(&rdf_ont[..])).unwrap(),
            Some(XmlRootKind::RdfXml)
        );
        let ttl = b"<http://ex.org/a> <http://ex.org/p> <http://ex.org/b> .\n";
        assert_eq!(sniff_xml_root(Cursor::new(&ttl[..])).unwrap(), None);
    }
}
