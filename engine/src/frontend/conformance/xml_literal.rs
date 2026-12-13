//! Validate self-contained, namespace-well-formed XML content without I/O.
use quick_xml::{events::Event, name::ResolveResult, NsReader};

fn qname(name: &[u8]) -> bool {
    let Ok(name) = std::str::from_utf8(name) else { return false };
    let parts: Vec<_> = name.split(':').collect();
    parts.len() <= 2 && parts.iter().all(|part| part.chars().next().is_some_and(super::lexical::name_start)
        && part.chars().all(super::lexical::name_char))
}
fn characters(text: &str) -> bool {
    text.chars()
        .all(|c| horned_owl::io::xml_dtd::is_xml10_char(c as u32))
}
pub(super) fn check(text: &str) -> Result<(), String> {
    let error = || "invalid OWL 2 DL input: rdf:XMLLiteral is not self-contained, namespace-well-formed XML content".to_owned();
    let source = format!("<kmLiteralRoot>{text}</kmLiteralRoot>");
    let mut reader = NsReader::from_str(&source);
    reader.config_mut().check_comments = true;
    let mut depth = 0usize;
    loop {
        let (namespace, event) = reader.read_resolved_event().map_err(|_|error())?;
        if matches!(namespace, ResolveResult::Unknown(_)) { return Err(error()); }
        let opens_element = matches!(&event, Event::Start(_));
        match event {
            Event::Start(element) | Event::Empty(element) => {
                if !qname(element.name().as_ref()) { return Err(error()); }
                let mut expanded_attributes = std::collections::BTreeSet::new();
                for attribute in element.attributes() {
                    let attribute = attribute.map_err(|_|error())?;
                    if !qname(attribute.key.as_ref()) { return Err(error()); }
                    if attribute.value.contains(&b'<') { return Err(error()); }
                    let value = attribute.unescape_value().map_err(|_|error())?;
                    if !characters(&value) { return Err(error()); }
                    if attribute.key.as_ref().starts_with(b"xmlns:") && value.is_empty() { return Err(error()); }
                    if attribute.key.as_ref()==b"xmlns" || attribute.key.as_ref().starts_with(b"xmlns:") { continue; }
                    let (namespace, local) = reader.resolve_attribute(attribute.key);
                    let namespace = match namespace {
                        ResolveResult::Unknown(_) => return Err(error()),
                        ResolveResult::Bound(ns) => ns.as_ref().to_vec(),
                        ResolveResult::Unbound => Vec::new(),
                    };
                    if !expanded_attributes.insert((namespace,local.as_ref().to_vec())) { return Err(error()); }
                }
                depth += usize::from(opens_element);
            }
            Event::Text(value) => {
                if value.as_ref().windows(3).any(|v|v==b"]]>") || !characters(&value.unescape().map_err(|_|error())?) { return Err(error()); }
            }
            Event::Comment(value) => {
                let raw = std::str::from_utf8(value.as_ref()).map_err(|_| error())?;
                if horned_owl::io::xml_dtd::check_xml_comment_body(raw, 0).is_err() {
                    return Err(error());
                }
            }
            Event::PI(value) => {
                let raw = std::str::from_utf8(value.as_ref()).map_err(|_| error())?;
                if !qname(value.target())
                    || horned_owl::io::xml_dtd::check_xml_pi_content(raw, 0).is_err()
                {
                    return Err(error());
                }
            }
            Event::DocType(_) | Event::Decl(_) => return Err(error()),
            Event::End(_) => { depth = depth.checked_sub(1).ok_or_else(error)?; if depth==0 && reader.buffer_position() as usize != source.len() { return Err(error()); } }
            Event::Eof => return if depth != 0 { Err(error()) } else if crate::frontend::datatypes::xml_canonical_text(text) == Some(false) {
                // RDF Concepts 5.1: the lexical space is exclusive canonical
                // XML; a well-formed but non-canonical form is ill-typed.
                Err("invalid OWL 2 DL input: rdf:XMLLiteral lexical form is not exclusive canonical XML".to_owned())
            } else { Ok(()) },
            _ => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use super::check;
    #[test]
    fn accepts_xml_content_and_rejects_unbound_or_malformed_markup() {
        let _test_env = crate::test_env::read();
        for value in ["", "text &amp; more", "<a></a><b></b>", "<p:a xmlns:p='urn:p' p:x='1'/>", "<!--ok--><?target data?>",
            "\n  <i>g<sub>n</sub>\n  </i>\n", "wèi le", "a &lt; b &gt; c"] {
            assert!(check(value).is_ok(), "{value}");
        }
        for value in ["<a x='<b'/>", "bad]]>text", "<a xmlns:p=''/>", "<a>", "<a></b>", "<p:a/>", "<a p:x='1'/>", "&unknown;", "&#0;", "<!--a--b-->", "<?xml version='1.0'?>", "</kmLiteralRoot><x>", "<a xmlns:p='urn:x' xmlns:q='urn:x' p:x='1' q:x='2'/>"] {
            assert!(check(value).is_err(), "{value}");
        }
    }
    #[test]
    fn rejects_well_formed_non_canonical_forms() {
        let _test_env = crate::test_env::read();
        for value in ["<a/>", "a > b", "&#65;", "&quot;", "<![CDATA[x]]>", "<a >x</a>", "<a>x</a >", "a\rb"] {
            assert!(check(value).is_err(), "{value}");
        }
    }
}
