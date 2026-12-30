//! Exact source pass: an n-ary `DisjointClasses` or a `DisjointUnion` with an
//! operand that is not a class name is written as axioms that say the same
//! and that no later source rewrite can weaken (reviewer finding F3 of the
//! 2.1.5 work, a wrong answer of every release up to 2.1.4).
//!
//! `DisjointClasses(C1 .. Cn)` says that the Ci are pairwise disjoint, where
//! operands that are the same expression count once
//! (`parse::structural_key`). The parser decides "the same expression" on the
//! text it gets. Source rewrites that run before it can write two DIFFERENT
//! operands with the same members as one text: `DataSomeValuesFrom(p
//! rdfs:Literal)` and `DataMinCardinality(1 p)` both become the fresh class
//! "has p"; a defined datatype is replaced by its definition; a restriction
//! over `owl:bottomObjectProperty` becomes `owl:Thing`; `DataUnionOf(xsd:integer
//! xsd:int)` becomes `xsd:integer`. In an n-ary axiom the parser then took the
//! second as a repeat of the first and the disjointness of the two, which
//! makes both empty, was lost: "consistent" for an inconsistent ontology.
//!
//! This pass runs on the input as the user wrote it, before every other
//! rewrite ([`crate::orchestrate::input`]). Each operand that is not a class
//! name gets a BINARY axiom with every other operand. A binary axiom cannot
//! lose its pair: when a rewrite makes the two operands the same text `Z`,
//! the parser reads `DisjointClasses(Z Z)` as "`Z` is empty", which is what
//! two disjoint operands with the same members mean. The class names among
//! the operands stay in one n-ary axiom (no rewrite writes one user class
//! name as another), so an axiom over thousands of names with a few
//! restrictions grows linearly, and an axiom of names only, or one that is
//! binary already, is not touched at all.
//!
//!   DisjointClasses(N1 .. Nk X1 .. Xm)  ->  DisjointClasses(N1 .. Nk)
//!                                           DisjointClasses(Xi Nj)  for all i, j
//!                                           DisjointClasses(Xi Xj)  for i < j
//!   DisjointUnion(D C1 .. Cn)           ->  EquivalentClasses(D ObjectUnionOf(C1 .. Cn))
//!                                           and the axioms above for C1 .. Cn
//!
//! Both are the definitions of the axioms (OWL 2 direct semantics, 2.3.1),
//! so the pass changes no model. `owl:Thing` and `owl:Nothing` count as
//! "not a class name" here: a rewrite can produce them.
use super::parse::{serialize_node, structural_key};
use super::sexpr::{Node, Parser};

const THING: &str = "<http://www.w3.org/2002/07/owl#Thing>";
const NOTHING: &str = "<http://www.w3.org/2002/07/owl#Nothing>";

/// One axiom. The annotations of the source axiom (`notes`) go to the first
/// axiom written for it and are then used up: written on every piece they
/// would be counted several times in the note about ignored annotations.
fn push_axiom(out: &mut String, head: &str, notes: &mut String, operands: &[&str]) {
    out.push_str(head);
    out.push('(');
    out.push_str(notes);
    notes.clear();
    out.push_str(&operands.join(" "));
    out.push_str(")\n");
}

/// The disjointness of `operands` (pairwise different expressions), written
/// as described in the module text.
fn push_disjointness(out: &mut String, notes: &mut String, operands: &[(String, bool)]) {
    let names: Vec<&str> = operands.iter().filter(|(_, name)| *name).map(|(text, _)| text.as_str()).collect();
    let others: Vec<&str> = operands.iter().filter(|(_, name)| !*name).map(|(text, _)| text.as_str()).collect();
    if names.len() >= 2 {
        push_axiom(out, "DisjointClasses", notes, &names);
    }
    for (i, other) in others.iter().enumerate() {
        for name in &names {
            push_axiom(out, "DisjointClasses", notes, &[other, name]);
        }
        for second in &others[i + 1..] {
            push_axiom(out, "DisjointClasses", notes, &[other, second]);
        }
    }
}

/// Whether the file can contain an axiom this pass rewrites: it has the word
/// `DisjointClasses` or `DisjointUnion` somewhere. Reads the file once in
/// pieces and keeps nothing, so a file of several gigabytes without such an
/// axiom costs one pass and no memory.
pub fn file_mentions_disjointness(path: &std::path::Path) -> std::io::Result<bool> {
    use std::io::Read;
    const WORDS: [&[u8]; 2] = [b"DisjointClasses", b"DisjointUnion"];
    const KEEP: usize = 16; // longer than either word
    let mut file = std::fs::File::open(path)?;
    let mut buffer = vec![0u8; 1 << 20];
    let mut held = 0;
    loop {
        let read = file.read(&mut buffer[held..])?;
        if read == 0 {
            return Ok(false);
        }
        let bytes = &buffer[..held + read];
        let mut i = 0;
        while let Some(at) = bytes[i..].iter().position(|&b| b == b'D') {
            let rest = &bytes[i + at..];
            if WORDS.iter().any(|word| rest.starts_with(word)) {
                return Ok(true);
            }
            i += at + 1;
        }
        // A word cut by the end of this piece is found with the next one.
        let keep = bytes.len().min(KEEP);
        let from = bytes.len() - keep;
        buffer.copy_within(from..from + keep, 0);
        held = keep;
    }
}

/// The source with those axioms written apart, or `None` when there is
/// nothing to write (also for a text that cannot be read: the validation that
/// follows reports it).
pub fn encode(text: &str) -> Option<String> {
    if !text.contains("DisjointClasses") && !text.contains("DisjointUnion") {
        return None;
    }
    let mut p = Parser::new(text);
    let prefixes = super::iri::parse_prefixes_from_parser(&mut p).ok()?;
    let at = |token: Option<&str>| token.map_or(text.len(), |t| t.as_ptr() as usize - text.as_ptr() as usize);
    if (p.next_tok(), p.next_tok()) != (Some("Ontology"), Some("(")) {
        return None;
    }
    let mut out = String::new();
    let mut copied = 0;
    while let Some(head) = p.peek().filter(|t| *t != ")") {
        if !matches!(head, "DisjointClasses" | "DisjointUnion") {
            p.skip_node().ok()?;
            continue;
        }
        let start = at(Some(head));
        let node = p.parse().ok()?;
        let end = at(p.peek());
        let Node::List(_, raw) = &node else { continue };
        let union = head == "DisjointUnion";
        let annotations = raw.iter().take_while(|a| a.head() == Some("Annotation")).count();
        let args = &raw[annotations..];
        // Malformed axioms are left to the validation and to the parser.
        if args.len() < if union { 3 } else { 2 }
            || args.iter().any(|a| a.head() == Some("Annotation"))
            || (union && args[0].as_atom().is_none())
        {
            continue;
        }
        let written = if union { &args[1..] } else { args };
        // The operands that are different expressions, each at its first place.
        let mut seen = std::collections::HashSet::new();
        let mut operands: Vec<(String, bool)> = Vec::new();
        for operand in written {
            let key = structural_key(operand, &prefixes);
            let name = operand.as_atom().is_some() && key != THING && key != NOTHING;
            if seen.insert(key) {
                operands.push((serialize_node(operand), name));
            }
        }
        // Class names only, or a binary axiom: safe as written.
        if operands.iter().all(|(_, name)| *name) || (!union && written.len() == 2) {
            continue;
        }
        out.push_str(&text[copied..start]);
        copied = end;
        let mut notes = String::new();
        for annotation in &raw[..annotations] {
            notes.push_str(&serialize_node(annotation));
            notes.push(' ');
        }
        if union {
            let defined = serialize_node(&args[0]);
            if let [(only, _)] = operands.as_slice() {
                push_axiom(&mut out, "EquivalentClasses", &mut notes, &[&defined, only]);
            } else {
                let parts: Vec<&str> = operands.iter().map(|(text, _)| text.as_str()).collect();
                let union_of = format!("ObjectUnionOf({})", parts.join(" "));
                push_axiom(&mut out, "EquivalentClasses", &mut notes, &[&defined, &union_of]);
            }
            push_disjointness(&mut out, &mut notes, &operands);
        } else if let [(only, _)] = operands.as_slice() {
            // One expression written three times or more: the parser reads
            // the binary form the same way (one operand, made empty).
            push_axiom(&mut out, "DisjointClasses", &mut notes, &[only, only]);
        } else {
            push_disjointness(&mut out, &mut notes, &operands);
        }
    }
    if copied == 0 {
        return None;
    }
    out.push_str(&text[copied..]);
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::encode;

    fn body(axioms: &str) -> Option<String> {
        let text = format!("Prefix(:=<urn:t:>)\nOntology(<urn:t:o>\n{axioms}\n)\n");
        let out = encode(&text)?;
        let inner = out.strip_prefix("Prefix(:=<urn:t:>)\nOntology(<urn:t:o>\n").expect("the head is kept");
        Some(inner.strip_suffix(")\n").expect("the end is kept").trim().to_string())
    }

    #[test]
    fn axioms_of_names_and_binary_axioms_are_not_touched() {
        let _test_env = crate::test_env::read();
        for axioms in [
            "SubClassOf(:A :B)",
            "DisjointClasses(:A :B :C :A)",
            "DisjointUnion(:D :A :B :C)",
            "DisjointClasses(ObjectSomeValuesFrom(:r :A) ObjectSomeValuesFrom(:r :B))",
            "DisjointClasses(:A owl:Thing)",
            // Not axioms: the same words in an annotation value and in an IRI.
            "AnnotationAssertion(:n :A \"DisjointClasses(:A ObjectComplementOf(:A) :B)\")",
            "SubClassOf(<urn:DisjointUnion(x)> :B)",
            // Malformed: left to the validation.
            "DisjointClasses(ObjectComplementOf(:A))",
            "DisjointUnion(ObjectComplementOf(:D) :A :B)",
        ] {
            assert_eq!(body(axioms), None, "{axioms}");
        }
    }

    #[test]
    fn an_operand_that_is_not_a_name_gets_binary_axioms() {
        let _test_env = crate::test_env::read();
        assert_eq!(
            body("DisjointClasses(:B DataSomeValuesFrom(:p rdfs:Literal) DataMinCardinality(1 :p))").unwrap(),
            "DisjointClasses(DataSomeValuesFrom(:p rdfs:Literal) :B)\n\
             DisjointClasses(DataSomeValuesFrom(:p rdfs:Literal) DataMinCardinality(1 :p))\n\
             DisjointClasses(DataMinCardinality(1 :p) :B)"
        );
        // The names stay together; the same expression written again is one operand.
        assert_eq!(
            body("DisjointClasses(:A :B ObjectUnionOf(:C :D) <urn:t:A> ObjectUnionOf(:D :C) owl:Thing)").unwrap(),
            "DisjointClasses(:A :B)\n\
             DisjointClasses(ObjectUnionOf(:C :D) :A)\n\
             DisjointClasses(ObjectUnionOf(:C :D) :B)\n\
             DisjointClasses(ObjectUnionOf(:C :D) owl:Thing)\n\
             DisjointClasses(owl:Thing :A)\n\
             DisjointClasses(owl:Thing :B)"
        );
        // One expression three times: one operand, as the binary form.
        assert_eq!(
            body("DisjointClasses(ObjectComplementOf(:A) ObjectComplementOf(:A) ObjectComplementOf(<urn:t:A>))").unwrap(),
            "DisjointClasses(ObjectComplementOf(:A) ObjectComplementOf(:A))"
        );
        // Three operands as written, two of them one expression.
        assert_eq!(
            body("DisjointClasses(ObjectComplementOf(:A) :B ObjectComplementOf(:A))").unwrap(),
            "DisjointClasses(ObjectComplementOf(:A) :B)"
        );
    }

    #[test]
    fn the_file_test_finds_the_words_across_pieces() {
        let _test_env = crate::test_env::read();
        let path = crate::orchestrate::tmpfile::TempPath::new("-disjoint-words.ofn");
        for (text, expected) in [
            (String::new(), false),
            ("Declaration(Class(<urn:D>)) DisjointObjectProperties(<urn:p> <urn:q>) D".to_string(), false),
            ("x DisjointUnion(".to_string(), true),
            // The word starts 7 bytes before the end of the first piece of 1 MiB.
            (format!("{}DisjointClasses(<urn:A> <urn:B>)", "D".repeat((1 << 20) - 7)), true),
            (format!("{}DisjointClasse", "D ".repeat(1 << 20)), false),
        ] {
            std::fs::write(path.path(), &text).unwrap();
            assert_eq!(super::file_mentions_disjointness(path.path()).unwrap(), expected, "{} bytes", text.len());
        }
    }

    #[test]
    fn annotations_are_written_once() {
        let _test_env = crate::test_env::read();
        assert_eq!(
            body("DisjointClasses(Annotation(:n \"x\") :A :B ObjectComplementOf(:C))").unwrap(),
            "DisjointClasses(Annotation(:n \"x\") :A :B)\n\
             DisjointClasses(ObjectComplementOf(:C) :A)\n\
             DisjointClasses(ObjectComplementOf(:C) :B)"
        );
    }

    #[test]
    fn a_disjoint_union_is_its_definition() {
        let _test_env = crate::test_env::read();
        assert_eq!(
            body("DisjointUnion(Annotation(:n \"x\"@en) :D :A DataHasValue(:p \"1\"^^xsd:integer))").unwrap(),
            "EquivalentClasses(Annotation(:n \"x\"@en) :D ObjectUnionOf(:A DataHasValue(:p \"1\"^^xsd:integer)))\n\
             DisjointClasses(DataHasValue(:p \"1\"^^xsd:integer) :A)"
        );
        assert_eq!(
            body("DisjointUnion(:D ObjectComplementOf(:A) ObjectComplementOf(:A))").unwrap(),
            "EquivalentClasses(:D ObjectComplementOf(:A))"
        );
        assert_eq!(
            body("SubClassOf(:A :B) # note\nDisjointUnion(:D :A owl:Nothing)\nSubClassOf(:B :C)").unwrap(),
            "SubClassOf(:A :B) # note\nEquivalentClasses(:D ObjectUnionOf(:A owl:Nothing))\n\
             DisjointClasses(owl:Nothing :A)\nSubClassOf(:B :C)"
        );
    }
}
