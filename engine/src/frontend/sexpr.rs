//! Tokeniser + s-expression parser for OWL functional syntax.
//!
//! Port of `frontend.tokenize` (the `_TOK` regex) and the `class P`
//! recursive-descent parser in `engine/py/frontend.py`, reworked to be
//! zero-copy: tokens are `&str` slices into the source text (no per-token heap
//! allocation) and are produced lazily by an iterator, so the token stream is
//! never materialised. A parsed node is either an atom slice or a
//! `(head, [args])` pair borrowing from the source.

/// A parsed s-expression node: a bare token, or a head with arguments. Borrows
/// the source text (token slices), so it costs no string allocations.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Node<'a> {
    Atom(&'a str),
    List(&'a str, Vec<Node<'a>>),
}

impl<'a> Node<'a> {
    pub fn as_atom(&self) -> Option<&'a str> {
        match self {
            Node::Atom(s) => Some(s),
            _ => None,
        }
    }
    pub fn head(&self) -> Option<&'a str> {
        match self {
            Node::List(h, _) => Some(h),
            _ => None,
        }
    }
}

/// Lazy tokeniser. Port of `frontend.tokenize` / `_TOK`:
/// `\s+ | (<[^>]*>) | (#[^\n\r]*) | ([()]) | ("(?:[^"\\]|\\.)*") | ([^\s()]+)`.
/// IRIs `<...>` are matched before the comment rule so a `#` inside an IRI is
/// not treated as a comment. Comments (the `#...` group) are dropped.
#[derive(Clone)]
pub struct Tokens<'a> {
    text: &'a str,
    i: usize,
}

const WHITESPACE: u8 = 1;
const ATOM_END: u8 = 2;

/// Byte classes for the tokenizer. `WHITESPACE` is the OWL 2 functional
/// syntax whitespace of FSS 2.3: U+20, U+9, U+A and U+D, nothing else. The
/// tokenizer used to take the per-byte `char::is_whitespace` set, which adds
/// VT, FF and the bytes 0x85 and 0xA0; the last two occur inside the UTF-8
/// encoding of characters such as `à` (C3 A0), so a bare word containing one
/// was cut inside a character and the slice panicked. `ATOM_END` adds
/// OWL 2 functional-syntax token delimiters `(`, `)`, `<`, `"`, `#`, `=`, `^`
/// so adjacent terminals (`Prefix(p:=<...>)`, `SubClassOf(:A<http://b>)`,
/// `:A#comment`, `_:b1#comment`, `"5"^^xsd:integer`, `"5"^^ xsd:integer`,
/// `"5"^^<http://a(b)>`) tokenize identically to the W3C OWL 2 FSS grammar.
/// Inside `Tokens::next`, `#` stays part of an atom only for OWLAPI-style URI
/// blank-node IDs (`_:scheme:...#genid1`), which have a second `:` before `#`.
const BYTE_CLASS: [u8; 256] = {
    let mut table = [0u8; 256];
    let mut b = 0;
    while b < 256 {
        if matches!(b, 0x09 | 0x0A | 0x0D | 0x20) {
            table[b] = WHITESPACE | ATOM_END;
        } else if matches!(
            b as u8,
            b'(' | b')' | b'<' | b'"' | b'#' | b'=' | b'^'
        ) {
            table[b] = ATOM_END;
        }
        b += 1;
    }
    table
};

/// Index of the first `needle` at or after `i`, or `bytes.len()`. Scans eight
/// bytes per step (SWAR zero-byte test); the result equals the plain
/// byte-by-byte scan's.
#[inline]
fn find_byte(bytes: &[u8], mut i: usize, needle: u8) -> usize {
    const LO: u64 = 0x0101_0101_0101_0101;
    const HI: u64 = 0x8080_8080_8080_8080;
    let n = bytes.len();
    let pattern = LO.wrapping_mul(needle as u64);
    while i + 8 <= n {
        let mut word = [0u8; 8];
        word.copy_from_slice(&bytes[i..i + 8]);
        let word = u64::from_le_bytes(word) ^ pattern;
        // A zero byte in `word` marks a match; the lowest flagged byte is
        // always a true zero, so `trailing_zeros` finds the first match.
        let found = word.wrapping_sub(LO) & !word & HI;
        if found != 0 {
            return i + (found.trailing_zeros() / 8) as usize;
        }
        i += 8;
    }
    while i < n && bytes[i] != needle {
        i += 1;
    }
    i
}

pub fn tokens(text: &str) -> Tokens<'_> {
    Tokens { text, i: 0 }
}

impl<'a> Iterator for Tokens<'a> {
    type Item = &'a str;

    fn next(&mut self) -> Option<&'a str> {
        let bytes = self.text.as_bytes();
        let n = bytes.len();
        let mut i = self.i;
        while i < n {
            let c = bytes[i] as char;
            if BYTE_CLASS[bytes[i] as usize] & WHITESPACE != 0 {
                i += 1;
                continue;
            }
            if c == '<' {
                // IRI: <[^>]*>
                let start = i;
                i += 1;
                i = find_byte(bytes, i, b'>');
                if i < n {
                    i += 1; // consume '>'
                }
                self.i = i;
                return Some(&self.text[start..i]);
            }
            if c == '#' {
                // A comment ends at the next LF or CR (FSS 2.3); a document
                // with CR line ends must not lose the rest of its text.
                while i < n && bytes[i] != b'\n' && bytes[i] != b'\r' {
                    i += 1;
                }
                continue;
            }
            if c == '(' || c == ')' || c == '=' {
                self.i = i + 1;
                return Some(&self.text[i..i + 1]);
            }
            if c == '^' {
                if bytes.get(i + 1) == Some(&b'^') {
                    self.i = i + 2;
                    return Some(&self.text[i..i + 2]);
                }
                self.i = i + 1;
                return Some(&self.text[i..i + 1]);
            }
            if c == '"' {
                // string literal: "(?:[^"\\]|\\.)*"
                let start = i;
                i += 1;
                while i < n {
                    let b = bytes[i];
                    if b == b'\\' {
                        i += 2;
                        continue;
                    }
                    if b == b'"' {
                        i += 1;
                        break;
                    }
                    i += 1;
                }
                // a `\\` escape can step past the end of the text
                if i > n {
                    i = n;
                }
                self.i = i;
                return Some(&self.text[start..i]);
            }
            // atom: stops at ATOM_END (including '#'), except inside OWLAPI-style
            // URI blank-node IDs (`_:scheme:...#genid1`) where `:` already appeared
            // after `_:` (impossible in any valid SPARQL BLANK_NODE_LABEL).
            let start = i;
            while i < n {
                let b = bytes[i];
                if BYTE_CLASS[b as usize] & ATOM_END != 0 {
                    if b == b'#'
                        && i > start + 2
                        && bytes[start] == b'_'
                        && bytes[start + 1] == b':'
                        && bytes[start + 2..i].contains(&b':')
                    {
                        i += 1;
                        continue;
                    }
                    break;
                }
                i += 1;
            }
            self.i = i;
            return Some(&self.text[start..i]);
        }
        self.i = i;
        None
    }
}

/// Eager tokenisation (kept for tests / small inputs).
pub fn tokenize(text: &str) -> Vec<&str> {
    tokens(text).collect()
}

/// True iff the first two OWL 2 Functional-Syntax tokens of `text` (skipping
/// leading whitespace and `#` comments) are `keyword` followed by `(`.
pub fn starts_with_keyword_call(text: &str, keyword: &str) -> bool {
    let mut toks = tokens(text);
    toks.next() == Some(keyword) && toks.next() == Some("(")
}

/// True iff `text` contains any OWL 2 Functional-Syntax construct whose head
/// token is in `keywords` followed immediately by `(` (ignoring whitespace,
/// line breaks, `#` comments, string literals, and `<...>` IRIs).
///
/// Fast-returns `false` without tokenizing when no keyword substring appears in
/// `text`.
pub fn has_any_keyword_call(text: &str, keywords: &[&str]) -> bool {
    if !keywords.iter().any(|k| text.contains(k)) {
        return false;
    }
    let mut toks = tokens(text).peekable();
    while let Some(tok) = toks.next() {
        if keywords.contains(&tok) && toks.peek() == Some(&"(") {
            return true;
        }
    }
    false
}

/// True iff `text` contains the OWL 2 Functional-Syntax construct `keyword(...)`
/// under any legal tokenisation (whitespace, line breaks, or comments before `(`).
pub fn has_keyword_call(text: &str, keyword: &str) -> bool {
    has_any_keyword_call(text, &[keyword])
}

/// True iff `text` contains the exact consecutive OWL 2 Functional-Syntax token
/// sequence `seq` (ignoring whitespace, line breaks, and `#` comments).
pub fn has_token_sequence(text: &str, seq: &[&str]) -> bool {
    if seq.is_empty() {
        return true;
    }
    if !seq.iter().all(|part| text.contains(part)) {
        return false;
    }
    let mut window: Vec<&str> = Vec::with_capacity(seq.len());
    for tok in tokens(text) {
        if window.len() == seq.len() {
            window.remove(0);
        }
        window.push(tok);
        if window.len() == seq.len() && window.as_slice() == seq {
            return true;
        }
    }
    false
}

/// Port of `frontend.P` recursive-descent parser, over the lazy token stream.
pub struct Parser<'a> {
    toks: std::iter::Peekable<Tokens<'a>>,
    /// Children of the lists currently being parsed, innermost last. Each
    /// finished list moves its children out into one exactly sized vector,
    /// instead of growing a fresh vector child by child.
    scratch: Vec<Node<'a>>,
}

impl<'a> Parser<'a> {
    pub fn new(text: &'a str) -> Self {
        Parser {
            toks: tokens(text).peekable(),
            scratch: Vec::new(),
        }
    }

    pub fn peek(&mut self) -> Option<&'a str> {
        self.toks.peek().copied()
    }

    pub fn next_tok(&mut self) -> Option<&'a str> {
        self.toks.next()
    }

    /// Parse list children up to and including the closing `)`.
    fn list_args(&mut self) -> Result<Vec<Node<'a>>, String> {
        let base = self.scratch.len();
        while self.peek() != Some(")") {
            if self.peek().is_none() {
                self.scratch.truncate(base);
                return Err("unexpected end of input".to_string());
            }
            match self.parse() {
                Ok(child) => self.scratch.push(child),
                Err(error) => {
                    self.scratch.truncate(base);
                    return Err(error);
                }
            }
        }
        self.next_tok(); // consume ')'
        Ok(self.scratch.drain(base..).collect())
    }

    /// Consume one node without allocating a `Node` tree, skipping balanced
    /// `(...)` argument lists. Matches [`Self::parse`] token for token and
    /// returns `Err` on unexpected end of input.
    pub fn skip_node(&mut self) -> Result<(), String> {
        let t = self
            .next_tok()
            .ok_or_else(|| "unexpected end of input".to_string())?;
        if t == "(" {
            return self.skip_list_args();
        }
        if t.bytes().all(|b| b.is_ascii_alphabetic()) && self.peek() == Some("(") {
            self.next_tok();
            return self.skip_list_args();
        }
        Ok(())
    }

    fn skip_list_args(&mut self) -> Result<(), String> {
        let mut depth = 1usize;
        while depth > 0 {
            match self.next_tok() {
                Some("(") => depth += 1,
                Some(")") => depth -= 1,
                Some(_) => {}
                None => return Err("unexpected end of input".to_string()),
            }
        }
        Ok(())
    }

    /// Parse one node. A token followed by `(` becomes `(token, args...)`.
    /// Anonymous lists (used by HasKey) have an empty head.
    pub fn parse(&mut self) -> Result<Node<'a>, String> {
        let t = self
            .next_tok()
            .ok_or_else(|| "unexpected end of input".to_string())?;
        if t == "(" {
            let args = self.list_args()?;
            return Ok(Node::List("", args));
        }
        // An IRI before a HasKey property list is an argument, not a
        // constructor. Only bare functional-syntax keywords introduce lists.
        if t.bytes().all(|b| b.is_ascii_alphabetic()) && self.peek() == Some("(") {
            self.next_tok(); // consume '('
            let args = self.list_args()?;
            return Ok(Node::List(t, args));
        }
        Ok(Node::Atom(t))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn find_byte_matches_the_plain_scan() {
        let _test_env = crate::test_env::read();
        let text = b"ab>cdefghij>klmnopqrstuvwxyz\n0123456789>>\n";
        for needle in [b'>', b'\n', b'z', b'#'] {
            for start in 0..=text.len() {
                let plain = text[start..].iter().position(|&b| b == needle).map_or(text.len(), |p| start + p);
                assert_eq!(find_byte(text, start, needle), plain, "{needle} {start}");
            }
        }
    }

    #[test]
    fn parser_errors_and_nesting_are_unchanged() {
        let _test_env = crate::test_env::read();
        let mut p = Parser::new("A(B(c d) e(f) <g> (h i) j)");
        let node = p.parse().unwrap();
        assert_eq!(node, Node::List("A", vec![
            Node::List("B", vec![Node::Atom("c"), Node::Atom("d")]),
            Node::List("e", vec![Node::Atom("f")]),
            Node::Atom("<g>"),
            Node::List("", vec![Node::Atom("h"), Node::Atom("i")]),
            Node::Atom("j"),
        ]));
        assert!(Parser::new("A(B(c").parse().is_err());
        let mut p = Parser::new("A(B(c) ");
        assert!(p.parse().is_err());
        assert!(p.scratch.is_empty());
    }

    #[test]
    fn skip_node_matches_parse_token_for_token() {
        let _test_env = crate::test_env::read();
        let samples = [
            r#"AnnotationAssertion(Annotation(rdfs:comment "nested (parens) ) \"quoted\"") rdfs:label <http://ex/a)b> "v") SubClassOf(:A :B)"#,
            "AnnotationAssertion SubClassOf(:A :B)",
            "(a (b c) d) SubClassOf(:A :B)",
            "AnnotationAssertion( # comment ) (\n rdfs:label :A \"x\") SubClassOf(:A :B)",
        ];
        for sample in samples {
            let mut p_parse = Parser::new(sample);
            let mut p_skip = Parser::new(sample);
            p_parse.parse().unwrap();
            p_skip.skip_node().unwrap();
            assert_eq!(p_skip.parse().unwrap(), p_parse.parse().unwrap(), "{sample}");
            assert_eq!(p_skip.peek(), p_parse.peek(), "{sample}");
        }
        for truncated in ["AnnotationAssertion(rdfs:label :A", "(a (b)"] {
            assert!(Parser::new(truncated).parse().is_err());
            assert!(Parser::new(truncated).skip_node().is_err());
        }
    }

    #[test]
    fn byte_classes_are_the_functional_syntax_whitespace() {
        let _test_env = crate::test_env::read();
        for b in 0..=255u8 {
            let space = matches!(b, b' ' | b'\t' | b'\n' | b'\r');
            assert_eq!(BYTE_CLASS[b as usize] & WHITESPACE != 0, space, "{b:#x}");
            assert_eq!(
                BYTE_CLASS[b as usize] & ATOM_END != 0,
                space || matches!(b, b'(' | b')' | b'<' | b'"' | b'#' | b'=' | b'^'),
                "{b:#x}"
            );
        }
    }

    /// Probe `4-nonascii-word.ofn`: `à` is C3 A0 in UTF-8. The old byte
    /// classes took A0 as whitespace and sliced the word inside the character.
    #[test]
    fn non_ascii_bare_word_is_one_token() {
        let _test_env = crate::test_env::read();
        let text = "Prefix(ex:=<http://e.org/#>)\nOntology(SubClassOf(ex:\u{e0} ex:B))\n";
        let toks = tokenize(text);
        assert!(toks.contains(&"ex:\u{e0}"), "{toks:?}");
        assert!(toks.contains(&"ex:B"), "{toks:?}");
        for word in ["ex:\u{85}x", "ex:\u{a0}y", "ex:\u{2028}z", "\u{e0}\u{e0}"] {
            assert_eq!(tokenize(word), vec![word], "{word:?}");
        }
    }

    /// Probe `9-cr-comment.ofn`: a comment ends at CR as well as at LF.
    #[test]
    fn comments_end_at_cr_or_lf() {
        let _test_env = crate::test_env::read();
        let text = "Ontology(# comment\rSubClassOf(<http://e#A> <http://e#B>))\n";
        assert_eq!(tokenize(text), vec!["Ontology", "(", "SubClassOf", "(",
            "<http://e#A>", "<http://e#B>", ")", ")"]);
        assert_eq!(tokenize("a # c\nb # d\r\nc #e"), vec!["a", "b", "c"]);
    }

    /// Probe `13-vt.ofn`: VT and FF are not functional-syntax whitespace, so
    /// they no longer separate tokens.
    #[test]
    fn vertical_tab_and_form_feed_are_not_whitespace() {
        let _test_env = crate::test_env::read();
        assert_eq!(tokenize("<http://e#A>\u{b}<http://e#B>"), vec!["<http://e#A>", "\u{b}", "<http://e#B>"]);
        assert_eq!(tokenize("a\u{c}b c"), vec!["a\u{c}b", "c"]);
    }

    #[test]
    fn owl2_fss_whitespace_comments_and_adjacent_delimiters() {
        let _test_env = crate::test_env::read();
        let expected_lit = vec!["\"5\"", "^^", "xsd:integer"];
        for variant in [
            "\"5\"^^xsd:integer",
            "\"5\"^^ xsd:integer",
            "\"5\" ^^xsd:integer",
            "\"5\" ^^ xsd:integer",
            "\"5\" # c1\n ^^ # c2\n xsd:integer",
            "\"5\"^^# c\nxsd:integer",
        ] {
            assert_eq!(tokenize(variant), expected_lit, "{variant}");
        }
        assert_eq!(
            tokenize("\"5\"^^<http://ex.org/a(b)>"),
            vec!["\"5\"", "^^", "<http://ex.org/a(b)>"]
        );
        assert_eq!(
            tokenize("\"5\" ^ ^ xsd:integer"),
            vec!["\"5\"", "^", "^", "xsd:integer"]
        );
        let expected_prefix = vec!["Prefix", "(", "p:", "=", "<http://ex.org/a(b)#>", ")"];
        for variant in [
            "Prefix(p:=<http://ex.org/a(b)#>)",
            "Prefix(p: =<http://ex.org/a(b)#>)",
            "Prefix(p:= <http://ex.org/a(b)#>)",
            "Prefix(p: = <http://ex.org/a(b)#>)",
            "Prefix # c\n ( # c\n p: # c\n = # c\n <http://ex.org/a(b)#> # c\n )",
        ] {
            assert_eq!(tokenize(variant), expected_prefix, "{variant}");
        }
        assert_eq!(
            tokenize("SubClassOf(:A<http://ex.org/B>)"),
            vec!["SubClassOf", "(", ":A", "<http://ex.org/B>", ")"]
        );
        assert_eq!(
            tokenize("AnnotationAssertion(rdfs:comment _:http://ex.org/o#genid1 \"note\")"),
            vec![
                "AnnotationAssertion",
                "(",
                "rdfs:comment",
                "_:http://ex.org/o#genid1",
                "\"note\"",
                ")"
            ]
        );
        assert_eq!(
            tokenize("SubClassOf(:A#comment\n:B)"),
            vec!["SubClassOf", "(", ":A", ":B", ")"]
        );
        assert_eq!(
            tokenize("ClassAssertion(owl:Nothing _:b1#c\n)"),
            vec!["ClassAssertion", "(", "owl:Nothing", "_:b1", ")"]
        );
        assert_eq!(
            tokenize("SubClassOf(:A #comment\n:B)"),
            vec!["SubClassOf", "(", ":A", ":B", ")"]
        );
        assert_eq!(
            tokenize("DataPropertyAssertion(:dp :a\"5\"^^xsd:integer)"),
            vec!["DataPropertyAssertion", "(", ":dp", ":a", "\"5\"", "^^", "xsd:integer", ")"]
        );
    }

    #[test]
    fn keyword_call_helpers_handle_whitespace_comments_and_ignore_literals_and_iris() {
        let _test_env = crate::test_env::read();
        assert!(has_keyword_call("Ontology(DLSafeRule ( Body() Head() ))", "DLSafeRule"));
        assert!(has_keyword_call("Ontology(SameIndividual\n# comment\n( :a :b ))", "SameIndividual"));
        assert!(has_keyword_call("Ontology(SameIndividual\r\n(\t:a :b ))", "SameIndividual"));
        assert!(!has_keyword_call("Ontology(AnnotationAssertion(rdfs:comment :A \"DLSafeRule(\"))", "DLSafeRule"));
        assert!(!has_keyword_call("Ontology(# DLSafeRule(\nDeclaration(Class(<http://ex/DLSafeRule(>)))", "DLSafeRule"));
        assert!(has_any_keyword_call("Ontology(HasKey # c\n ( :A () (:p) ))", &["DLSafeRule", "HasKey"]));
        assert!(!has_any_keyword_call("Ontology(SubClassOf(:A :B))", &["DLSafeRule", "HasKey"]));
        assert!(starts_with_keyword_call("# banner\n  Prefix ( :=<http://ex/> )", "Prefix"));
        assert!(!starts_with_keyword_call("# banner\nOntology ( )", "Prefix"));
        assert!(starts_with_keyword_call("# banner\nOntology\n( )", "Ontology"));
        assert!(has_token_sequence(
            "Ontology(Declaration ( Annotation ( rdfs:label \"x\" ) Class ( :A ) ))",
            &["Declaration", "(", "Annotation", "("]
        ));
        assert!(!has_token_sequence(
            "Ontology(Declaration(Class(:A)))",
            &["Declaration", "(", "Annotation", "("]
        ));
    }
}
