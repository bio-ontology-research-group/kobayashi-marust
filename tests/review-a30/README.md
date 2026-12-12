# Review a30 (Round 8 Narrow Frontend Adversarial Review) Witnesses

Scope reviewed: `git diff e103c6d1b..fbf72a5b8` (14 commits, 58 files).
HEAD binary verified byte-identical to `fbf72a5b8`: `km-dev-a22-m9`.
Baselines compared: `km-dev-a22-m5` (`e103c6d1b`), `km-dev-a19-m6`, `km-dev-merge2`.
External oracles: HermiT, JFact, Konclude.

## Witness Catalog

- **D1 (`11615abd1`, Area c — CRITICAL UNSOUNDNESS + Real BioPortal Regression)**:
  OWL/XML attribute unescaping (`vendor/horned-owl-1.4.0/src/io/owx/reader.rs:58-81,740`) feeds directly into the unescaped OFN serializer (`vendor/horned-owl-1.4.0/src/io/ofn/writer/as_functional.rs:873,877,923`):
  - `d01a_owx_attr_iri_ofn_injection_subsumption.owx`: `AnnotationProperty/@IRI` injects `SubClassOf(A B)` -> KM `m9` STRICT & LENIENT return unsound `A <= B` (`m5`/`a19`/`merge2`: `RC2` strict, `CONS(0)` lenient; Konclude: `CONS(0)`; HermiT/JFact: `ERR`).
  - `d01b_owx_attr_iri_ofn_injection_incons.owx`: `AnnotationProperty/@IRI` injects `SubClassOf(owl:Thing owl:Nothing)` -> KM `m9` STRICT & LENIENT return unsound `INCONS`.
  - `d01c_owx_xml_lang_ofn_injection_subsumption.owx`: `Literal/@xml:lang` injects `SubClassOf(A B)` -> KM `m9` STRICT & LENIENT return unsound `A <= B`, while **HermiT, JFact, and Konclude ALL return `CONS(0)`** (`m5`/`a19`/`merge2`: `RC2` strict, `CONS(0)` lenient).
  - `d01d_owx_xml_lang_ofn_injection_incons.owx`: `Literal/@xml:lang` injects `SubClassOf(owl:Thing owl:Nothing)` -> KM `m9` STRICT & LENIENT return unsound `INCONS`, while **HermiT, JFact, and Konclude ALL return `CONS(0)`**.
  - `d01e_owx_lt_in_iri_opd_nambobi.owx`: Minimal reproducer of BioPortal `OPD-NAMBOBI/input.owx` (`&lt;` in IRI attribute) -> KM `m9` regresses `km features` `ok -> ofn_unsupported` and strict `km classify` `CONS -> RC2` (`m5`/`a19`/`merge2`: `ok` / `CONS`).

- **D2 (`11615abd1`, Area c — CRITICAL UNSOUND `INCONS` + WRONG CLASS IRI)**:
  Missing XML 1.0 §4.5 declaration-time character-reference expansion inside `<!ENTITY>` values (`reader.rs:271-275,317-392`):
  - `d02a_owx_entity_charref_unsound_incons.owx`: `<!ENTITY e1 "&#38;amp;">` -> HermiT, JFact, Konclude return `CONS`; KM `m9` returns unsound `INCONS` (`m5`/`a19`/`merge2`: `RC3`).
  - `d02b_owx_entity_charref_wrong_iri.owx`: `<!ENTITY ref "&#38;ns;">` -> HermiT, JFact return `http://ex.org/d02b#A <= B`; KM `m9` returns wrong IRI `http://ex.org/&ns;A <= B`.

- **D3 (`11615abd1`, Area c — HIGH CPU HANG / DoS)**:
  - `d03_owx_empty_entity_bomb_hang.owx`: Empty-string entity expansion bomb (`depth=7 < 8`, `0` output bytes, `30^7` calls) hangs KM `m9` (`TIMEOUT`) in strict & lenient; HermiT & JFact reject immediately; `m5`/`a19`/`merge2` finish in `0.004s`.

- **D4 (`d042a255d`, Area b/a — HIGH Real-World BioPortal Regression, 3/1,241 files)**:
  `sexpr.rs:64` adds `b'#'` to `ATOM_END`, truncating OWLAPI blank nodes `_:http://...#genidN` at `#` and swallowing the closing `)` as a line comment, regressing BioPortal `DOCCC`, `NEOMARK4`, and `MSO` from `CONS` to `RC2` under `--lenient`:
  - `d04a_lenient_annotation_bnode_hash.ofn`: Minimal reproducer for `NEOMARK4`/`MSO` (`AnnotationAssertion` only) -> HermiT/JFact/Konclude/`m5`/`a19`/`merge2` `--lenient` return `CONS (A <= B)`; KM `m9` `--lenient` returns `RC2`.
  - `d04b_lenient_axiom_bnode_hash.ofn`: Minimal reproducer for `DOCCC` (`DataPropertyAssertion`) -> HermiT/JFact/Konclude/`m5`/`a19`/`merge2` `--lenient` return `CONS (A <= B)`; KM `m9` `--lenient` returns `RC2`.

- **D5 (`48a37fe02`, Area b — MEDIUM-HIGH `DataAbox::is_inconsistent` Regression)**:
  - `d05_data_abox_litsuf_missing_at.ofn`: `LitSuffix::format_value` (`data_abox.rs:137`) omits `@` on `LitSuffix::Lang` (already stripped at `data_abox.rs:647`), breaking `bridge_exact_value_equal` for language-tagged literals against `DataOneOf` finite ranges. `km ofn --meta` regresses `abox_inconsistent: true` (`m5`, `a19`) -> `false` (`m9`); HermiT & JFact confirm `INCONS`.

- **D6 (`d042a255d`, Area b — MEDIUM Strict-Mode Invalid-Syntax Acceptance)**:
  - `d06_strict_spaced_comment_double_caret.ofn`: `"5" ^ # comment\n ^ xsd:integer` violates W3C OWL 2 FSS §5.7/§13 (`'^^'` is a single terminal). HermiT, JFact, `m5`/`a19`/`merge2` strict reject (`ERR`/`RC2`); KM `m9` strict silently accepts (`INCONS`).

- **D7 (`11615abd1`, Area c — MEDIUM Strict-Mode Malformed XML Acceptance + Illegal Control Chars)**:
  - `d07a_owx_strict_malformed_charref.owx`: `&#X41;&#+66;&#x+43;` violates XML 1.0 §4.1 `[66]`. HermiT, JFact, `m5`/`a19`/`merge2` strict reject (`ERR`/`RC2`); KM `m9` strict silently accepts (`CONS`, `ABC <= D`).
  - `d07b_owx_illegal_xml_ctrl_charref.owx`: `&#1;` and `&#xFFFE;` violate XML 1.0 §2.2 `[2]`. HermiT & JFact reject (`ERR`); KM `m9` lenient accepts (`CONS`).

- **D8 (`11615abd1`, Area c — MEDIUM Valid XML Refused / Entity Precedence Regression)**:
  - `d08_owx_first_internal_then_external_entity.owx`: Internal `<!ENTITY foo ...>` followed by external `<!ENTITY foo SYSTEM ...>` is valid XML 1.0 §4.2 (first declaration wins). HermiT, JFact, Konclude, `m5`/`a19`/`merge2` return `CONS (A <= B)`; KM `m9` regresses to `RC3`.

- **D9 (`11615abd1`, Area c — MEDIUM Valid OWL/XML `<IRI/>` and `<IRI></IRI>` Refused)**:
  - `d09a_owx_self_closing_iri_element.owx` & `d09b_owx_empty_iri_element.owx`: Self-closing `<IRI xml:base="..."/>` and empty `<IRI xml:base="..."></IRI>` fail with `RC3` because `IRI::from_xml` (`reader.rs:1701-1742`) omits `r.last_was_empty` and empty-text relative-URI resolution (HermiT, JFact, Konclude return `CONS (A <= B)`; pre-existing in baselines).

- **D10 (`63344f60d`, Area a — MEDIUM Lenient Diagnostic Regression)**:
  - `d10_lenient_iri_plus_dgrule_bogus_warning.ofn`: Non-RFC3987 `<http://ex.org/d10#C[1]>` + `DescriptionGraphRule` causes `validate_lenient_iris` to fall back to strict `validate_original`, regressing the lenient warning from `description-graph extensions are outside OWL 2 DL` (`m5`/`a19`/`merge2`) to a bogus `expected SPARQL_PnameLn or FullIRI` pointing at the valid-in-lenient `Declaration(Class(<...>))`.

- **D11 (Area e / 155-hit Audit Table Break in `input.rs:88` — HIGH Uncaught Panic + Mis-Sniffing)**:
  - `d11a_audit155_owx_rdf_comment_panic.owx`: Valid OWL/XML with `<!-- ... rdf:RDF ... -->` triggers an uncaught Rust `panic!` (`SIGABRT` / `RC-6`) at `vendor/horned-owl-1.4.0/src/io/rdf/reader.rs:609:37` (HermiT, JFact, Konclude: `CONS (A <= B)`; pre-existing in baselines).
  - `d11b_audit155_rdfxml_custom_prefix_rc3.rdf`: Valid RDF/XML with `<r:RDF xmlns:r="...">` is mis-sniffed as OWL/XML and fails with `RC3` (HermiT, JFact: `CONS (A <= B)`; pre-existing in baselines).

- **D12 (`fbf72a5b8`, `2521286ee`, Area d — LOW-MEDIUM Incremental Session Reuse Loss)**:
  - `d12a_session_utf8_prefix_rev1.ofn` & `d12a_session_utf8_prefix_rev2.ofn`: `fbf72a5b8` reverted `source_locality.rs:122` to `0x85 | 0xA0` byte-class whitespace, causing `source_locality::scan` to fail with `token crosses a UTF-8 boundary` on `Prefix(à:=<...>)` and lose all incremental module reuse (`full_classify`).
  - `d12b_session_cr_comment_rev1.ofn` & `d12b_session_cr_comment_rev2.ofn`: `fbf72a5b8` reverted `source_locality.rs:156` to `\n`-only `#` comments, causing CR-only `# comment\r` ontologies to lose incremental reuse (`full_classify`).
