# Review a31 Minimal Witnesses (HEAD `6dd40a3af`, Binary `km-dev-a22-m11`)

Minimal, self-contained witness inputs confirming every finding in the ninth frontend review round and whole-branch pre-merge check (`41fd93404..6dd40a3af`). Full oracle tables, code citations, and corpus differential analysis are in `/mnt/data2/leechuck/tmp/km-v210/agents/a31/REPORT.md`.

## Regressions Against Pre-Branch Baseline `km-dev-a19-m6` (`41fd93404`)

| File | Mode | Expected (HermiT / JFact / Konclude) | `a19-m6` | HEAD `m11` | Root cause |
|---|---|---|---|---|---|
| `R1a_glued_hash_bnode_incons.ofn` | strict / lenient | `INCONS` / `INCONS` / `INCONS` | `INCONS` / `INCONS` | **`RC2` / FALSE `CONS`** | `c946c94d9`: `check_no_hash_in_atoms` rejects `#` after `_:b1` |
| `R1b_glued_hash_bnode_cons.ofn` | strict | `CONS` / `CONS` / `CONS` | `CONS` | **`RC2`** | Same (`c946c94d9`, `conformance.rs:100-112`) |
| `R1c_glued_hash_class_incons.ofn` | strict / lenient | Konclude `INCONS` (`m9` `INCONS`) | `RC2` / `CONS` | **`RC2` / FALSE `CONS`** | `c946c94d9` reverted `b'#'` from `ATOM_END` in `sexpr.rs` |
| `R2_lenient_undeclared_lt_iri.ofn` | lenient | `CONS` / `CONS` / `CONS` | `CONS` | **`RC2`** | `c946c94d9`: `lenient.rs:643` & `tolerate.rs:159` block `<` in synthesized declarations |
| `R3a_owx_lenient_annot_space_iri.owx` | lenient | `CONS` / `CONS` / `CONS` | `CONS` | **`RC2`** | `input.rs:232-240,407-411` rejects space in `AnnotationAssertion` IRI (real BioPortal `raw/bioportal/UCVA.owl`) |
| `R3b_owx_lenient_logical_space_iri.owx` | lenient | Konclude `CONS` (`.ofn` lenient `CONS`) | `CONS` | **`RC2`** | `input.rs:232-240` breaks `.owx`/`.ofn` lenient parity on space/`{}`/`|`/`^`/`\` |
| `R4_owx_empty_xml_lang.owx` | strict / lenient | `CONS` / `CONS` / `CONS` | `RC2` / `CONS` | **`RC2` / `RC2`** | `owx/reader.rs:568,597` keeps `Some("")`; `input.rs:262` rejects empty `@` |
| `R5_owx_bare_anon_nodeid.owx` | strict / lenient | `CONS` / `CONS` / `CONS` | `RC2` / `CONS` | **`RC2` / `RC2`** | `owx/reader.rs:1130` lacks `_:` prefix; `input.rs:268` rejects `a1` |
| CLI: `km incremental-source --iris=--iris=full` | CLI | `rc=2` | `rc=2` | **`rc=0`** | `cli.rs:675` uses `trim_start_matches("--iris=")` instead of `strip_prefix` |
| `R7_owx_xml_base_owlapi_compat.owx` | strict / lenient | `CONS` / `CONS` / `CONS` | `CONS` | **`RC2` / spurious `Thing`** | RFC 3986 §5.2 vs OWLAPI concatenation (14 real raw OBO/BioPortal files incl. `obo_raw/mamo`, `PATMHC`) |
| `R8_owx_dtd_entity_protege.owx` | lenient | `CONS` / `CONS` / `CONS` | `CONS` (corrupted `&xsd;`) | **`RC3`** | Deleted custom DTD entity expansion in `owx/reader.rs` (16 real raw BioPortal files incl. `PCALION`, `MERA`, `MCCL`) |

## Critical Soundness / Completeness / Explain / Valid-Input Defects on HEAD `6dd40a3af`

| File | Mode / Command | Expected (HermiT / JFact / Konclude) | HEAD `m11` | Root cause |
|---|---|---|---|---|
| `S1a_data_abox_bottom_direct_univ.ofn` | `classify` (strict & lenient) | `INCONS` / `INCONS` / `INCONS` | **UNSOUND `CONS`** | `data_abox.rs:1067-1108` `positive_assertions_redundant()` never checks `owl:bottomDataProperty` |
| `S1b_data_abox_bottom_sub_univ.ofn` | `classify` (strict & lenient) | `INCONS` / `INCONS` / `INCONS` | **UNSOUND `CONS`** | Same (`SubDataPropertyOf(:dp owl:bottomDataProperty)`) |
| `S2_explain_owx_empty_justification.owx` | `km explain <f> subclass http://ex.org/s2#A http://ex.org/s2#B` (strict!) | Non-empty justification `[SubClassOf(A B)]` | **UNSOUND `axiomCount: 0, axioms: []`** | `explain.rs:820` reads raw `.owx` XML instead of `input::prepare`, parsing `"Ontology (HPO)"` in `<Literal>` as an empty OFN ontology |
| `S3a_owx_crlf_unsound_incons.owx` | `classify` (strict & lenient) | `CONS` / `CONS` / `CONS` | **UNSOUND `INCONS`** | `owx/reader.rs` lacks XML 1.0 §2.11 CRLF (`\r\n` -> `\n`) normalization |
| `S3b_owx_cr_unsound_incons.owx` | `classify` (strict & lenient) | `CONS` / `CONS` / `CONS` | **UNSOUND `INCONS`** | `owx/reader.rs` lacks XML 1.0 §2.11 CR (`\r` -> `\n`) normalization |
| `S3c_owx_crlf_incomplete_sub.owx` | `classify` (strict & lenient) | `CONS (A <= B)` | **INCOMPLETE `CONS (0 subs)`** | Same XML 1.0 §2.11 CRLF bug in `DataHasValue` |
| `S4a_bcp47_zh_Hans_CN_incons.ofn` | strict / lenient | `INCONS` / `INCONS` / `INCONS` | **`RC2` / FALSE `CONS`** | `bcp47.pest:10,15` greedy `BCP47_ExtLang` consumes `Han` of 4-letter script `Hans` |
| `S4b_bcp47_zh_Hans_CN_incons.owx` | strict / lenient | `INCONS` / `INCONS` / `INCONS` | **`RC2` / FALSE `CONS`** | Same via OWX -> OFN |
| `S4c_bcp47_de_1901_incons.ofn` | strict / lenient | `INCONS` / `INCONS` / `INCONS` | **`RC2` / FALSE `CONS`** | `bcp47.pest:17` greedy `BCP47_Region` consumes `190` of 4-char variant `1901` |
| `S4d_bcp47_art_lojban_incons.ofn` | strict / lenient | `INCONS` / `INCONS` / `INCONS` | **`RC2` / FALSE `CONS`** | `bcp47.pest:4` PEG `BCP47_LangTag` shadows `BCP47_GrandFathered` |
| `S5_owx_self_closing_empty_ontology.owx` | strict / lenient | `CONS` / `CONS` / `CONS` | **`RC3`** | `owx/reader.rs:252` fails to exit loop on `Event::Empty(b"Ontology")` |
| `S6a_ttl_starts_with_iri.ttl` | strict / lenient | `CONS` / `CONS` / `CONS` | **`RC3`** | `input.rs:98` matches `starts_with('<')` before `.ttl` extension |
| `S6b_ttl_hash_comment_dot_owl.owl` | strict / lenient | `CONS` / `CONS` / `CONS` | **`RC3`** | `input.rs` misdetects `.owl` Turtle starting with `#` as RDF/XML (real BioPortal `QUDT2.owl`, `LAND-SURFACE.owl`, etc.) |
| `S7_rdf_bnode_annotation_strict.rdf` | strict | `CONS` / `CONS` / `CONS` | **`RC2`** | `rdf/reader.rs:928,2581` emits `"anon000001"` without `_:` prefix (real BioPortal `TCDO.owl`, `OLAM.owl`, `SNPO.owl`, `STATO.owl`) |
| `S8a_rfc3987_ipv6_valid_refused.ofn` | strict | `CONS` / `CONS` / `CONS` | **`RC2`** | `rfc3987.pest:75` uses `~` + `*` instead of `|` for IPv6/IPvFuture |
| `S8b_rfc3987_empty_brackets_accepted.ofn` | strict | Illegal IRI | **`CONS`** | Same (`*` matches 0 occurrences inside `[...]`) |
| `S9_bnode_double_dot_valid.ofn` | strict | `CONS` / `CONS` / `CONS` | **`RC2`** | `sparql.pest:8`, `fast.rs:193`, `input.rs:212` disallow consecutive dots `..` in `PN_LOCAL` |
