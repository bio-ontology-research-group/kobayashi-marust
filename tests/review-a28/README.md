# Round 7 Narrow Frontend Review Witnesses (`agent-a28`)

Minimal, self-contained witnesses for `git diff 79b9d5972..e103c6d1b` (9 commits, 64 files; binary `km-dev-a22-m5/km` verified byte-identical to worktree HEAD `e103c6d1b`).

## Brand-New Regressions in `79b9d5972..e103c6d1b`

- **D1 (`635253125`, Area a)**: `d01_source_abbrev_object_inverse_of.ofn`
  - Run: `km classify --properties --iris source d01_source_abbrev_object_inverse_of.ofn`
  - Defect: `SourceAbbrev::name` (`engine/src/orchestrate/output_names.rs:238-251`) matches `self.name(inner)` against `Cow::Owned`, which `abs_to_source.get(...)` never returns. Every `ObjectInverseOf(...)` row in `--properties --iris source` stays unabbreviated (`[":r", "ObjectInverseOf(http://ex.org/d01#s)"]`), whereas `m3`/`a19-m6`/`merge2` emit `[":r", "ObjectInverseOf(:s)"]`.
- **D2 (`639cd984a`, Area b)**: `d02a_explain_strict_punned_objprop_tag.ofn`, `d02b_explain_strict_swrl_var_tag.ofn`, `d02c_explain_lenient_dropped_tag.ofn`
  - Run: `km explain d02a_explain_strict_punned_objprop_tag.ofn unsatisfiable tag:P` (and `KM_LENIENT=1` for `d02c`)
  - Defect: `IriResolver::from_source` (`engine/src/orchestrate/explain.rs:902-936`) adds every `<...>` token from raw source (including `ObjectProperty(<tag:P>)`, SWRL `Variable(<tag:P>)`, and axioms later dropped by lenient mode) to `verbatim_full_iris`, so `explain` returns `not-entailed` while `classify` and all three baseline binaries (`m3`/`a19-m6`/`merge2`) return `entailed`.
- **D3 (`69ec053d5`, Area c)**: `d03a_lenient_marker_prefix_split_merge.ofn`, `d03b_lenient_marker_prefix_split_corrupt.ofn`, `d03c_lenient_marker_1_prefix_split_merge.ofn`
  - Run: `km classify --lenient --iris full <file>`
  - Defect: `choose_escape_marker` (`engine/src/frontend/lenient.rs:87-99`) checks raw `!src.contains(cand)` rather than expanded IRIs. Splitting the marker across a prefix boundary (`Prefix(p:=<http://ex.org/d03c#a__km_>)` + `p:lenient_1_u005b__b`) bypasses the collision-proof marker: `d03b` silently corrupts an untouched user class IRI (new regression vs `m3`/`a19-m6`/`merge2`), and `d03a`/`d03c` unsoundly merge two distinct classes and mark satisfiable `:Safe` unsatisfiable (`d03c` is a new regression vs `m3`/`a19-m6`/`merge2`).

## Critical Gaps in Changed / Touched Code (Also Present in Baselines)

- **D4 (`635253125` + `a45ac9f89`, Areas a+e)**: `d04_session_tag_collision_rev1.ofn`, `d04_session_tag_collision_rev2.ofn`
  - Run: `km incremental-source` with `init` rev1 -> `replace` rev2 (and rev2 -> rev1), in default `--iris source`, `KM_IRIS=full`, or `KM_SESSION_RESULT=delta`.
  - Defect: `source_locality::Builder::intern` (`engine/src/source_locality.rs:604-628`) strips `<...>` without flagging `spelling_conflict` when `<tag:P>` and `tag:P` coexist. `common_module_reuse` emits unsound `["tag:P", ":A"]` (false) and drops both `["http://ex.org/d04#P", ":A"]` and `["tag:P", ":B"]`.
- **D5 (`b18e721ad`, Area d)**: `d05a_owx_xml_amp_charref.owx`, `d05b_owx_prefix_amp.owx`, `d05c_owx_dtd_entity.owx`, `d05d_owx_child_xml_base.owx`
  - Run: `km classify --iris full <file>` (strict and `--lenient`).
  - Defect: `engine/vendor/horned-owl-1.4.0/src/io/owx/reader.rs:204` (`get_attr_value_str`) decodes attribute bytes without XML unescaping (`quick_xml::escape::unescape` is imported on line 2 but unused). Splits `&amp;` vs `&#38;` (`d05a`), corrupts `<Prefix IRI="...&amp;..."/>` silently in strict mode (`d05b`), breaks 4-syntax parity (`S08` and real-world BioPortal `DEB/input.owx`: `#Young&apos;sModulus` vs `#Young'sModulus`). DTD `<!ENTITY obo ...>` (`d05c`) silently resolves as relative IRI `http://ex.org/&obo;GO_0002`, and scoped child `xml:base` (`d05d`) is ignored.
- **D6 (`639cd984a` + `69ec053d5`, Areas b+c)**: `d06_lenient_export_model_leak.ofn`
  - Run: `km classify --lenient --iris full --export-model model.jsonl d06_lenient_export_model_leak.ofn`.
  - Defect: `model_export.rs` never unescapes lenient IRIs, causing primary `el-canonical`/`ht-bridge` export to fail `model_check` (`individual http://ex.org/d06a#a[1] has no element`) and `finite-search` to leak `__km_lenient_u005b__` markers (and individual/role escaped IRIs) into `element.classes`.
- **D7 (`lenient.rs`, Area c)**: `d07a_lenient_literal_invtop_incons_to_cons.ofn`, `d07b_lenient_literal_invtop_cons_to_incons.ofn`, `d07c_lenient_pattern_literal_incons_to_cons.ofn`, `d07d_lenient_pattern_literal_cons_to_incons.ofn`, `d07e_lenient_unspaced_prefix_invalid_iri.ofn`
  - Run: `km classify --lenient --iris full <file>` vs strict `km classify --iris full <file>`.
  - Defect: `lenient.rs:752` (`working.replace("InverseObjectProperties(owl:topObjectProperty owl:topObjectProperty)", "")`) and `lenient.rs:521` (`prev_tok.ends_with(":pattern")` rewriting `\\~` -> `~` on user data property `ex:pattern`) corrupt valid OWL 2 DL string literals, flipping `INCONS -> CONS` and `CONS -> INCONS` (`d07a`/`d07b` with zero warnings). `lenient.rs:495` fails to escape invalid IRIs inside unspaced `Prefix(p:=<...>)` (`d07e`).
- **D8 (`635253125` leftover text checks, Area a)**: `d08a_object_guard_user_builtin_prefix.ofn`, `d08b_export_model_user_owl_thing_mirror.ofn`, `d08c_export_model_user_owl_nothing_el.ofn`
  - Run: `KM_BRIDGE_OBJECT_GUARD=1 km classify --iris full d08a_...ofn`; `km classify --export-model m.jsonl d08b/c_...ofn`.
  - Defect: `frontend/object_guard.rs:90-101` filters raw `owl:`/`rdf:`/`rdfs:`/`xsd:` prefixes, dropping 4 entailed subsumptions (`<owl:Thing>`, `<rdf:C>`, `<rdfs:D>`, `<xsd:B>` subclass of `:A`) under `KM_BRIDGE_OBJECT_GUARD=1`. `model_export.rs:455-466, 1463` still treats literal `"owl:Thing"`/`"owl:Nothing"` as builtins, causing primary `ht-bridge`/`el-canonical` model export to fail `model_check`.
- **D9 (`parse.rs`, Area a)**: `d09_spaced_literal_caret_after.ofn`
  - Run: `km classify --iris full d09_spaced_literal_caret_after.ofn` (strict and `--lenient`).
  - Defect: Valid W3C OWL 2 FSS whitespace after `^^` (`"5"^^ xsd:integer`) is rejected in strict mode (`RC2`) and dropped in `--lenient`, flipping `INCONS -> CONS`.

## Pre-Existing `ht_bridge` Incompleteness (Not a `79b9d5972..e103c6d1b` Regression)

- **D10 (Pre-existing `ht_bridge`)**: `d10a_ht_bridge_incompleteness_plain.ofn`, `d10b_ht_bridge_incompleteness_extended.ofn`
  - Run: `km classify --iris full d10a_ht_bridge_incompleteness_plain.ofn` and `km classify --data-properties --iris full d10b_ht_bridge_incompleteness_extended.ofn`.
  - Defect: On strict-valid OWL 2 DL ontologies with `SubClassOf(X ObjectUnionOf(Y ObjectComplementOf(Z)))` and `Z ⊑ X`, `ht_bridge` fails to derive `Z ⊑ Y` (`d10a` misses `tag:_u1 ⊑ café` on `m5`/`m3`/`a19-m6`, while `merge2`/HermiT/JFact find it; 4-axiom `d10b` finds `<tag:A> ⊑ x:y` on plain `classify` via CB, then drops it under `--data-properties` via `ht_bridge`).
