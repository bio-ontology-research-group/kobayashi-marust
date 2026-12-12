# Round 6 Adversarial Review Witnesses (agent a24)

Minimal self-contained witnesses discovered during the sixth-round frontend adversarial review of `41fd93404..79b9d5972` (commits `281fa0593`, `b1778469b`, `e050e65d3`, `f29116cbc`, `087f4e85e`, `05642c257`, `79b9d5972`).

## Defect Index

1. **A24-1 (CRITICAL - brand-new regression in `281fa0593` on `d1a`-`d1e`, plus pre-existing inverse on `d1f`-`d1g`)** - `output_names::FullIris::for_input` (`engine/src/bin/km.rs:1050`, `engine/src/orchestrate/output_names.rs:112`) computes `verbatim_source_names` on the raw input file before `lenient::rewrite_source` transforms the document:
   - `a24_d1a_lenient_strip_ap_tag_unsat.ofn` (100% valid OWL 2 DL; **new regression vs baseline**): `Declaration(AnnotationProperty(<tag:P>))` causes raw `FullIris` to freeze `"tag:P"` in `verbatim`, while `--lenient` strips the annotation-property declaration before `canonicalize`. `km classify --lenient --iris full` reports `unsatisfiable: ["tag:P"]` instead of `["http://ex.org/w01#P"]`.
   - `a24_d1b_lenient_strip_ap_tag_sub.ofn` (100% valid OWL 2 DL; **new regression vs baseline**): `km classify --lenient --iris full` reports `[["http://ex.org/w02#X", "tag:P"]]` instead of `[["http://ex.org/w02#X", "http://ex.org/w02#P"]]`.
   - `a24_d1c_lenient_strip_ap_closed_enum_sr.ofn` (100% valid OWL 2 DL firing `closed_enumerations_exact_in_strong`; **new regression vs baseline**): `km classify --lenient --iris full` hits `single-run exact taxonomy verified` and reports `[["http://ex.org/w03#X", "tag:P"]]` instead of `[["http://ex.org/w03#X", "http://ex.org/w03#P"]]`.
   - `a24_d1d_lenient_dropped_invalid_tag.ofn` (**new regression vs baseline**): lenient step 6 drops the invalid cardinality axiom mentioning `<tag:P>`, yet raw `FullIris` freezes `"tag:P"`; `km classify --lenient --iris full` reports `unsatisfiable: ["tag:P"]` instead of `["http://ex.org/w04b#P"]`.
   - `a24_d1e_lenient_free_dt_tag_unsat.ofn` (zero annotations; **new regression vs baseline**): `free_datatypes::encode` rewrites `DataPropertyRange(:dp <tag:D>)` to `rdfs:Literal`, removing `<tag:D>`, while raw `FullIris` freezes `"tag:D"`; `km classify --lenient --iris full` reports `unsatisfiable: ["tag:D"]` instead of `["http://ex.org/w05#D"]`.
   - `a24_d1f_lenient_missing_decl_urn_unsat.ofn` (pre-existing on baseline): inverse mismatch - lenient step 4 injects `Declaration(Class(<urn:x_B>))` not present in raw input, so `FullIris::name("urn:x_B")` double-expands it; `km classify --lenient --iris full` reports satisfiable `"http://evil.org/x_B"` as unsatisfiable instead of `"urn:x_B"`.
   - `a24_d1g_lenient_missing_decl_urn_sub.ofn` (pre-existing on baseline): subsumption variant reporting `[["http://evil.org/x_B", "http://ex.org/w07#Super"]]` instead of `[["urn:x_B", "http://ex.org/w07#Super"]]`.

2. **A24-2 (CRITICAL unsound & incomplete - `orchestrate/abox_rows.rs`, touched in `281fa0593` and `e050e65d3`; pre-existing on baseline)**:
   - `a24_d2a_abox_rows_ind_lookup_collision.ofn`: `ind_lookup` merges abbreviated and expanded keys; `km classify --values --different --iris full` transfers `urn:x_b`'s facts and inequalities onto `http://evil.org/x_b` (contradicting HermiT, JFact, and KM's own `--all_ext`).
   - `a24_d2b_abox_rows_role_lookup_collision.ofn`: `role_lookup` rewrites `urn:x_r` to `http://evil.org/x_r` in `km classify --values --different --iris full`.
   - `a24_d2c_abox_rows_user_owl_thing_different.ofn`: `canon_concept` collides user `<owl:Thing>` with builtin `owl:Thing` (`abox_rows.rs:1444-1449`, `1563`); on a 4-axiom ontology with zero `DifferentIndividuals` axioms, `km classify --values --different --iris full` (and `--all_ext`) unsoundly emits `different: [["http://ex.org/w10#a", "http://ex.org/w10#b"]]`.

3. **A24-3 (CRITICAL unsound & incomplete - `builtin_aliases.rs:183-194` edited in `281fa0593` + `parse.rs:1320-1336`; pre-existing on baseline)**:
   - `a24_d3a_bottom_obj_prop_dual_spelling.ofn`: `owl:bottomObjectProperty` plus `<http://www.w3.org/2002/07/owl#bottomObjectProperty>` are not unified by `builtin_aliases::canonicalize`; KM returns incomplete `unsatisfiable: []` instead of `["http://ex.org/w11#A"]` across all modes.
   - `a24_d3b_bottom_data_prop_dual_spelling.ofn`: same for `owl:bottomDataProperty` plus full IRI; KM returns incomplete `unsatisfiable: []` in strict and all extended modes (contradicting `--lenient`).
   - `a24_d3c_xsd_date_dual_spelling_free.ofn` (with single-spelling control `a24_d3c_xsd_date_control.ofn`): `xsd:date` plus `<http://www.w3.org/2001/XMLSchema#date>` under `--unknown-datatypes=free` returns incomplete `subsumptions: []` instead of `[["http://ex.org/w13#A", "http://ex.org/w13#B"]]`.
   - `a24_d3d_user_owl_bottom_obj_prop_class.ofn` (zero custom prefixes): `IriRegistry` + `parse.rs:1320-1336` treat user `<owl:bottomObjectProperty>` as builtin bottom property; KM unsoundly reports satisfiable `:A` unsatisfiable and `bottomproperties: ["owl:bottomObjectProperty"]`.
   - `a24_d3e_user_owl_bottom_obj_prop_abox.ofn` (zero custom prefixes): consistent ontology; KM plain `classify` says `consistent: true`, `--values --different` emits unsound `different: [[:a, :b]]`, and `--top --realize --properties --data-properties --values --different` says unsound `consistent: false`.
   - `a24_d3f_user_owl_bottom_data_prop_abox.ofn` (zero custom prefixes): consistent ontology; KM emits unsound `consistent: false` across all modes.

4. **A24-4 (CRITICAL unsound & incomplete - `orchestrate/explain.rs:93-146`, touched in `e050e65d3`, missed in `281fa0593`; pre-existing on baseline)**:
   - `a24_d4a_explain_tag_collision.ofn`: `km explain a24_d4a_explain_tag_collision.ofn unsatisfiable http://ex.org/w19#P` unsoundly returns `status: "entailed"` for a satisfiable class.
   - `a24_d4b_explain_verbatim_owl_thing_nothing.ofn`: `km explain ... subclass http://ex.org/w20#A owl:Thing` and `subclass owl:Nothing http://ex.org/w20#A` unsoundly return `status: "entailed"` for unrelated user classes `<owl:Thing>` / `<owl:Nothing>`.
   - `a24_d4c_explain_spaced_prefix_eq.ofn`: valid OWL 2 FSS `Prefix(: = <http://ex.org/w18#>)`; `km explain ... subclass http://ex.org/w18#A http://ex.org/w18#B` returns incomplete `status: "not-entailed"` because `explain.rs:108` uses `.split_once("=<")`.

5. **A24-5 (CRITICAL unsound false consistency - `frontend/conformance/tolerate.rs:148-183`, directly edited in `79b9d5972`; pre-existing on baseline)**:
   - `a24_d5a_tolerate_dpa_comment_xsd_int.ofn`: valid `xsd:integer` `DataPropertyAssertion` with a legal `#` comment before `)` contradicts `DataPropertyRange(:dp xsd:string)`; under `--lenient`, `drop_foreign_datatype_assertions` slices `"xsd:integer # valid comment inside axiom"` and drops the assertion, returning unsound `consistent: true` (JFact and Konclude return `INCONS`).
   - `a24_d5b_tolerate_dpa_comment_full_iri.ofn`: full-IRI `<http://www.w3.org/2001/XMLSchema#integer>` variant returning unsound `consistent: true`.

6. **A24-6 (CRITICAL unsound inconsistency & entity merging - `orchestrate/input.rs:137` OWL/XML reader; pre-existing on baseline)**:
   - `a24_d6a_owx_iri_tag_collision.owx`: valid OWL/XML `<Class IRI="tag:P"/>` (full IRI, not `abbreviatedIRI`) is expanded via `<Prefix name="tag" .../>`, unsoundly reporting satisfiable `http://ex.org/w27#P` and `http://ex.org/w27#A` as unsatisfiable.
   - `a24_d6b_owx_iri_owl_thing_incons.owx`: 2-axiom valid OWL/XML `<SubClassOf><Class IRI="owl:Thing"/><Class IRI="http://www.w3.org/2002/07/owl#Nothing"/></SubClassOf>`; HermiT, JFact, and Konclude all report `CONS` with `unsatisfiable: ["owl:Thing"]`, while KM reports unsound `consistent: false`.

7. **A24-7 (CRITICAL unsound & incomplete - `engine/src/incr_session.rs`, touched in `f29116cbc`; pre-existing on baseline)**:
   - `a24_d7a_incons_module_reuse_rule_decl_del.jsonl`: rev 2 deletes `Declaration(NamedIndividual(:a))`, making the DL-safe rule ontology consistent (fresh one-shot and `KM_SOURCE_SESSION=legacy` return `consistent: true`); default `km incremental-source` hits `inconsistency_module_reuse` and returns unsound `consistent: false`.
   - `a24_d7b_incons_module_reuse_empty_rule_decl_del.jsonl`: empty-body DL-safe rule variant returning unsound `consistent: false`.
   - `a24_d7c_incons_witness_stale_unsat.jsonl`: rev 2 adds `Declaration(Class(:D))` to an inconsistent ontology; `inconsistency_witness_reuse` returns incomplete `unsatisfiable: [":A", ":B", ":C"]` missing `":D"`.

8. **A24-8 (MEDIUM - silent IRI corruption - `orchestrate/mod.rs:2491`; pre-existing on baseline)**:
   - `a24_d8_literal_km_lenient_escape_iri.ofn`: valid RFC 3987 IRI `<http://ex.org/w24#a__km_lenient_u005b__b>` is silently rewritten to `http://ex.org/w24#a[b` under `--lenient` with `lenient: null`.
