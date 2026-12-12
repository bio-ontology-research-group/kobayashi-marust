# Round 5 Adversarial Review Witnesses (agent a21)

Minimal self-contained witnesses discovered during the fifth-round frontend/rules adversarial review of `41fd93404` (`2ecb0e159..3cd14a071`, `59d7c0c73`, `5865d1045`, `be60eb23f`, `812dd5c63`, `dd5a2bac9`).

## Defect Index

1. **A21-1 (New soundness regression in `5865d1045`, also chained with `59d7c0c73`)** -- `closed_enumerations_exact_in_strong` (`engine/src/orchestrate/mod.rs:2721-2824`) mis-expands unbracketed full IRIs via `expand(prefixes, name)`:
   - `a21_d1a_closed_enum_owl_thing.ofn`: zero custom prefixes (`<owl:Thing>`); `km classify --lenient` publishes unsound `:X <= <owl:Thing>` (and under `--iris full`, `http://ex.org/w1#X <= owl:Thing`).
   - `a21_d1b_closed_enum_prefix_trans.ofn`: `<tag:P>` collision publishes unsound `:X <= :Other` between two ordinary `http://` classes under both `--lenient --iris source` and `--lenient --iris full`.
   - `a21_d1c_closed_enum_self_edge.ofn`: `<tag:X>` self-edge bypass publishes unsound `:X <= <tag:X>` (and reflexive `:X <= :X` under `--iris full`).
   - `a21_d1d_closed_enum_told_super.ofn`: `<tag:P>` told-super bypass publishes unsound `:X <= <tag:P>`.
   - `a21_d1e_closed_enum_iop_chain.ofn`: `59d7c0c73` (`idle_object_properties`) strips `ObjectHasValue(:h :b)` before `idle_rules`, exposing the ontology to `5865d1045` and publishing unsound `:X <= :Other`.

2. **A21-2 (Soundness & completeness defect in `incr_session.rs`, with new unsound `consistent: false` regressions exposed by `be60eb23f`)** -- `km incremental-source` ignores `synthetic::current().skolem_individuals` across `exact_reuse`, `common_module_reuse`, and `inconsistency_witness_reuse`:
   - `a21_d2_cyclic_bnode.ofn` (CONSISTENT under `--lenient`), `a21_d2_user_skolem_exact.ofn` (INCONSISTENT), `a21_d2_user_skolem_nodecl.ofn` (INCONSISTENT).
   - `a21_d2a_exact_fwd.jsonl`: `km incremental-source < a21_d2a_exact_fwd.jsonl` -> rev 2 wrongly returns `consistent: true` via `exact_reuse`.
   - `a21_d2b_exact_rev.jsonl`: rev 2 wrongly returns `consistent: false` via `exact_reuse` (new regression on HEAD).
   - `a21_d2c_commonmod.jsonl`: rev 2 wrongly returns `consistent: true` via `common_module_reuse` (no matching declarations; both `lenient: true`).
   - `a21_d2d_incons_witness.jsonl`: rev 2 wrongly returns `consistent: false` via `inconsistency_witness_reuse` (new regression on HEAD).

3. **A21-3 (Strict-mode contract violation in `incr_session.rs`)** -- `self.memo` (`exact_reuse`) ignores `unknown_datatypes` and `lenient` flags:
   - `a21_d3a_unk_dt_subsumption.ofn` + `a21_d3a_nolen_free_then_strict.jsonl`: rev 2 (`lenient: false, unknown_datatypes: "strict"`) returns `status: "ok"` instead of rejecting unknown datatype `:mytype`.
   - `a21_d3b_rdfs_literal_strict.ofn` + `a21_d3b_len_then_strict_rdfslit.jsonl`: rev 2 (`lenient: false`) returns `status: "ok"` instead of rejecting `"hello"^^rdfs:Literal`.

4. **A21-4 (Whitespace-sensitive `Keyword(` substring checks in `realize.rs` and `abox_rows.rs`)**:
   - `a21_d4a_dlsafe_space_dp_incons.ofn`: `realize.rs:1632` (`text.contains("DLSafeRule(")` added in `be60eb23f`) misses `DLSafeRule (`, so `km classify --data-properties` refuses (`rc=3`) instead of returning `consistent: false`.
   - `a21_d4b_sameind_space_el_values.ofn`: `abox_rows.rs:385` (`text.contains("SameIndividual(")`) misses `SameIndividual ( :a :c )`, so `km classify --values`, `--different`, and `--values --different` return incomplete answers dropping `[":r", ":c", ":b"]` and `[":c", ":d"]`.

5. **A21-5 (Pre-existing soundness & completeness defect in `output_names.rs:80-98`, same root cause as A21-1)**:
   - `a21_d5a_full_iris_unsat_collision.ofn`: rule-free strict ontology; `km classify --iris full` reports `unsatisfiable: ["http://ex.org/w5#P"]` (false) instead of `["tag:P"]`.
   - `a21_d5b_full_iris_sub_collision.ofn`: rule-free strict ontology; `km classify --iris full` reports false `http://ex.org/w5#P <= http://ex.org/w5#Other` instead of `tag:P <= http://ex.org/w5#Other`.
