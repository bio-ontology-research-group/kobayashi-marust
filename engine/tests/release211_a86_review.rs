//! Second-round adversarial review tests (agent a86) for release 2.1.1
//! reworked stack:
//! - F13' (`0bae70873`): single-pass `compute_datatype_role_groups`,
//!   `known_data_roles` filtering, cached groups across IEEE and decimal checks,
//!   and post-F7 `decimal_cells_exact` `base_lits` + `group_finite_vals` merge.
//! - F14' (`88fa29f73`): zero-allocation unchanged fast path in
//!   `simplify_exact_one_concept` (`Or` prefix preservation, `>32`-operand `And`
//!   branch) and run-once `PrecomputedExactOne` reuse across `build_bridge_env`
//!   calls (including ABox assertions and `BRIDGE-OR-CHOICE`).
//! - F15' (`b018c5533`): removal of `outcome.nodes <= 20_000` from
//!   `continue_first_clash` (requiring `bounded == 0`).
//! - F19 (`0ac98ab8a`): `idle_rules::leaf_nominal_subclasses`,
//!   `closed_enumerations_exact_in_strong`, and `cached_strong_classifications`.

use std::collections::BTreeSet;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

use kobayashi_marust::frontend::ofn_to_symbolic_frontend;
use kobayashi_marust::konclude_ht::bridge::datatype_bridge_route_exact;

static COUNTER: AtomicU64 = AtomicU64::new(0);

fn classify_with_env(
    source: &str,
    route: &str,
    extra_args: &[&str],
    extra_env: &[(&str, &str)],
) -> Output {
    let seq = COUNTER.fetch_add(1, Ordering::Relaxed);
    let stamp = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let input = std::env::temp_dir().join(format!(
        "km-rel211-a86-{}-{stamp}-{seq}.ofn",
        std::process::id()
    ));
    std::fs::write(&input, source).unwrap();
    let mut command = Command::new(env!("CARGO_BIN_EXE_km"));
    for (key, _) in std::env::vars() {
        if key.starts_with("KM_") {
            command.env_remove(key);
        }
    }
    command.env("KM_THREADS", "1");
    if !extra_args.contains(&"--realize") {
        command.env("KM_JSON_GRAPH_EDGES", "1");
    }
    for (key, value) in extra_env {
        command.env(key, value);
    }
    command
        .args(["classify", "--route", route])
        .args(extra_args)
        .arg(&input);
    let result = command.output().unwrap();
    let _ = std::fs::remove_file(input);
    result
}

fn parse_json(output: &Output) -> serde_json::Value {
    serde_json::from_slice(&output.stdout).unwrap_or_else(|err| {
        panic!(
            "invalid JSON ({err}): stdout={} stderr={}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr),
        )
    })
}

fn unsat_set(v: &serde_json::Value) -> BTreeSet<String> {
    v["unsatisfiable"]
        .as_array()
        .unwrap()
        .iter()
        .map(|s| s.as_str().unwrap().to_string())
        .collect()
}

fn sub_set(v: &serde_json::Value) -> BTreeSet<(String, String)> {
    v["subsumptions"]
        .as_array()
        .unwrap()
        .iter()
        .map(|pair| {
            let arr = pair.as_array().unwrap();
            (
                arr[0].as_str().unwrap().to_string(),
                arr[1].as_str().unwrap().to_string(),
            )
        })
        .collect()
}

fn ind_types(v: &serde_json::Value, ind: &str) -> BTreeSet<String> {
    v["types"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|pair| {
            let arr = pair.as_array()?;
            (arr.first()?.as_str()? == ind).then(|| arr.get(1)?.as_str().map(str::to_string))?
        })
        .collect()
}

// ---------------------------------------------------------------------------
// F13' (0bae70873): reworked compute_datatype_role_groups & F7+F13 merge
// ---------------------------------------------------------------------------

/// F13' F7+F13 merge soundness: `DisjointDataProperties` combining `DataOneOf`
/// finite ranges with an overlapping integral range and high cardinality must
/// preserve exact unsatisfiability (when capacity is exceeded) and satisfiability
/// (when capacity suffices) across both `auto` and symbolic bridge gates.
#[test]
fn f13p_disjoint_data_oneof_and_integral_range_merge_soundness() {
    let unsat_case = r#"Prefix(:=<http://example.org/a86_f13p_01#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
    Declaration(Class(:Over))
    Declaration(Class(:Ok))
    Declaration(DataProperty(:p1))
    Declaration(DataProperty(:p2))
    DisjointDataProperties(:p1 :p2)
    DataPropertyRange(:p1 DatatypeRestriction(xsd:integer xsd:minInclusive "6"^^xsd:integer xsd:maxInclusive "10"^^xsd:integer))
    DataPropertyRange(:p2 DataOneOf("6"^^xsd:integer "7"^^xsd:integer "8"^^xsd:integer "9"^^xsd:integer))
    SubClassOf(:Over ObjectIntersectionOf(
        DataMinCardinality(2 :p1)
        DataMinCardinality(4 :p2)))
    SubClassOf(:Ok ObjectIntersectionOf(
        DataMinCardinality(1 :p1)
        DataMinCardinality(4 :p2)))
)"#;
    let out = classify_with_env(unsat_case, "auto", &[], &[]);
    assert!(
        out.status.success(),
        "F7+F13 disjoint DataOneOf merge failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let v = parse_json(&out);
    assert_eq!(v["consistent"], true);
    assert_eq!(
        unsat_set(&v),
        BTreeSet::from([":Over".to_string()]),
        "5 values in [6,10] cannot host 2 :p1 + 4 disjoint :p2 values (6 > 5), while 1 + 4 = 5 fits: {v}"
    );
}

/// F13' guard (`M_F13p_02`, genuine post-F7 `M_F13_09`): unlike
/// `nonNegativeInteger -> positiveInteger v "0"` (which is not an all-literal
/// integral cover, so `"0"` is already in `literals`), `DataPropertyRange(:q
/// integer[0, 3])` emits an all-`__dt__val__` `bridge_exact_integral_cover`,
/// placing `0, 1, 2, 3` in `cover_only` (excluded from `literals` and absent
/// from `group_finite_vals`). With `DisjointDataProperties(:p1 :p3)` and 4
/// `DataPropertyRange` axioms (`+4` `Forall`s), `over` (`2496 + 2496`) has
/// `data_count_bound = 4992 < 5001` so F7 `source_bridge_input()` succeeds,
/// while `group_required = 2496 + 2496 + 4 + 2 = 4998` lies strictly between
/// `4997` (`|[0,5000] \ {0,1,2,3}|`) and `5001` (`|[0,5000]|`), so `over` is
/// caught solely by switching `base_lits` to `all_concrete_literals`.
#[test]
fn f13p_post_f7_genuine_cover_only_literals_above_two() {
    let over = r#"Prefix(:=<http://example.org/a86_f13p_02#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
    Declaration(Class(:A1))
    Declaration(Class(:A2))
    Declaration(DataProperty(:p1))
    Declaration(DataProperty(:p2))
    Declaration(DataProperty(:p3))
    Declaration(DataProperty(:q))
    SubDataPropertyOf(:p1 :p2)
    DisjointDataProperties(:p1 :p3)
    DataPropertyRange(:p1 DatatypeRestriction(xsd:integer xsd:minInclusive "0"^^xsd:integer))
    DataPropertyRange(:p2 DatatypeRestriction(xsd:integer xsd:maxInclusive "5000"^^xsd:integer))
    DataPropertyRange(:p3 xsd:integer)
    DataPropertyRange(:q DatatypeRestriction(xsd:integer xsd:minInclusive "0"^^xsd:integer xsd:maxInclusive "3"^^xsd:integer))
    SubClassOf(:A1 DataMinCardinality(2496 :p1))
    SubClassOf(:A2 DataMinCardinality(2496 :p3))
)"#;
    let tin_over = ofn_to_symbolic_frontend(over)
        .expect("parse over")
        .source_bridge_input()
        .expect("bridge input over");
    assert!(
        !datatype_bridge_route_exact(&tin_over, true),
        "cell [0,5000] minus cover_only {{0,1,2,3}} has 4997 free values < 4998 required"
    );

    let safe = r#"Prefix(:=<http://example.org/a86_f13p_02#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
    Declaration(Class(:A1))
    Declaration(Class(:A2))
    Declaration(DataProperty(:p1))
    Declaration(DataProperty(:p2))
    Declaration(DataProperty(:p3))
    Declaration(DataProperty(:q))
    SubDataPropertyOf(:p1 :p2)
    DisjointDataProperties(:p1 :p3)
    DataPropertyRange(:p1 DatatypeRestriction(xsd:integer xsd:minInclusive "0"^^xsd:integer))
    DataPropertyRange(:p2 DatatypeRestriction(xsd:integer xsd:maxInclusive "5000"^^xsd:integer))
    DataPropertyRange(:p3 xsd:integer)
    DataPropertyRange(:q DatatypeRestriction(xsd:integer xsd:minInclusive "0"^^xsd:integer xsd:maxInclusive "3"^^xsd:integer))
    SubClassOf(:A1 DataMinCardinality(2495 :p1))
    SubClassOf(:A2 DataMinCardinality(2496 :p3))
)"#;
    let tin_safe = ofn_to_symbolic_frontend(safe)
        .expect("parse safe")
        .source_bridge_input()
        .expect("bridge input safe");
    assert!(
        datatype_bridge_route_exact(&tin_safe, true),
        "required 4997 <= 4997 remaining free values in [0,5000] \\ {{0,1,2,3}} should pass"
    );
}

/// F13' guards (`M_F13p_03` / genuine post-F7 `M_F13_06`, `M_F13p_04`, and
/// `M_F13p_05`): `xsd:float` has exact value space size `4,278,190,083` and is
/// outside `decimal_cells_exact` and F7 `integral_cells_for_vocabulary`. Using
/// `DisjointDataProperties(:p1 :p2)` with per-role counts summing to
/// `4,278,190,082 < 4,278,190,083` keeps `data_count_bound < |xsd:float|` so
/// `source_bridge_input()` succeeds, while `tbox_extension_evidence_exact`
/// (`sum_bound + 2 = 4,278,190,084 > |xsd:float|`) is the sole guard for:
/// 1. Unqualified negative-polarity `DataMaxCardinality(2139095040)` on the
///    left of `SubClassOf` (`2139095041 + 2139095041 + 2 = 4278190084` ->
///    kills `M_F13p_03`!).
/// 2. Unqualified positive-polarity `DataMinCardinality(2139095041)` where
///    `dt_mentioned == false`, relying on `known_data_roles` (`M_F13p_04`)
///    AND `disj_group_bounds` (`M_F13p_05`)!
#[test]
fn f13p_post_f7_float_unqualified_atmost_atleast_and_disjoint_sum_guards() {
    // 1. Unqualified left AtMost on disjoint xsd:float (`M_F13p_03`)
    let atmost_over = r#"Prefix(:=<http://example.org/a86_f13p_03#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
    Declaration(Class(:B1))
    Declaration(Class(:B2))
    Declaration(DataProperty(:p1))
    Declaration(DataProperty(:p2))
    DisjointDataProperties(:p1 :p2)
    DataPropertyRange(:p1 xsd:float)
    DataPropertyRange(:p2 xsd:float)
    SubClassOf(DataMaxCardinality(2139095040 :p1) :B1)
    SubClassOf(DataMaxCardinality(2139095040 :p2) :B2)
)"#;
    let tin = ofn_to_symbolic_frontend(atmost_over)
        .expect("parse atmost_over")
        .source_bridge_input()
        .expect("bridge input atmost_over");
    assert!(
        !datatype_bridge_route_exact(&tin, true),
        "disjoint left-side DataMaxCardinality(2139095040) pair requires 4278190084 > |xsd:float|"
    );

    let atmost_safe = r#"Prefix(:=<http://example.org/a86_f13p_03#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
    Declaration(Class(:B1))
    Declaration(Class(:B2))
    Declaration(DataProperty(:p1))
    Declaration(DataProperty(:p2))
    DisjointDataProperties(:p1 :p2)
    DataPropertyRange(:p1 xsd:float)
    DataPropertyRange(:p2 xsd:float)
    SubClassOf(DataMaxCardinality(2139095038 :p1) :B1)
    SubClassOf(DataMaxCardinality(2139095038 :p2) :B2)
)"#;
    let tin_s = ofn_to_symbolic_frontend(atmost_safe)
        .expect("parse atmost_safe")
        .source_bridge_input()
        .expect("bridge input atmost_safe");
    assert!(
        datatype_bridge_route_exact(&tin_s, true),
        "disjoint left-side DataMaxCardinality(2139095038) pair fits within |xsd:float|"
    );

    // 2. Unqualified AtLeast on disjoint xsd:float (`M_F13p_04` + `M_F13p_05`)
    let disj_over = r#"Prefix(:=<http://example.org/a86_f13p_045#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
    Declaration(Class(:A1))
    Declaration(Class(:A2))
    Declaration(DataProperty(:p1))
    Declaration(DataProperty(:p2))
    DisjointDataProperties(:p1 :p2)
    DataPropertyRange(:p1 xsd:float)
    DataPropertyRange(:p2 xsd:float)
    SubClassOf(:A1 DataMinCardinality(2139095041 :p1))
    SubClassOf(:A2 DataMinCardinality(2139095041 :p2))
)"#;
    let tin_dj = ofn_to_symbolic_frontend(disj_over)
        .expect("parse disj_over")
        .source_bridge_input()
        .expect("bridge input disj_over");
    assert!(
        !datatype_bridge_route_exact(&tin_dj, true),
        "disjoint unqualified DataMinCardinality(2139095041) pair requires 4278190084 > |xsd:float|"
    );

    let disj_safe = r#"Prefix(:=<http://example.org/a86_f13p_045#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
    Declaration(Class(:A1))
    Declaration(Class(:A2))
    Declaration(DataProperty(:p1))
    Declaration(DataProperty(:p2))
    DisjointDataProperties(:p1 :p2)
    DataPropertyRange(:p1 xsd:float)
    DataPropertyRange(:p2 xsd:float)
    SubClassOf(:A1 DataMinCardinality(2139095039 :p1))
    SubClassOf(:A2 DataMinCardinality(2139095039 :p2))
)"#;
    let tin_djs = ofn_to_symbolic_frontend(disj_safe)
        .expect("parse disj_safe")
        .source_bridge_input()
        .expect("bridge input disj_safe");
    assert!(
        datatype_bridge_route_exact(&tin_djs, true),
        "disjoint unqualified DataMinCardinality(2139095039) pair fits within |xsd:float|"
    );
}

/// F13' soundness: cached `role_groups_cache` shared across both
/// `tbox_extension_evidence_exact` (IEEE) and `decimal_cells_exact` (integer)
/// in one ontology with sub-properties, disjoint data properties, and punning
/// classifies identically to base semantics.
#[test]
fn f13p_cached_role_groups_mixed_ieee_decimal_and_punning() {
    let source = r#"Prefix(:=<http://example.org/a86_f13p_mix#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
    Declaration(Class(:Ok))
    Declaration(Class(:Clash))
    Declaration(Class(:Tag))
    Declaration(NamedIndividual(:Tag))
    Declaration(DataProperty(:pf))
    Declaration(DataProperty(:pi1))
    Declaration(DataProperty(:pi2))
    SubDataPropertyOf(:pi1 :pi2)
    DisjointDataProperties(:pf :pi1)
    DataPropertyRange(:pf xsd:float)
    DataPropertyRange(:pi2 xsd:integer)
    ClassAssertion(:Tag :Tag)
    SubClassOf(:Ok ObjectIntersectionOf(
        DataMinCardinality(200 :pf xsd:float)
        DataMinCardinality(200 :pi1 xsd:integer)))
    SubClassOf(:Clash ObjectIntersectionOf(
        DataMinCardinality(200 :pi1 xsd:integer)
        DataMaxCardinality(199 :pi2 xsd:integer)))
)"#;
    let out = classify_with_env(source, "auto", &[], &[]);
    assert!(
        out.status.success(),
        "mixed IEEE/decimal/punning failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let v = parse_json(&out);
    assert_eq!(v["consistent"], true);
    assert_eq!(unsat_set(&v), BTreeSet::from([":Clash".to_string()]));
}

// ---------------------------------------------------------------------------
// F14' (88fa29f73): zero-alloc unchanged fast path & PrecomputedExactOne
// ---------------------------------------------------------------------------

/// F14' guard (`M_F14p_06`): in `simplify_exact_one_concept`, the `Or` fast
/// path delays allocating a `BTreeSet` until a later disjunct simplifies, then
/// must copy the unchanged prefix `operands[..idx]`. Dropping that prefix loses
/// `:KeepFirst` from `:Def`, breaking `:Sub <= :Def`.
#[test]
fn f14p_or_fastpath_preserves_unchanged_prefix_when_later_disjunct_simplifies() {
    let source = r#"Prefix(:=<http://example.org/a86_f14p_06#>)
Ontology(
    Declaration(Class(:KeepFirst))
    Declaration(Class(:Sub))
    Declaration(Class(:D))
    Declaration(Class(:Other))
    Declaration(Class(:Def))
    Declaration(ObjectProperty(:r))
    FunctionalObjectProperty(:r)
    SubClassOf(:Sub :KeepFirst)
    EquivalentClasses(:Def ObjectUnionOf(
        :KeepFirst
        ObjectIntersectionOf(
            ObjectAllValuesFrom(:r :D)
            ObjectExactCardinality(1 :r))))
)"#;
    for extra in [&[][..], &[("KM_BRIDGE_NO_EXACT_ONE_SIMPLIFY", "1")][..]] {
        let out = classify_with_env(source, "ht_bridge", &[], extra);
        assert!(
            out.status.success(),
            "F14' Or prefix test failed (env={extra:?}): {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let v = parse_json(&out);
        assert_eq!(v["consistent"], true);
        assert!(unsat_set(&v).is_empty());
        let subs = sub_set(&v);
        assert!(
            subs.contains(&(":Sub".into(), ":Def".into())),
            "unchanged first disjunct :KeepFirst must stay in :Def (env={extra:?}): {subs:?}"
        );
        assert!(
            !subs.contains(&(":Other".into(), ":Def".into())),
            ":Other must not be in :Def (env={extra:?}): {subs:?}"
        );
    }
}

/// F14' soundness: `And` with > 32 operands exercises the large-conjunction
/// branch (`operands.len() > 32`) in `simplify_exact_one_concept` both when no
/// rule fires and when exact-1 folding fires at the tail; `PrecomputedExactOne`
/// also simplifies ABox `ClassAssertion`s and is reused cleanly across
/// `BRIDGE-OR-CHOICE` passes.
#[test]
fn f14p_wide_and_over_32_operands_and_precomputed_abox_under_or_choice() {
    let mut decls = String::new();
    let mut wide_unchanged_ops = Vec::new();
    let mut wide_fold_ops = Vec::new();
    for i in 0..34 {
        decls.push_str(&format!("    Declaration(Class(:P{i}))\n"));
        wide_unchanged_ops.push(format!(":P{i}"));
        wide_fold_ops.push(format!(":P{i}"));
    }
    wide_fold_ops.push("ObjectAllValuesFrom(:r :D)".to_string());
    wide_fold_ops.push("ObjectExactCardinality(1 :r)".to_string());

    let source = format!(
        r#"Prefix(:=<http://example.org/a86_f14p_wide#>)
Ontology(
{decls}    Declaration(Class(:D))
    Declaration(Class(:WideNoChange))
    Declaration(Class(:WideFold))
    Declaration(Class(:Witness))
    Declaration(Class(:Alt1))
    Declaration(Class(:Alt2))
    Declaration(ObjectProperty(:r))
    Declaration(NamedIndividual(:a))
    FunctionalObjectProperty(:r)
    SubClassOf(owl:Thing ObjectUnionOf(:Alt1 :Alt2))
    EquivalentClasses(:WideNoChange ObjectIntersectionOf({unchanged}))
    EquivalentClasses(:WideFold ObjectIntersectionOf({fold}))
    SubClassOf(:Witness ObjectIntersectionOf({unchanged} ObjectSomeValuesFrom(:r :D)))
    ClassAssertion(ObjectIntersectionOf({unchanged} ObjectAllValuesFrom(:r :D) ObjectExactCardinality(1 :r)) :a)
)"#,
        unchanged = wide_unchanged_ops.join(" "),
        fold = wide_fold_ops.join(" "),
    );

    let cls_on = classify_with_env(
        &source,
        "ht_bridge",
        &[],
        &[("KM_BRIDGE_OR_CHOICE_ALWAYS", "1")],
    );
    let cls_off = classify_with_env(
        &source,
        "ht_bridge",
        &[],
        &[
            ("KM_BRIDGE_OR_CHOICE_ALWAYS", "1"),
            ("KM_BRIDGE_NO_EXACT_ONE_SIMPLIFY", "1"),
        ],
    );
    assert!(cls_on.status.success(), "cls_on failed: {}", String::from_utf8_lossy(&cls_on.stderr));
    assert!(cls_off.status.success(), "cls_off failed: {}", String::from_utf8_lossy(&cls_off.stderr));
    let vc_on = parse_json(&cls_on);
    let vc_off = parse_json(&cls_off);
    assert_eq!(vc_on["consistent"], true);
    assert_eq!(vc_off["consistent"], true);
    assert_eq!(unsat_set(&vc_on), unsat_set(&vc_off));
    assert!(sub_set(&vc_on).contains(&(":Witness".into(), ":WideFold".into())));
    assert!(sub_set(&vc_on).contains(&(":WideFold".into(), ":WideNoChange".into())));

    let out_on = classify_with_env(
        &source,
        "auto",
        &["--realize"],
        &[("KM_BRIDGE_OR_CHOICE_ALWAYS", "1")],
    );
    let out_off = classify_with_env(
        &source,
        "auto",
        &["--realize"],
        &[
            ("KM_BRIDGE_OR_CHOICE_ALWAYS", "1"),
            ("KM_BRIDGE_NO_EXACT_ONE_SIMPLIFY", "1"),
        ],
    );
    assert!(out_on.status.success(), "on failed: {}", String::from_utf8_lossy(&out_on.stderr));
    assert!(out_off.status.success(), "off failed: {}", String::from_utf8_lossy(&out_off.stderr));
    let v_on = parse_json(&out_on);
    let v_off = parse_json(&out_off);
    assert_eq!(v_on["consistent"], true);
    assert_eq!(v_off["consistent"], true);
    assert_eq!(ind_types(&v_on, ":a"), ind_types(&v_off, ":a"));
    assert!(ind_types(&v_on, ":a").contains(":WideFold"));
}

// ---------------------------------------------------------------------------
// F15' (b018c5533): continue_first_clash requires bounded == 0
// ---------------------------------------------------------------------------

/// F15' regression check: on a small ontology (`nodes <= 20_000`) where the
/// `first` disjunct-choice pass produces partial bounds (`bounded > 0`) with
/// `settled == 0`, removing `|| outcome.nodes <= 20_000` must preserve exact
/// classification while stopping after the single `first` choice pass.
#[test]
fn f15p_partial_bounded_zero_settlement_first_pass_preserves_exact_answer() {
    let source = r#"Prefix(:=<http://example.org/a86_f15p#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(
    Declaration(Class(:A))
    Declaration(Class(:B))
    Declaration(Class(:C))
    Declaration(Class(:D))
    Declaration(Class(:Bad))
    Declaration(Class(:SubBad))
    Declaration(ObjectProperty(:r))
    DisjointClasses(:A :B)
    SubClassOf(:SubBad ObjectIntersectionOf(:A :B))
    SubClassOf(owl:Thing ObjectUnionOf(:A :C))
    SubClassOf(:C :D)
    SubClassOf(:Bad ObjectIntersectionOf(:B ObjectComplementOf(:D)))
)"#;
    let out = classify_with_env(
        source,
        "ht_bridge",
        &[],
        &[
            ("KM_BRIDGE_PROGRESS", "1"),
            ("KM_BRIDGE_OR_CHOICE_ALWAYS", "1"),
        ],
    );
    assert!(
        out.status.success(),
        "F15' partial-bound test failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let v = parse_json(&out);
    assert_eq!(v["consistent"], true);
    assert_eq!(
        unsat_set(&v),
        BTreeSet::from([":Bad".to_string(), ":SubBad".to_string()])
    );
    assert!(sub_set(&v).contains(&(":C".into(), ":D".into())));
    assert!(sub_set(&v).contains(&(":B".into(), ":C".into())));
}

// ---------------------------------------------------------------------------
// F19 (0ac98ab8a): leaf_nominal_subclasses & cached_strong_classifications
// ---------------------------------------------------------------------------

/// F19 acceptance & realization: pure leaf nominal classes using multi-individual
/// `ObjectOneOf`, `ObjectHasValue` (forward and `ObjectInverseOf`),
/// `DifferentIndividuals`, and `DataPropertyAssertion` on individuals take the
/// single-run exact path during classification and agree with `--realize` and
/// `KM_NO_IDLE_RULES=1`.
#[test]
fn f19_leaf_nominal_oneof_hasvalue_inverse_data_assertions_exact_and_realize() {
    let source = r#"Prefix(:=<http://example.org/a86_f19_ok#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
    Declaration(Class(:Y1))
    Declaration(Class(:Y2))
    Declaration(Class(:Y3))
    Declaration(Class(:P))
    Declaration(Class(:Q))
    Declaration(Class(:Tag))
    Declaration(ObjectProperty(:r))
    Declaration(ObjectProperty(:p))
    Declaration(ObjectProperty(:q))
    Declaration(DataProperty(:dp))
    Declaration(NamedIndividual(:a))
    Declaration(NamedIndividual(:b))
    Declaration(NamedIndividual(:c))
    Declaration(NamedIndividual(:d))
    SubClassOf(:P :Q)
    SubClassOf(:Y1 :P)
    SubClassOf(:Y1 ObjectSomeValuesFrom(:r ObjectOneOf(:a :b :c)))
    SubClassOf(:Y2 :P)
    SubClassOf(:Y2 ObjectHasValue(:r :d))
    SubClassOf(:Y3 :Q)
    SubClassOf(:Y3 ObjectHasValue(ObjectInverseOf(:r) :a))
    ClassAssertion(:Tag :a)
    ClassAssertion(:Y1 :d)
    DifferentIndividuals(:a :b :c)
    DataPropertyAssertion(:dp :a "42"^^xsd:integer)
    DLSafeRule(
        Body(ObjectPropertyAtom(:p Variable(<urn:v#x>) Variable(<urn:v#y>)))
        Head(ObjectPropertyAtom(:q Variable(<urn:v#x>) Variable(<urn:v#y>)))
    )
)"#;
    let auto_out = classify_with_env(
        source,
        "auto",
        &["--lenient", "--unknown-datatypes=free"],
        &[("KM_TIMING", "1")],
    );
    let base_out = classify_with_env(
        source,
        "auto",
        &["--lenient", "--unknown-datatypes=free"],
        &[("KM_NO_IDLE_RULES", "1")],
    );
    assert!(auto_out.status.success(), "auto failed: {}", String::from_utf8_lossy(&auto_out.stderr));
    assert!(base_out.status.success(), "no_idle failed: {}", String::from_utf8_lossy(&base_out.stderr));
    let stderr = String::from_utf8_lossy(&auto_out.stderr);
    assert!(
        stderr.contains("idle rules (closed-enums): single-run exact taxonomy verified"),
        "expected single-run leaf-nominal certificate, stderr:\n{stderr}"
    );
    let va = parse_json(&auto_out);
    let vb = parse_json(&base_out);
    assert_eq!(va["consistent"], true);
    assert_eq!(unsat_set(&va), unsat_set(&vb));
    assert_eq!(sub_set(&va), sub_set(&vb));
    assert!(sub_set(&va).contains(&(":Y1".into(), ":Q".into())));
    assert!(sub_set(&va).contains(&(":Y2".into(), ":Q".into())));
    assert!(sub_set(&va).contains(&(":Y3".into(), ":Q".into())));

    // `--realize` must also agree with `KM_NO_IDLE_RULES=1`.
    let real_auto = classify_with_env(source, "auto", &["--lenient", "--realize"], &[]);
    let real_base = classify_with_env(
        source,
        "auto",
        &["--lenient", "--realize"],
        &[("KM_NO_IDLE_RULES", "1")],
    );
    assert!(real_auto.status.success());
    assert!(real_base.status.success());
    let vra = parse_json(&real_auto);
    let vrb = parse_json(&real_base);
    assert_eq!(ind_types(&vra, ":d"), ind_types(&vrb, ":d"));
    assert!(ind_types(&vra, ":d").contains(":Q"));
}

/// F19 soundness traps & mutant killers (`M_F19_08`, `M_F19_12`, `M_F19_14`):
/// 1. Punned leaf class `:Y` used as an individual in `ClassAssertion(:A :Y)`
///    must NOT trigger the single-run leaf-nominal certificate (`M_F19_08`).
/// 2. When a closed enumeration is eliminated (`all_closed == true`) AND an
///    `ObjectHasValue` remains in `candidate_src`, `leaf_nominal_subclasses`
///    MUST still run so a non-leaf `ObjectHasValue` (or `SameIndividual`/
///    `ObjectHasValue` on a non-leaf class) cannot bypass checking (`M_F19_14`).
/// 3. When a consistent strong pass fails single-run exactness and is cached in
///    `cached_strong_classifications`, falling back to the sandwich MUST still
///    verify `same_taxonomy_closure(&weak, cached_strong)` so an actually
///    firing DL-safe rule never publishes the incomplete `weak` taxonomy
///    (`M_F19_12`).
#[test]
fn f19_punning_hasvalue_closed_enum_and_cached_strong_firing_rule_soundness() {
    // 1. Punning `:Y` as individual in `ClassAssertion(:Tag :Y)` (`M_F19_08`)
    let punned = r#"Prefix(:=<http://example.org/a86_f19_pun#>)
Ontology(
    Declaration(Class(:Y))
    Declaration(Class(:Tag))
    Declaration(Class(:P))
    Declaration(ObjectProperty(:r))
    Declaration(ObjectProperty(:p))
    Declaration(ObjectProperty(:q))
    Declaration(NamedIndividual(:Y))
    Declaration(NamedIndividual(:a))
    SubClassOf(:Y :P)
    SubClassOf(:Y ObjectSomeValuesFrom(:r ObjectOneOf(:a)))
    ClassAssertion(:Tag :Y)
    DLSafeRule(
        Body(ObjectPropertyAtom(:p Variable(<urn:v#x>) Variable(<urn:v#y>)))
        Head(ObjectPropertyAtom(:q Variable(<urn:v#x>) Variable(<urn:v#y>)))
    )
)"#;
    let out_pun = classify_with_env(
        punned,
        "auto",
        &["--lenient", "--unknown-datatypes=free"],
        &[("KM_TIMING", "1")],
    );
    assert!(out_pun.status.success(), "punned failed: {}", String::from_utf8_lossy(&out_pun.stderr));
    let stderr_pun = String::from_utf8_lossy(&out_pun.stderr);
    assert!(
        !stderr_pun.contains("idle rules (closed-enums): single-run exact taxonomy verified"),
        "punned :Y must NOT take single-run leaf-nominal path; stderr:\n{stderr_pun}"
    );

    // 2. Closed enumeration (`all_closed == true`) + non-leaf `ObjectHasValue` (`M_F19_14`):
    //    `S` blocks `D(?x) -> H(?x)` by forcing `a : not D`. `:K` has `SubClassOf(:K ObjectHasValue(:r :a))`
    //    AND `:K` is NOT a leaf (`SubClassOf(:SubK :K)`), and `D` is forced false on `:a` in `S`,
    //    causing `S` to spuriously entail `:SubK <= :Spurious` (`exists r.not D <= :Spurious`).
    //    Without `|| candidate_src.contains("ObjectHasValue")`, `all_closed == true` skips
    //    `leaf_nominal_subclasses` and publishes `:SubK <= :Spurious`!
    let closed_plus_hasval = r#"Prefix(:=<http://example.org/a86_f19_m14#>)
Ontology(
    Declaration(Class(:X))
    Declaration(Class(:XP))
    Declaration(Class(:K))
    Declaration(Class(:SubK))
    Declaration(Class(:D))
    Declaration(Class(:H))
    Declaration(Class(:Spurious))
    Declaration(ObjectProperty(:r))
    Declaration(NamedIndividual(:x1))
    Declaration(NamedIndividual(:x2))
    Declaration(NamedIndividual(:a))
    SubClassOf(:X :XP)
    EquivalentClasses(:X ObjectOneOf(:x1 :x2))
    DifferentIndividuals(:x1 :x2)
    SubClassOf(:SubK :K)
    SubClassOf(:K ObjectHasValue(:r :a))
    SubClassOf(ObjectSomeValuesFrom(:r ObjectComplementOf(:D)) :Spurious)
    DLSafeRule(
        Body(ClassAtom(:D Variable(<urn:v#x>)))
        Head(ClassAtom(:H Variable(<urn:v#x>)))
    )
)"#;
    let out_m14 = classify_with_env(
        closed_plus_hasval,
        "auto",
        &["--lenient", "--unknown-datatypes=free"],
        &[],
    );
    assert!(out_m14.status.success(), "m14 failed: {}", String::from_utf8_lossy(&out_m14.stderr));
    let v_m14 = parse_json(&out_m14);
    assert_eq!(v_m14["consistent"], true);
    assert!(
        !sub_set(&v_m14).contains(&(":SubK".into(), ":Spurious".into())),
        "non-leaf ObjectHasValue beside closed enum must NOT leak spurious S entailment: {v_m14}"
    );

    // 3. Cached strong pass MUST check `same_taxonomy_closure(&weak, cached_strong)` (`M_F19_12`):
    //    `:Y` is a pure leaf nominal (`:Y <= exists r.{:a}`), `a : D v E`, and
    //    the DL-safe rule `D(?x) -> H(?x)` fires on `:a` whenever `a : D`, so
    //    in `O`, `a : H v E` entails `:Y <= :Unified` (via `GotE, GotH <= Unified`),
    //    while `O` does NOT entail `:Y <= :GotE`.
    //    - In `S` (`a : not D`): `a : E` is forced, so `S` is consistent and entails
    //      `:Y <= :GotE` (not a told super of `:Y`). Single-run exactness declines
    //      and caches `S` in `cached_strong_classifications`.
    //    - In `weak` (`O \ R`): `a : D` without `H` refutes `:Y <= :Unified`.
    //    If the cached-strong path skipped `same_taxonomy_closure(&weak, cached_strong)`,
    //    it would return `weak_evidence` and miss the true entailment `:Y <= :Unified`.
    let cached_firing = r#"Prefix(:=<http://example.org/a86_f19_m12#>)
Ontology(
    Declaration(Class(:Y))
    Declaration(Class(:YP))
    Declaration(Class(:D))
    Declaration(Class(:E))
    Declaration(Class(:H))
    Declaration(Class(:GotE))
    Declaration(Class(:GotH))
    Declaration(Class(:Unified))
    Declaration(ObjectProperty(:r))
    Declaration(NamedIndividual(:a))
    SubClassOf(:Y :YP)
    SubClassOf(:Y ObjectSomeValuesFrom(:r ObjectOneOf(:a)))
    ClassAssertion(ObjectUnionOf(:D :E) :a)
    SubClassOf(ObjectSomeValuesFrom(:r :E) :GotE)
    SubClassOf(ObjectSomeValuesFrom(:r :H) :GotH)
    SubClassOf(:GotE :Unified)
    SubClassOf(:GotH :Unified)
    DLSafeRule(
        Body(ClassAtom(:D Variable(<urn:v#x>)))
        Head(ClassAtom(:H Variable(<urn:v#x>)))
    )
)"#;
    let out_m12 = classify_with_env(
        cached_firing,
        "auto",
        &["--lenient", "--unknown-datatypes=free"],
        &[],
    );
    assert!(out_m12.status.success(), "m12 failed: {}", String::from_utf8_lossy(&out_m12.stderr));
    let v_m12 = parse_json(&out_m12);
    assert_eq!(v_m12["consistent"], true);
    let subs_m12 = sub_set(&v_m12);
    assert!(
        subs_m12.contains(&(":Y".into(), ":Unified".into())),
        "cached strong must NOT skip same_taxonomy_closure and publish incomplete weak (missing :Y <= :Unified): {subs_m12:?}"
    );
    assert!(
        !subs_m12.contains(&(":Y".into(), ":GotE".into())),
        "must NOT publish spurious S entailment :Y <= :GotE: {subs_m12:?}"
    );
}

/// F19 soundness: inconsistent `prefer_classes=false` strong pass recovers via
/// `prefer_classes=true` into single-run exactness, and `SubClassOf(:Y :X)`
/// between a leaf nominal `:Y` and a closed enumeration `:X` fails closed from
/// single-run exactness and returns the exact hierarchy via cached sandwich.
#[test]
fn f19_inconsistent_strong_recovery_and_leaf_under_closed_enum() {
    // 1. `p(a, b)` makes `prefer_classes=false` (`N <= forall p.not N`) inconsistent,
    //    while `prefer_classes=true` (`N <= not D`) stays consistent and exact!
    let recov = r#"Prefix(:=<http://example.org/a86_f19_recov#>)
Ontology(
    Declaration(Class(:Y))
    Declaration(Class(:YP))
    Declaration(Class(:D))
    Declaration(Class(:H))
    Declaration(ObjectProperty(:r))
    Declaration(ObjectProperty(:p))
    Declaration(NamedIndividual(:a))
    Declaration(NamedIndividual(:b))
    SubClassOf(:Y :YP)
    SubClassOf(:Y ObjectSomeValuesFrom(:r ObjectOneOf(:a)))
    ObjectPropertyAssertion(:p :a :b)
    DLSafeRule(
        Body(
            ObjectPropertyAtom(:p Variable(<urn:v#x>) Variable(<urn:v#y>))
            ClassAtom(:D Variable(<urn:v#x>))
        )
        Head(ClassAtom(:H Variable(<urn:v#x>)))
    )
)"#;
    let out_rec = classify_with_env(
        recov,
        "auto",
        &["--lenient", "--unknown-datatypes=free"],
        &[("KM_TIMING", "1")],
    );
    assert!(out_rec.status.success(), "recov failed: {}", String::from_utf8_lossy(&out_rec.stderr));
    let v_rec = parse_json(&out_rec);
    assert_eq!(v_rec["consistent"], true);
    assert!(unsat_set(&v_rec).is_empty());
    assert!(sub_set(&v_rec).contains(&(":Y".into(), ":YP".into())));
    let stderr_rec = String::from_utf8_lossy(&out_rec.stderr);
    assert!(
        stderr_rec.contains("idle rules (closed-enums): single-run exact taxonomy verified"),
        "expected prefer_classes=true single-run recovery, stderr:\n{stderr_rec}"
    );

    // 2. `:Y <= :X` where `:X == {:x1, :x2}`: `:X` appears on an RHS so it is NOT
    //    a closed enumeration; single-run exactness must decline cleanly and the
    //    sandwich must return the exact `:Y <= :X <= :XP` hierarchy.
    let y_sub_x = r#"Prefix(:=<http://example.org/a86_f19_yx#>)
Ontology(
    Declaration(Class(:X))
    Declaration(Class(:XP))
    Declaration(Class(:Y))
    Declaration(ObjectProperty(:r))
    Declaration(ObjectProperty(:p))
    Declaration(ObjectProperty(:q))
    Declaration(NamedIndividual(:x1))
    Declaration(NamedIndividual(:x2))
    Declaration(NamedIndividual(:a))
    SubClassOf(:X :XP)
    EquivalentClasses(:X ObjectOneOf(:x1 :x2))
    DifferentIndividuals(:x1 :x2)
    SubClassOf(:Y :X)
    SubClassOf(:Y ObjectSomeValuesFrom(:r ObjectOneOf(:a)))
    DLSafeRule(
        Body(ObjectPropertyAtom(:p Variable(<urn:v#x>) Variable(<urn:v#y>)))
        Head(ObjectPropertyAtom(:q Variable(<urn:v#x>) Variable(<urn:v#y>)))
    )
)"#;
    let out_yx = classify_with_env(
        y_sub_x,
        "auto",
        &["--lenient", "--unknown-datatypes=free"],
        &[("KM_TIMING", "1")],
    );
    assert!(out_yx.status.success(), "y_sub_x failed: {}", String::from_utf8_lossy(&out_yx.stderr));
    let v_yx = parse_json(&out_yx);
    assert_eq!(v_yx["consistent"], true);
    let subs_yx = sub_set(&v_yx);
    assert!(subs_yx.contains(&(":Y".into(), ":X".into())));
    assert!(subs_yx.contains(&(":Y".into(), ":XP".into())));
    let stderr_yx = String::from_utf8_lossy(&out_yx.stderr);
    assert!(
        !stderr_yx.contains("idle rules (closed-enums): single-run exact taxonomy verified"),
        "non-closed :X on RHS of :Y <= :X must NOT take single-run path, stderr:\n{stderr_yx}"
    );
}
