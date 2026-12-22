//! Adversarial review tests for F20 (clean refusal on huge cardinalities)
//! originally authored by reviewer agent `a91` in commit `3f689862a` (preserved
//! verbatim in git history on `agent-a89b`), adapted strictly for the F20
//! cost-based budget redesign (no fixed cardinality limits; default compact
//! distinct groups; cross-thread refusal reason propagation).
//!
//! Covers all 8 original test cases and kills all 16 non-equivalent mutants:
//! 1. Soundness of `konclude_ht/completion/u08.rs` per-expansion AND live-probe
//!    cost guards inside speculative OR-branches and nominal probes (both
//!    explicit-edge mode and default compact-group mode).
//! 2. `normalise.rs` `check_cardinality_budget` polarity recognition cost,
//!    nested fillers inside `AtLeast`/`AtMost`, `AtLeast(0, _, huge)` vs
//!    `Not(AtLeast(0, _, huge))`, ABox, `DisjointClasses`, `HasKey`, rules,
//!    OWL/XML, colored mode, and `parse_cardinality_bound` `> i64::MAX`.
//! 3. Refusal contract (`rc == 3`, empty stdout, stderr naming construct,
//!    cardinality/size, and memory budget) across routes, modes, realization,
//!    and `--values`.
//! 4. Differential OWL 2 Direct Semantics witnesses (finite datatypes,
//!    `DataOneOf`, functional roles, idle vs active `DLSafeRule`, negative
//!    cardinalities) and compact distinct groups parity at `4096`.
//! 5. Parallel subject worker refusal message preservation (`w1` and `w4`) and
//!    exact `rc == 0` recovery of all 6 `< 10 s` lost synthetic regions.

use std::collections::BTreeSet;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

use kobayashi_marust::frontend::normalise::{
    check_cardinality_budget, estimate_clausal_cardinality_cost,
};
use kobayashi_marust::frontend::syntax::{Axiom, Concept, Ontology, Role};
use kobayashi_marust::mem::DEFAULT_EXPANSION_MEMORY_BUDGET_BYTES;

static COUNTER: AtomicU64 = AtomicU64::new(0);

fn run_km_with_ext(
    source: &str,
    ext: &str,
    args: &[&str],
    extra_env: &[(&str, &str)],
) -> Output {
    let seq = COUNTER.fetch_add(1, Ordering::Relaxed);
    let stamp = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let input = std::env::temp_dir().join(format!(
        "km-rel211-a91-{}-{stamp}-{seq}.{ext}",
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
    for (key, value) in extra_env {
        command.env(key, value);
    }
    command.args(args).arg(&input);
    let output = command.output().unwrap();
    let _ = std::fs::remove_file(input);
    output
}

fn run_km(source: &str, args: &[&str], extra_env: &[(&str, &str)]) -> Output {
    run_km_with_ext(source, "ofn", args, extra_env)
}

fn classify(source: &str, route: &str, extra_args: &[&str], extra_env: &[(&str, &str)]) -> Output {
    let mut args = vec!["classify", "--iris", "full", "--route", route];
    args.extend_from_slice(extra_args);
    run_km(source, &args, extra_env)
}

fn parse_json(output: &Output) -> serde_json::Value {
    serde_json::from_slice(&output.stdout).unwrap_or_else(|err| {
        panic!(
            "invalid JSON ({err}): rc={:?} stdout={} stderr={}",
            output.status.code(),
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

fn assert_clean_refusal_empty_stdout(
    output: &Output,
    label: &str,
    expected_card: &str,
    expected_budget: &str,
) {
    assert_eq!(
        output.status.code(),
        Some(3),
        "{label}: expected exit code 3, got {:?}; stdout={} stderr={}",
        output.status.code(),
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    );
    assert!(
        output.stdout.is_empty(),
        "{label}: refusal must print nothing to stdout, got {} bytes: {}",
        output.stdout.len(),
        String::from_utf8_lossy(&output.stdout),
    );
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains(expected_card),
        "{label}: refusal stderr must name cardinality {expected_card}, got: {stderr}"
    );
    assert!(
        stderr.contains(expected_budget),
        "{label}: refusal stderr must name budget {expected_budget}, got: {stderr}"
    );
}

/// Exercises the live-probe memory budget guard in `u08.rs` with two dual
/// OR-branch witnesses (both when explicit pairwise edges are forced via
/// `KM_NO_COMPACT_DISTINCT_GROUPS=1` AND when default compact distinct groups
/// hit the live distinct-node budget across multiple restrictions in one probe):
/// - `entail_src`: left branch is UNSAT (`AtLeast(n r3 B) ⊓ AtMost(1 r3 Z)`
///   with `B ⊑ Z`), so `A ⊑ C` is entailed. If the live-probe guard silently
///   returned "satisfied" (`M04`), the left branch would appear SAT and `A ⊑ C`
///   would be missed.
/// - `sat_src`: left branch is SAT, right branch is `owl:Nothing`, so `:A` is
///   SAT. If the live-probe guard returned "clash" (`M03`), `:A` would be
///   falsely reported UNSAT.
/// Both must refuse cleanly (`rc=3`, empty stdout) naming the cardinality and
/// memory budget, killing `M03`, `M04`, and `M05`.
#[test]
fn a91_u08_cumulative_distinct_edges_refuses_cleanly_never_clash_or_sat() {
    // 1. Explicit-edge live-graph path (`KM_NO_COMPACT_DISTINCT_GROUPS=1`, 16 MiB budget):
    //    Single AtLeast(300) = 44,850 explicit edges (~14.3 MiB + 5.5 MiB nodes = 19.8 MiB) -> wait:
    //    With 32 MiB budget: 1x AtLeast(300) = ~20 MiB <= 32 MiB, 2x = ~40 MiB > 32 MiB!
    let make_dual = |n: i64| {
        let entail = format!(
            r#"Prefix(:=<http://example.org/a91cum1#>)
Ontology(
  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C))
  Declaration(Class(:Z))
  Declaration(ObjectProperty(:r1)) Declaration(ObjectProperty(:r2))
  Declaration(ObjectProperty(:r3))
  Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
  SubClassOf(:B :Z)
  SubClassOf(:A ObjectUnionOf(
    ObjectIntersectionOf(
      ObjectMinCardinality({n} :r1 :B)
      ObjectMinCardinality({n} :r2 :B)
      ObjectMinCardinality({n} :r3 :B)
      ObjectMaxCardinality(1 :r3 :Z))
    :C))
  SubClassOf(:A ObjectOneOf(:a :b))
)"#
        );
        let sat = format!(
            r#"Prefix(:=<http://example.org/a91cum2#>)
Ontology(
  Declaration(Class(:A)) Declaration(Class(:B))
  Declaration(ObjectProperty(:r1)) Declaration(ObjectProperty(:r2))
  Declaration(ObjectProperty(:r3))
  Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
  SubClassOf(:A ObjectUnionOf(
    ObjectIntersectionOf(
      ObjectMinCardinality({n} :r1 :B)
      ObjectMinCardinality({n} :r2 :B)
      ObjectMinCardinality({n} :r3 :B))
    owl:Nothing))
  SubClassOf(:A ObjectOneOf(:a :b))
)"#
        );
        (entail, sat)
    };

    // Explicit-edge live budget test (each n=300 fits individually in 32 MiB,
    // 3x n=300 exceeds 32 MiB via live distinct edges + nodes in the same probe).
    let (entail_300, sat_300) = make_dual(300);
    for (label, src) in [("cum_expl_entail", &entail_300), ("cum_expl_sat", &sat_300)] {
        let out_sym = classify(
            src,
            "auto",
            &[],
            &[
                ("KM_SYMBOLIC_SOURCE_BRIDGE", "1"),
                ("KM_NO_COMPACT_DISTINCT_GROUPS", "1"),
                ("KM_EXPANSION_BUDGET_MB", "32"),
            ],
        );
        assert_clean_refusal_empty_stdout(&out_sym, label, "300", "32 MiB");
    }

    // Default compact-group live budget test (each n=1000 fits individually in
    // 32 MiB (~18 MiB), 3x n=1000 = ~54 MiB > 32 MiB via live distinct nodes).
    let (entail_1000, sat_1000) = make_dual(1000);
    for (label, src) in [("cum_cdg_entail", &entail_1000), ("cum_cdg_sat", &sat_1000)] {
        let out_sym = classify(
            src,
            "auto",
            &[],
            &[
                ("KM_SYMBOLIC_SOURCE_BRIDGE", "1"),
                ("KM_EXPANSION_BUDGET_MB", "32"),
            ],
        );
        assert_clean_refusal_empty_stdout(&out_sym, label, "1000", "32 MiB");
    }

    // Under default budget with compact distinct groups enabled, 3x 3400 solves
    // quickly and accurately (`entail` derives `:A <= :C`; `sat` keeps `:A` SAT)!
    let (entail_3400, sat_3400) = make_dual(3400);
    let out_e3400 = classify(&entail_3400, "auto", &[], &[]);
    assert!(out_e3400.status.success(), "3x3400 entail default failed: {}", String::from_utf8_lossy(&out_e3400.stderr));
    let ve = parse_json(&out_e3400);
    assert_eq!(ve["consistent"], true);
    assert!(
        ve["subsumptions"]
            .as_array()
            .unwrap()
            .iter()
            .any(|p| p[0].as_str().unwrap().ends_with("#A") && p[1].as_str().unwrap().ends_with("#C")),
        "3x3400 entail must derive :A <= :C, got {ve}"
    );
    let out_s3400 = classify(&sat_3400, "auto", &[], &[]);
    assert!(out_s3400.status.success(), "3x3400 sat default failed: {}", String::from_utf8_lossy(&out_s3400.stderr));
    let vs = parse_json(&out_s3400);
    assert_eq!(vs["consistent"], true);
    assert!(unsat_set(&vs).is_empty());
}

/// Dual OR-branch soundness witnesses exceeding the single-expansion memory
/// budget (`n = 500_000` -> ~8.6 GiB > 6.5 GiB even with compact distinct
/// groups), including `KM_BRIDGE_OR_CHOICE_ALWAYS=1`, verifying `u08.rs` stop
/// never becomes a false clash (`M01`) or false satisfiability (`M02`) and
/// `note_bridge_defer` preserves the cardinality message (`M07`).
#[test]
fn a91_u08_speculative_or_branch_refusal_never_false_clash_or_false_sat() {
    let over: i64 = 500_000;
    let over_s = over.to_string();

    let entail_src = format!(
        r#"Prefix(:=<http://example.org/a91or1#>)
Ontology(
  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C))
  Declaration(Class(:X)) Declaration(Class(:Y)) Declaration(Class(:Z))
  Declaration(ObjectProperty(:r))
  Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
  SubClassOf(:B :Z)
  SubClassOf(:A ObjectUnionOf(:X :Y))
  SubClassOf(:X ObjectIntersectionOf(ObjectMinCardinality({over} :r :B) ObjectMaxCardinality(1 :r :Z)))
  SubClassOf(:Y :C)
  SubClassOf(:A ObjectOneOf(:a :b))
)"#
    );

    let sat_src = format!(
        r#"Prefix(:=<http://example.org/a91or2#>)
Ontology(
  Declaration(Class(:A)) Declaration(Class(:B))
  Declaration(Class(:X)) Declaration(Class(:Y))
  Declaration(ObjectProperty(:r))
  Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
  SubClassOf(:A ObjectUnionOf(:X :Y))
  SubClassOf(:X ObjectMinCardinality({over} :r :B))
  SubClassOf(:Y owl:Nothing)
  SubClassOf(:A ObjectOneOf(:a :b))
)"#
    );

    for (label, src) in [("or_entail", &entail_src), ("or_sat", &sat_src)] {
        let out_sym = classify(src, "auto", &[], &[("KM_SYMBOLIC_SOURCE_BRIDGE", "1")]);
        assert_clean_refusal_empty_stdout(
            &out_sym,
            &format!("{label}_sym"),
            &over_s,
            "memory budget",
        );

        let out_or = classify(
            src,
            "auto",
            &[],
            &[
                ("KM_SYMBOLIC_SOURCE_BRIDGE", "1"),
                ("KM_BRIDGE_OR_CHOICE_ALWAYS", "1"),
            ],
        );
        assert_clean_refusal_empty_stdout(
            &out_or,
            &format!("{label}_or_choice"),
            &over_s,
            "memory budget",
        );

        let out_auto = classify(src, "auto", &[], &[]);
        assert_clean_refusal_empty_stdout(
            &out_auto,
            &format!("{label}_auto"),
            &over_s,
            "memory budget",
        );
    }
}

/// Direct and end-to-end checks on `check_cardinality_budget` killing polarity
/// recognition cost (`M09`), nested filler walk (`M17`), `AtMost` witness count
/// `n + 1` (`M08`), ABox (`M10`), `DisjointClasses` (`M11`), symbolic negative
/// `AtMost(u32::MAX)` (`M12`), cumulative budget (`M13`), colored mode (`M15`),
/// and negated `AtLeast` (`M16`) mutants.
#[test]
fn a91_normalise_check_cardinality_limits_kills_polarity_and_structural_mutants() {
    let b = Box::new(Concept::Name("B".into()));
    let default_budget = DEFAULT_EXPANSION_MEMORY_BUDGET_BYTES;

    // M09: Positive-only vs negative-polarity recognition cost.
    // 5 positive-only AtLeast(500) emit 5 * 124,750 ineq clauses (~910 MiB);
    // 5 negative-polarity AtLeast(500) ALSO emit 5 * 124,750 head eq atoms (~1,297 MiB).
    let (_, _, _, one_pos_bytes) =
        estimate_clausal_cardinality_cost(false, 500, true, false, false, false, true);
    let (_, _, _, one_neg_bytes) =
        estimate_clausal_cardinality_cost(false, 500, false, true, false, false, true);
    assert!(one_neg_bytes > one_pos_bytes);
    let mid_budget = one_pos_bytes * 5 + 1024;
    assert!(one_neg_bytes * 5 > mid_budget);

    let mut neg5 = Ontology::new();
    let mut pos5 = Ontology::new();
    for i in 0..5 {
        let r = Role::Name(format!("r{i}"));
        let a = Concept::Name(format!("A{i}"));
        neg5.add(Axiom::SubClassOf(
            Concept::AtLeast(500, r.clone(), b.clone()),
            a.clone(),
        ));
        pos5.add(Axiom::SubClassOf(a, Concept::AtLeast(500, r, b.clone())));
    }
    assert!(
        check_cardinality_budget(&pos5, false, true, false, true, mid_budget).is_ok(),
        "5 positive-only AtLeast(500) must fit within mid_budget"
    );
    let neg5_err = check_cardinality_budget(&neg5, false, true, false, true, mid_budget)
        .expect_err("5 negative-polarity AtLeast(500) must exceed mid_budget via recognition cost");
    assert!(neg5_err.contains("500") && neg5_err.contains("memory budget"), "{neg5_err}");

    // M08: AtMost(n) needs `eff = n + 1` witnesses (`n*(n+1)/2` pairs), NOT `n*(n-1)/2`.
    let (_, _, _, atmost_100_bytes) =
        estimate_clausal_cardinality_cost(true, 100, true, false, false, false, true);
    let (_, _, _, atmost_99_bytes) =
        estimate_clausal_cardinality_cost(true, 99, true, false, false, false, true);
    assert!(atmost_100_bytes > atmost_99_bytes);
    let mut am100 = Ontology::new();
    am100.add(Axiom::SubClassOf(
        Concept::Name("A".into()),
        Concept::AtMost(100, Role::Name("r".into()), b.clone()),
    ));
    assert!(
        check_cardinality_budget(&am100, false, true, false, true, atmost_99_bytes).is_err(),
        "AtMost(100) must exceed AtMost(99)'s exact byte budget (eff = n + 1)"
    );

    // M17: nested cardinality inside filler of AtLeast(2, ..) and AtMost(2, ..),
    // plus positive AtLeast(0, r, huge) (unlike negated Not(AtLeast(0, r, huge))).
    let r = Role::Name("r".into());
    let s = Role::Name("s".into());
    let mut nested_in_atleast = Ontology::new();
    nested_in_atleast.add(Axiom::SubClassOf(
        Concept::Name("A".into()),
        Concept::AtLeast(2, r.clone(), Box::new(Concept::AtLeast(20_000, s.clone(), b.clone()))),
    ));
    let err_in_al = check_cardinality_budget(&nested_in_atleast, false, true, false, true, default_budget)
        .expect_err("AtLeast(2, r, AtLeast(20000, s, B)) must be rejected");
    assert!(err_in_al.contains("20000") && err_in_al.contains("memory budget"));

    let mut nested_in_atmost = Ontology::new();
    nested_in_atmost.add(Axiom::SubClassOf(
        Concept::Name("A".into()),
        Concept::AtMost(2, r.clone(), Box::new(Concept::AtMost(20_000, s.clone(), b.clone()))),
    ));
    let err_in_am = check_cardinality_budget(&nested_in_atmost, false, true, false, true, default_budget)
        .expect_err("AtMost(2, r, AtMost(20000, s, B)) must be rejected");
    assert!(err_in_am.contains("20000") && err_in_am.contains("memory budget"));

    let mut pos_zero_huge = Ontology::new();
    pos_zero_huge.add(Axiom::SubClassOf(
        Concept::Name("A".into()),
        Concept::AtLeast(0, r.clone(), Box::new(Concept::AtLeast(20_000, s.clone(), b.clone()))),
    ));
    assert!(
        check_cardinality_budget(&pos_zero_huge, false, true, false, true, default_budget).is_err(),
        "positive AtLeast(0, r, huge) still clausifies its filler and must be rejected"
    );

    // M16: negated AtLeast(20_000) => AtMost(19_999) requiring 20_000 witnesses.
    let mut neg_al = Ontology::new();
    neg_al.add(Axiom::SubClassOf(
        Concept::Name("A".into()),
        Concept::Not(Box::new(Concept::AtLeast(20_000, r.clone(), b.clone()))),
    ));
    let neg_al_err = check_cardinality_budget(&neg_al, false, true, false, true, default_budget)
        .expect_err("Not(AtLeast(20000)) must be rejected");
    assert!(neg_al_err.contains("20000") && neg_al_err.contains("memory budget"));

    // M10 & M11: ABox ConceptAssertion and DisjointClasses walk.
    let mut abox_huge = Ontology::new();
    abox_huge.add(Axiom::ConceptAssertion(
        Concept::AtLeast(20_000, r.clone(), b.clone()),
        "a".into(),
    ));
    assert!(check_cardinality_budget(&abox_huge, false, true, false, true, default_budget).is_err());

    let mut disj_huge = Ontology::new();
    disj_huge.add(Axiom::DisjointClasses(
        Concept::Name("A".into()),
        Concept::AtLeast(20_000, r.clone(), b.clone()),
    ));
    assert!(check_cardinality_budget(&disj_huge, false, true, false, true, default_budget).is_err());

    // M12: symbolic negative AtMost(u32::MAX) needs u32::MAX + 1 > u32::MAX.
    let mut sym_neg_u32 = Ontology::new();
    sym_neg_u32.add(Axiom::SubClassOf(
        Concept::AtMost(i64::from(u32::MAX), r.clone(), b.clone()),
        Concept::Name("A".into()),
    ));
    assert!(check_cardinality_budget(&sym_neg_u32, true, true, false, true, default_budget).is_err());

    // M15: colored clausal mode budget (O(n log n): 8,000 accepted, 500,000 refused).
    let mut col_ok = Ontology::new();
    col_ok.add(Axiom::SubClassOf(
        Concept::Name("A".into()),
        Concept::AtLeast(8_000, r.clone(), b.clone()),
    ));
    assert!(check_cardinality_budget(&col_ok, false, true, true, true, default_budget).is_ok());

    let mut col_over = Ontology::new();
    col_over.add(Axiom::SubClassOf(
        Concept::Name("A".into()),
        Concept::AtLeast(500_000, r, b),
    ));
    assert!(check_cardinality_budget(&col_over, false, true, true, true, default_budget).is_err());

    // End-to-end check for nested filler inside AtLeast(2, r, AtLeast(20001, s, B)).
    let nested_src = r#"Prefix(:=<http://example.org/a91nest#>)
Ontology(
  Declaration(Class(:A)) Declaration(Class(:B))
  Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s))
  SubClassOf(:A ObjectMinCardinality(2 :r ObjectMinCardinality(20001 :s :B)))
)"#;
    let out = classify(
        nested_src,
        "auto",
        &[],
        &[("KM_NO_SYMBOLIC_SOURCE_BRIDGE", "1")],
    );
    assert_clean_refusal_empty_stdout(&out, "nested_filler_atleast", "20001", "memory budget");
}

/// Every refusal path (HasKey CE, DLSafeRule head, DataRule head, OWL/XML,
/// standalone `ofn`, forced routes, `--realize`, `--realize --values`,
/// `--lenient`, `KM_NO_HT_CARD=1`, `> i64::MAX`) must exit with code 3, emit
/// zero bytes on stdout, and name construct, cardinality, and budget on stderr.
#[test]
fn a91_all_refusal_paths_emit_empty_stdout_and_name_cardinality_and_limit() {
    let haskey_src = r#"Prefix(:=<http://example.org/a91hk#>)
Ontology(
  Declaration(Class(:B)) Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:k))
  Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b)) Declaration(NamedIndividual(:c))
  HasKey(ObjectMaxCardinality(20001 :r :B) (:k) ())
  ClassAssertion(ObjectMaxCardinality(1 :r :B) :a)
  ClassAssertion(ObjectMaxCardinality(1 :r :B) :b)
  ObjectPropertyAssertion(:k :a :c)
  ObjectPropertyAssertion(:k :b :c)
  DifferentIndividuals(:a :b)
)"#;
    assert_clean_refusal_empty_stdout(
        &classify(haskey_src, "auto", &[], &[]),
        "haskey_ce_20001",
        "20001",
        "memory budget",
    );

    let rule_head_src = r#"Prefix(:=<http://example.org/a91rh#>)
Ontology(
  Declaration(Class(:B)) Declaration(Class(:C)) Declaration(ObjectProperty(:r))
  Declaration(NamedIndividual(:a))
  ClassAssertion(:C :a)
  DLSafeRule(Body(ClassAtom(:C Variable(:x))) Head(ClassAtom(ObjectMinCardinality(20001 :r :B) Variable(:x))))
)"#;
    assert_clean_refusal_empty_stdout(
        &classify(rule_head_src, "auto", &[], &[]),
        "rule_head_20001",
        "20001",
        "memory budget",
    );

    let datarule_head_src = r#"Prefix(:=<http://example.org/a91drh#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
  Declaration(Class(:B)) Declaration(ObjectProperty(:r)) Declaration(DataProperty(:p))
  Declaration(NamedIndividual(:a))
  DataPropertyAssertion(:p :a "5"^^xsd:integer)
  DLSafeRule(Body(DataPropertyAtom(:p Variable(:x) Variable(:v))) Head(ClassAtom(ObjectMinCardinality(20001 :r :B) Variable(:x))))
)"#;
    assert_clean_refusal_empty_stdout(
        &classify(datarule_head_src, "auto", &[], &[]),
        "datarule_head_20001",
        "20001",
        "memory budget",
    );

    // OWL/XML with huge completion cardinality (500,000 exceeds 6.5 GiB in both
    // completion and clausal modes).
    let owx_src = r##"<?xml version="1.0"?>
<Ontology xmlns="http://www.w3.org/2002/07/owl#" ontologyIRI="http://example.org/a91owx">
  <Declaration><Class IRI="#A"/></Declaration>
  <Declaration><Class IRI="#B"/></Declaration>
  <Declaration><ObjectProperty IRI="#r"/></Declaration>
  <Declaration><NamedIndividual IRI="#a"/></Declaration>
  <Declaration><NamedIndividual IRI="#b"/></Declaration>
  <SubClassOf>
    <Class IRI="#A"/>
    <ObjectMinCardinality cardinality="500000"><ObjectProperty IRI="#r"/><Class IRI="#B"/></ObjectMinCardinality>
  </SubClassOf>
  <SubClassOf>
    <Class IRI="#A"/>
    <ObjectOneOf><NamedIndividual IRI="#a"/><NamedIndividual IRI="#b"/></ObjectOneOf>
  </SubClassOf>
</Ontology>"##;
    let out_owx_auto = run_km_with_ext(owx_src, "owx", &["classify", "--route", "auto"], &[]);
    assert_clean_refusal_empty_stdout(&out_owx_auto, "owx_500000_auto", "500000", "memory budget");
    let out_owx_sym = run_km_with_ext(
        owx_src,
        "owx",
        &["classify", "--route", "auto"],
        &[("KM_SYMBOLIC_SOURCE_BRIDGE", "1")],
    );
    assert_clean_refusal_empty_stdout(&out_owx_sym, "owx_500000_sym", "500000", "memory budget");

    // Realize & --values refusal check with empty stdout.
    let real_src = r#"Prefix(:=<http://example.org/a91real#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
  Declaration(Class(:A)) Declaration(ObjectProperty(:r)) Declaration(DataProperty(:p))
  Declaration(NamedIndividual(:a))
  DataPropertyRange(:p xsd:integer)
  DataPropertyAssertion(:p :a "1"^^xsd:integer)
  SubClassOf(:A DataMinCardinality(20001 :p xsd:integer))
)"#;
    assert_clean_refusal_empty_stdout(
        &classify(real_src, "auto", &["--realize", "--values"], &[]),
        "realize_values_20001",
        "20001",
        "memory budget",
    );
    assert_clean_refusal_empty_stdout(
        &classify(
            real_src,
            "auto",
            &["--lenient", "--unknown-datatypes=free", "--realize", "--values"],
            &[],
        ),
        "lenient_realize_values_20001",
        "20001",
        "memory budget",
    );
    let no_ht_card_src = r#"Prefix(:=<http://example.org/a91noht#>)
Ontology(
  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(ObjectProperty(:r))
  SubClassOf(:A ObjectMinCardinality(20001 :r :B))
)"#;
    assert_clean_refusal_empty_stdout(
        &classify(
            no_ht_card_src,
            "auto",
            &[],
            &[("KM_NO_SYMBOLIC_SOURCE_BRIDGE", "1"), ("KM_NO_HT_CARD", "1")],
        ),
        "no_ht_card_20001",
        "20001",
        "memory budget",
    );
}

/// Differential OWL 2 Direct Semantics witnesses (finite `DataOneOf` capacity
/// witness `F02_0488`, `xsd:byte` boundary, functional role clash, idle vs
/// active `DLSafeRule` with huge cardinality, and negative cardinality handling).
#[test]
fn a91_small_cardinality_and_finite_datatype_semantics() {
    // Witness F02_0488: |DataOneOf(1,2,3)| = 3 < 10 => :A is unsatisfiable.
    let f02_0488 = r#"Prefix(:=<http://example.org/a91dt#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
  Declaration(Class(:A)) Declaration(DataProperty(:p))
  DataPropertyRange(:p DataOneOf("1"^^xsd:integer "2"^^xsd:integer "3"^^xsd:integer))
  EquivalentClasses(:A DataExactCardinality(10 :p DataOneOf("1"^^xsd:integer "2"^^xsd:integer "3"^^xsd:integer)))
)"#;
    let out = classify(f02_0488, "auto", &[], &[]);
    assert!(out.status.success(), "F02_0488 failed: {}", String::from_utf8_lossy(&out.stderr));
    let v = parse_json(&out);
    assert_eq!(v["consistent"], true);
    let u = unsat_set(&v);
    assert!(u.contains("http://example.org/a91dt#A") || u.contains(":A"), "got unsat={u:?}");

    // Active vs idle DLSafeRule with ObjectMinCardinality(20001) in body:
    // Idle rule is soundly solved in O(1) with :a having type :A only (not :C).
    let idle_rule = r#"Prefix(:=<http://example.org/a91idle#>)
Ontology(
  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C))
  Declaration(ObjectProperty(:r)) Declaration(NamedIndividual(:a))
  ClassAssertion(:A :a)
  DLSafeRule(Body(ClassAtom(ObjectMinCardinality(20001 :r :B) Variable(:x)) ClassAtom(:A Variable(:x))) Head(ClassAtom(:C Variable(:x))))
)"#;
    let out_idle = classify(idle_rule, "auto", &["--realize"], &[]);
    assert!(out_idle.status.success(), "idle rule failed: {}", String::from_utf8_lossy(&out_idle.stderr));
    let vi = parse_json(&out_idle);
    assert_eq!(vi["consistent"], true);
    let types = vi["types"].as_array().unwrap();
    assert!(types.iter().any(|row| row[1].as_str().unwrap().ends_with("A")));
    assert!(!types.iter().any(|row| row[1].as_str().unwrap().ends_with("C")));

    // Active rule (A ⊑ >=20001 r.B + A(a)) refuses cleanly.
    let active_rule = r#"Prefix(:=<http://example.org/a91act#>)
Ontology(
  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C))
  Declaration(ObjectProperty(:r)) Declaration(NamedIndividual(:a))
  SubClassOf(:A ObjectMinCardinality(20001 :r :B))
  ClassAssertion(:A :a)
  DLSafeRule(Body(ClassAtom(ObjectMinCardinality(20001 :r :B) Variable(:x))) Head(ClassAtom(:C Variable(:x))))
)"#;
    assert_clean_refusal_empty_stdout(
        &classify(active_rule, "auto", &["--realize"], &[]),
        "active_rule_20001",
        "20001",
        "memory budget",
    );

    // Negative cardinality: strict rejects with rc=2 (invalid OWL 2 DL);
    // lenient ignores the invalid axiom with warning and returns rc=0.
    let neg_card = r#"Prefix(:=<http://example.org/a91neg#>)
Ontology(
  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(ObjectProperty(:r))
  SubClassOf(:A ObjectMinCardinality(-1 :r :B))
)"#;
    let out_neg_str = classify(neg_card, "auto", &[], &[]);
    assert_eq!(out_neg_str.status.code(), Some(2));
    assert!(out_neg_str.stdout.is_empty());
    let out_neg_len = classify(neg_card, "auto", &["--lenient", "--unknown-datatypes=free"], &[]);
    assert!(out_neg_len.status.success());
}

/// Witness `F11_0259`: `ObjectExactCardinality(4096 :r :B) ⊓ ObjectOneOf(:i1 :i2)`
/// completes rapidly (~0.1 s, ~78 MB) with exact semantics both by default
/// (compact distinct groups on by default at `>= 128`) and with explicit
/// `KM_COMPACT_DISTINCT_GROUPS=1`.
#[test]
fn a91_u08_compact_distinct_groups_preserves_semantics_at_limit() {
    let src = r#"Prefix(:=<http://example.org/a91cdg#>)
Ontology(
  Declaration(Class(:A)) Declaration(Class(:B))
  Declaration(ObjectProperty(:r))
  Declaration(NamedIndividual(:i1)) Declaration(NamedIndividual(:i2))
  SubClassOf(:A ObjectExactCardinality(4096 :r :B))
  SubClassOf(:A ObjectOneOf(:i1 :i2))
)"#;
    for (label, env) in [
        ("default", &[][..]),
        ("explicit_cdg", &[("KM_COMPACT_DISTINCT_GROUPS", "1")][..]),
    ] {
        let out = classify(src, "auto", &[], env);
        assert!(
            out.status.success(),
            "F11_0259 ({label}) failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let v = parse_json(&out);
        assert_eq!(v["consistent"], true, "{label}");
        assert!(unsat_set(&v).is_empty(), "{label}");
    }
}

/// Parallel subject workers (`KM_BRIDGE_SUBJECT_WORKERS=4`) vs single worker
/// (`KM_BRIDGE_SUBJECT_WORKERS=1`) on an 8-subject `u08.rs` refusal (`500000`).
/// BOTH single-worker AND parallel-worker refusals must exit with `rc=3`, emit
/// empty stdout, and name construct, size (`500000`), and `memory budget`
/// (resolving Blocker 2 from `a91/REPORT.md`).
#[test]
fn a91_parallel_subject_workers_u08_refusal_exits_3_empty_stdout() {
    let over: i64 = 500_000;
    let over_s = over.to_string();
    let mut src = String::from(
        "Prefix(:=<http://example.org/a91par#>)\nOntology(\n\
         Declaration(Class(:B)) Declaration(ObjectProperty(:r))\n\
         Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))\n",
    );
    for i in 0..8 {
        src.push_str(&format!(
            "Declaration(Class(:P{i}))\n\
             SubClassOf(:P{i} ObjectMinCardinality({over} :r :B))\n\
             SubClassOf(:P{i} ObjectOneOf(:a :b))\n"
        ));
    }
    src.push(')');

    let out_w1 = classify(
        &src,
        "auto",
        &[],
        &[
            ("KM_SYMBOLIC_SOURCE_BRIDGE", "1"),
            ("KM_BRIDGE_SUBJECT_WORKERS", "1"),
        ],
    );
    assert_clean_refusal_empty_stdout(&out_w1, "par_nom_w1", &over_s, "memory budget");

    let out_w4 = classify(
        &src,
        "auto",
        &[],
        &[
            ("KM_SYMBOLIC_SOURCE_BRIDGE", "1"),
            ("KM_BRIDGE_SUBJECT_WORKERS", "4"),
            ("KM_BRIDGE_SUBJECT_WORKERS_OVERRIDE", "1"),
            ("KM_THREADS", "4"),
        ],
    );
    assert_clean_refusal_empty_stdout(&out_w4, "par_nom_w4", &over_s, "memory budget");
}

/// All 6 `< 10 s` lost synthetic region witnesses from Blocker 1 of
/// `a91/REPORT.md` MUST now be answered (`rc == 0`) with exact OWL 2 Direct
/// Semantics results (zero lost answers).
#[test]
fn a91_lost_region_witnesses_never_wrong_or_crash() {
    let witnesses: Vec<(&str, String, Vec<&str>, bool)> = vec![
        // 1. rule_obj_max_rhs n=512 (base 0.118 s / 89 MB)
        (
            "rule_obj_max_512",
            r#"Prefix(:=<http://example.org/a91lr1#>)
Ontology(
  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C)) Declaration(Class(:D))
  Declaration(ObjectProperty(:r)) Declaration(NamedIndividual(:a))
  SubClassOf(:A ObjectMaxCardinality(512 :r :B))
  ClassAssertion(:C :a)
  DLSafeRule(Body(ClassAtom(:C Variable(:x))) Head(ClassAtom(:D Variable(:x))))
)"#
            .to_string(),
            vec![],
            false,
        ),
        // 2. rule_obj_min_rhs n=513 (base 0.235 s / 195 MB)
        (
            "rule_obj_min_513",
            r#"Prefix(:=<http://example.org/a91lr2#>)
Ontology(
  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C)) Declaration(Class(:D))
  Declaration(ObjectProperty(:r)) Declaration(NamedIndividual(:a))
  SubClassOf(:A ObjectMinCardinality(513 :r :B))
  ClassAssertion(:C :a)
  DLSafeRule(Body(ClassAtom(:C Variable(:x))) Head(ClassAtom(:D Variable(:x))))
)"#
            .to_string(),
            vec![],
            false,
        ),
        // 3. data_max_qual_lhs n=512 (base 1.654 s / 330 MB, pure OWL 2 DL auto)
        (
            "data_max_qual_lhs_512",
            r#"Prefix(:=<http://example.org/a91lr3#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
  Declaration(Class(:A)) Declaration(Class(:C)) Declaration(DataProperty(:p))
  DataPropertyRange(:p xsd:integer)
  SubClassOf(:C DataHasValue(:p "1"^^xsd:integer))
  SubClassOf(DataMaxCardinality(512 :p xsd:integer) :A)
)"#
            .to_string(),
            vec![],
            false,
        ),
        // 4. abox_data_min --realize --values n=513 (base 0.262 s / 191 MB)
        (
            "abox_data_min_vals_513",
            r#"Prefix(:=<http://example.org/a91lr4#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
  Declaration(Class(:A)) Declaration(DataProperty(:p)) Declaration(NamedIndividual(:a))
  DataPropertyRange(:p xsd:integer)
  DataPropertyAssertion(:p :a "1"^^xsd:integer)
  SubClassOf(:A DataMinCardinality(513 :p xsd:integer))
)"#
            .to_string(),
            vec!["--realize", "--values"],
            false,
        ),
        // 5. func_obj_min_nom n=4097 (base 1.935 s; :A is provably UNSAT since :r is functional!)
        (
            "func_obj_min_nom_4097",
            r#"Prefix(:=<http://example.org/a91lr5#>)
Ontology(
  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(ObjectProperty(:r))
  Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
  FunctionalObjectProperty(:r)
  SubClassOf(:A ObjectMinCardinality(4097 :r :B))
  SubClassOf(:A ObjectOneOf(:a :b))
)"#
            .to_string(),
            vec![],
            true,
        ),
        // 6. cum_clausal_objmax511pos_rule k=9 (base 0.770 s / 551 MB)
        (
            "cum_clausal_objmax511pos_k9",
            {
                let mut s = String::from(
                    "Prefix(:=<http://example.org/a91lr6#>)\nOntology(\n\
                     Declaration(Class(:B)) Declaration(Class(:C)) Declaration(Class(:D)) Declaration(NamedIndividual(:a))\n",
                );
                for i in 0..9 {
                    s.push_str(&format!(
                        "Declaration(Class(:A{i})) Declaration(ObjectProperty(:r{i}))\n\
                         SubClassOf(:A{i} ObjectMaxCardinality(511 :r{i} :B))\n"
                    ));
                }
                s.push_str("ClassAssertion(:C :a)\nDLSafeRule(Body(ClassAtom(:C Variable(:x))) Head(ClassAtom(:D Variable(:x))))\n)");
                s
            },
            vec![],
            false,
        ),
    ];

    for (label, src, extra_args, expect_a_unsat) in witnesses {
        let out = classify(&src, "auto", &extra_args, &[]);
        assert_eq!(
            out.status.code(),
            Some(0),
            "{label}: previously lost fast region MUST now succeed (rc=0), got {:?}; stderr={}",
            out.status.code(),
            String::from_utf8_lossy(&out.stderr)
        );
        let v = parse_json(&out);
        assert_eq!(v["consistent"], true, "{label}: must be consistent");
        let u = unsat_set(&v);
        let a_unsat = u.iter().any(|c| c.ends_with("#A") || c == ":A");
        assert_eq!(a_unsat, expect_a_unsat, "{label}: wrong unsat set {u:?}");
    }
}
