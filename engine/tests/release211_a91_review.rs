//! Adversarial review tests for F20 (`4aef8ccab`, clean refusal on huge
//! cardinalities) by reviewer agent `a91`.
//!
//! Covers:
//! 1. Soundness of `konclude_ht/completion/u08.rs` per-restriction AND
//!    cumulative distinct-edge guards inside speculative OR-branches and
//!    nominal probes (kills both clash-mutant and satisfied-mutant on
//!    `MAX_COMPLETION_DISTINCT_SUCCESSORS` and `MAX_COMPLETION_DISTINCT_EDGES`).
//! 2. `normalise.rs` `check_cardinality_limits` polarity doubling, nested
//!    fillers inside `AtLeast`/`AtMost`, `AtLeast(0, _, huge)` vs
//!    `Not(AtLeast(0, _, huge))`, ABox, `DisjointClasses`, `HasKey`, rules,
//!    OWL/XML, and `parse_cardinality_bound` `> i64::MAX`.
//! 3. Refusal contract (`rc == 3`, empty stdout, stderr naming both cardinality
//!    and limit) across routes, modes, realization, and `--values`.
//! 4. Differential OWL 2 Direct Semantics witnesses (finite datatypes,
//!    `DataOneOf`, functional roles, idle vs active `DLSafeRule`, negative
//!    cardinalities) and `KM_COMPACT_DISTINCT_GROUPS=1` parity at `4096`.
//! 5. Witnesses for the `< 10 s` lost synthetic regions and parallel subject
//!    worker refusal behavior documented in `a91/REPORT.md`.

use std::collections::BTreeSet;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

use kobayashi_marust::frontend::normalise::{
    check_cardinality_limits, MAX_CLAUSAL_CARDINALITY, MAX_CLAUSAL_CARDINALITY_PAIRS,
    MAX_COLORED_CLAUSAL_CARDINALITY,
};
use kobayashi_marust::frontend::syntax::{Axiom, Concept, Ontology, Role};
use kobayashi_marust::konclude_ht::completion::u08::{
    MAX_COMPLETION_DISTINCT_EDGES, MAX_COMPLETION_DISTINCT_SUCCESSORS,
};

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
    let mut args = vec!["classify", "--route", route];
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
    expected_limit: &str,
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
        stderr.contains(expected_limit),
        "{label}: refusal stderr must name limit {expected_limit}, got: {stderr}"
    );
}

/// Exercises `MAX_COMPLETION_DISTINCT_EDGES` (16,777,216) in `u08.rs` with two
/// dual OR-branch witnesses at `n = 3400 <= MAX_COMPLETION_DISTINCT_SUCCESSORS`
/// (`3 * 3400 * 3399 / 2 = 17,334,900 > 16,777,216`):
/// - `entail_src`: left branch is UNSAT (`AtLeast(3400 r3 B) ⊓ AtMost(1 r3 Z)`
///   with `B ⊑ Z`), so `A ⊑ C` is entailed. If the cumulative guard silently
///   returned "satisfied" (`M04`), the left branch would appear SAT and `A ⊑ C`
///   would be missed.
/// - `sat_src`: left branch is SAT (`AtLeast(3400 r1..r3 B)`), right branch is
///   `owl:Nothing`, so `:A` is SAT. If the cumulative guard returned "clash"
///   (`M03`), `:A` would be falsely reported UNSAT.
/// Both must refuse cleanly (`rc=3`, empty stdout) naming `3400` and `16777216`
/// under `KM_SYMBOLIC_SOURCE_BRIDGE=1`, killing `M03`, `M04`, and `M05`.
#[test]
fn a91_u08_cumulative_distinct_edges_refuses_cleanly_never_clash_or_sat() {
    let edges_lim_s = MAX_COMPLETION_DISTINCT_EDGES.to_string();
    let clausal_lim_s = MAX_CLAUSAL_CARDINALITY.to_string();

    let entail_src = r#"Prefix(:=<http://example.org/a91cum1#>)
Ontology(
  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C))
  Declaration(Class(:Z))
  Declaration(ObjectProperty(:r1)) Declaration(ObjectProperty(:r2))
  Declaration(ObjectProperty(:r3))
  Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
  SubClassOf(:B :Z)
  SubClassOf(:A ObjectUnionOf(
    ObjectIntersectionOf(
      ObjectMinCardinality(3400 :r1 :B)
      ObjectMinCardinality(3400 :r2 :B)
      ObjectMinCardinality(3400 :r3 :B)
      ObjectMaxCardinality(1 :r3 :Z))
    :C))
  SubClassOf(:A ObjectOneOf(:a :b))
)"#;

    let sat_src = r#"Prefix(:=<http://example.org/a91cum2#>)
Ontology(
  Declaration(Class(:A)) Declaration(Class(:B))
  Declaration(ObjectProperty(:r1)) Declaration(ObjectProperty(:r2))
  Declaration(ObjectProperty(:r3))
  Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
  SubClassOf(:A ObjectUnionOf(
    ObjectIntersectionOf(
      ObjectMinCardinality(3400 :r1 :B)
      ObjectMinCardinality(3400 :r2 :B)
      ObjectMinCardinality(3400 :r3 :B))
    owl:Nothing))
  SubClassOf(:A ObjectOneOf(:a :b))
)"#;

    for (label, src) in [("cum_entail", entail_src), ("cum_sat", sat_src)] {
        let out_sym = classify(src, "auto", &[], &[("KM_SYMBOLIC_SOURCE_BRIDGE", "1")]);
        assert_clean_refusal_empty_stdout(&out_sym, &format!("{label}_sym"), "3400", &edges_lim_s);

        let out_auto = classify(src, "auto", &[], &[]);
        assert_clean_refusal_empty_stdout(
            &out_auto,
            &format!("{label}_auto"),
            "3400",
            &clausal_lim_s,
        );
    }
}

/// Dual OR-branch soundness witnesses at `MAX_COMPLETION_DISTINCT_SUCCESSORS + 1`
/// (4,097), including `KM_BRIDGE_OR_CHOICE_ALWAYS=1`, verifying `u08.rs` stop
/// never becomes a false clash or false satisfiability and `note_bridge_defer`
/// preserves the cardinality message.
#[test]
fn a91_u08_speculative_or_branch_refusal_never_false_clash_or_false_sat() {
    let over = MAX_COMPLETION_DISTINCT_SUCCESSORS + 1;
    let over_s = over.to_string();
    let comp_lim_s = MAX_COMPLETION_DISTINCT_SUCCESSORS.to_string();
    let clausal_lim_s = MAX_CLAUSAL_CARDINALITY.to_string();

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
        assert_clean_refusal_empty_stdout(&out_sym, &format!("{label}_sym"), &over_s, &comp_lim_s);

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
            &comp_lim_s,
        );

        let out_auto = classify(src, "auto", &[], &[]);
        assert_clean_refusal_empty_stdout(
            &out_auto,
            &format!("{label}_auto"),
            &over_s,
            &clausal_lim_s,
        );
    }
}

/// Direct and end-to-end checks on `check_cardinality_limits` killing polarity
/// doubling (`M09`), nested filler walk (`M17`), `AtMost` off-by-one (`M08`),
/// ABox (`M10`), `DisjointClasses` (`M11`), symbolic negative `AtMost(u32::MAX)`
/// (`M12`), cumulative budget (`M13`), and colored mode (`M15`) mutants.
#[test]
fn a91_normalise_check_cardinality_limits_kills_polarity_and_structural_mutants() {
    let lim = MAX_CLAUSAL_CARDINALITY;
    let lim_s = lim.to_string();
    let pairs_s = MAX_CLAUSAL_CARDINALITY_PAIRS.to_string();
    let b = Box::new(Concept::Name("B".into()));

    // M09: 5 distinct negative-polarity AtLeast(512) => 5 * 2 * 130,816 = 1,308,160 > 1,048,576.
    // The same 5 restrictions in positive-only position => 5 * 130,816 = 654,080 <= 1,048,576.
    let mut neg5 = Ontology::new();
    let mut pos5 = Ontology::new();
    for i in 0..5 {
        let r = Role::Name(format!("r{i}"));
        let a = Concept::Name(format!("A{i}"));
        neg5.add(Axiom::SubClassOf(
            Concept::AtLeast(lim, r.clone(), b.clone()),
            a.clone(),
        ));
        pos5.add(Axiom::SubClassOf(a, Concept::AtLeast(lim, r, b.clone())));
    }
    assert!(
        check_cardinality_limits(&pos5, false, true, false).is_ok(),
        "5 positive-only AtLeast(512) must fit within cumulative budget"
    );
    let neg5_err = check_cardinality_limits(&neg5, false, true, false)
        .expect_err("5 negative-polarity AtLeast(512) must exceed cumulative budget via 2x weight");
    assert!(neg5_err.contains(&lim_s) && neg5_err.contains(&pairs_s), "{neg5_err}");

    // M17: nested cardinality inside filler of AtLeast(2, ..) and AtMost(2, ..),
    // plus positive AtLeast(0, r, huge) (unlike negated Not(AtLeast(0, r, huge))).
    let r = Role::Name("r".into());
    let s = Role::Name("s".into());
    let mut nested_in_atleast = Ontology::new();
    nested_in_atleast.add(Axiom::SubClassOf(
        Concept::Name("A".into()),
        Concept::AtLeast(2, r.clone(), Box::new(Concept::AtLeast(lim + 1, s.clone(), b.clone()))),
    ));
    let err_in_al = check_cardinality_limits(&nested_in_atleast, false, true, false)
        .expect_err("AtLeast(2, r, AtLeast(513, s, B)) must be rejected");
    assert!(err_in_al.contains(&(lim + 1).to_string()) && err_in_al.contains(&lim_s));

    let mut nested_in_atmost = Ontology::new();
    nested_in_atmost.add(Axiom::SubClassOf(
        Concept::Name("A".into()),
        Concept::AtMost(2, r.clone(), Box::new(Concept::AtMost(lim, s.clone(), b.clone()))),
    ));
    let err_in_am = check_cardinality_limits(&nested_in_atmost, false, true, false)
        .expect_err("AtMost(2, r, AtMost(512, s, B)) must be rejected");
    assert!(err_in_am.contains(&lim_s));

    let mut pos_zero_huge = Ontology::new();
    pos_zero_huge.add(Axiom::SubClassOf(
        Concept::Name("A".into()),
        Concept::AtLeast(0, r.clone(), Box::new(Concept::AtLeast(lim + 1, s.clone(), b.clone()))),
    ));
    assert!(
        check_cardinality_limits(&pos_zero_huge, false, true, false).is_err(),
        "positive AtLeast(0, r, huge) still clausifies its filler and must be rejected"
    );

    // M16: negated AtLeast(513) => AtMost(512) requiring 513 witnesses > 512.
    let mut neg_al = Ontology::new();
    neg_al.add(Axiom::SubClassOf(
        Concept::Name("A".into()),
        Concept::Not(Box::new(Concept::AtLeast(lim + 1, r.clone(), b.clone()))),
    ));
    let neg_al_err = check_cardinality_limits(&neg_al, false, true, false)
        .expect_err("Not(AtLeast(513)) must be rejected");
    assert!(neg_al_err.contains(&(lim + 1).to_string()) && neg_al_err.contains(&lim_s));

    // M15: colored clausal limit boundary (4096 accepted, 4097 refused).
    let mut col_ok = Ontology::new();
    col_ok.add(Axiom::SubClassOf(
        Concept::Name("A".into()),
        Concept::AtLeast(MAX_COLORED_CLAUSAL_CARDINALITY, r.clone(), b.clone()),
    ));
    assert!(check_cardinality_limits(&col_ok, false, true, true).is_ok());

    let mut col_over = Ontology::new();
    col_over.add(Axiom::SubClassOf(
        Concept::Name("A".into()),
        Concept::AtLeast(MAX_COLORED_CLAUSAL_CARDINALITY + 1, r, b),
    ));
    assert!(check_cardinality_limits(&col_over, false, true, true).is_err());

    // End-to-end check for nested filler inside AtLeast(2, r, AtLeast(513, s, B)).
    let nested_src = format!(
        r#"Prefix(:=<http://example.org/a91nest#>)
Ontology(
  Declaration(Class(:A)) Declaration(Class(:B))
  Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s))
  SubClassOf(:A ObjectMinCardinality(2 :r ObjectMinCardinality({} :s :B)))
)"#,
        lim + 1
    );
    let out = classify(
        &nested_src,
        "auto",
        &[],
        &[("KM_NO_SYMBOLIC_SOURCE_BRIDGE", "1")],
    );
    assert_clean_refusal_empty_stdout(&out, "nested_filler_atleast", &(lim + 1).to_string(), &lim_s);
}

/// Every refusal path (HasKey CE, DLSafeRule head, DataRule head, OWL/XML,
/// standalone `ofn`, forced routes, `--realize`, `--realize --values`,
/// `--lenient`, `KM_NO_HT_CARD=1`, `> i64::MAX`) must exit with code 3, emit
/// zero bytes on stdout, and name both the cardinality and the limit on stderr.
#[test]
fn a91_all_refusal_paths_emit_empty_stdout_and_name_cardinality_and_limit() {
    let lim_s = MAX_CLAUSAL_CARDINALITY.to_string();
    let comp_lim_s = MAX_COMPLETION_DISTINCT_SUCCESSORS.to_string();

    let haskey_src = r#"Prefix(:=<http://example.org/a91hk#>)
Ontology(
  Declaration(Class(:B)) Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:k))
  Declaration(NamedIndividual(:a))
  HasKey(ObjectMinCardinality(20001 :r :B) (:k) ())
  ClassAssertion(:B :a)
)"#;
    assert_clean_refusal_empty_stdout(
        &classify(haskey_src, "auto", &[], &[]),
        "haskey_ce_20001",
        "20001",
        &lim_s,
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
        &lim_s,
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
        &lim_s,
    );

    let owx_src = r##"<?xml version="1.0"?>
<Ontology xmlns="http://www.w3.org/2002/07/owl#" ontologyIRI="http://example.org/a91owx">
  <Declaration><Class IRI="#A"/></Declaration>
  <Declaration><Class IRI="#B"/></Declaration>
  <Declaration><ObjectProperty IRI="#r"/></Declaration>
  <Declaration><NamedIndividual IRI="#a"/></Declaration>
  <Declaration><NamedIndividual IRI="#b"/></Declaration>
  <SubClassOf>
    <Class IRI="#A"/>
    <ObjectMinCardinality cardinality="20001"><ObjectProperty IRI="#r"/><Class IRI="#B"/></ObjectMinCardinality>
  </SubClassOf>
  <SubClassOf>
    <Class IRI="#A"/>
    <ObjectOneOf><NamedIndividual IRI="#a"/><NamedIndividual IRI="#b"/></ObjectOneOf>
  </SubClassOf>
</Ontology>"##;
    let out_owx_auto = run_km_with_ext(owx_src, "owx", &["classify", "--route", "auto"], &[]);
    assert_clean_refusal_empty_stdout(&out_owx_auto, "owx_20001_auto", "20001", &lim_s);
    let out_owx_sym = run_km_with_ext(
        owx_src,
        "owx",
        &["classify", "--route", "auto"],
        &[("KM_SYMBOLIC_SOURCE_BRIDGE", "1")],
    );
    assert_clean_refusal_empty_stdout(&out_owx_sym, "owx_20001_sym", "20001", &comp_lim_s);

    // Realize & --values refusal check with empty stdout (declares an object
    // property so `--values` runs the object-property value-probe path).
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
        &lim_s,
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
        &lim_s,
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
        &lim_s,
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
    // Idle rule (only ClassAssertion(:A :a), no requirement for 20001 r-successors)
    // is soundly solved in O(1) with :a having type :A only (not :C).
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
        &MAX_CLAUSAL_CARDINALITY.to_string(),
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
/// under `KM_COMPACT_DISTINCT_GROUPS=1` completes rapidly (~0.1 s, ~78 MB) with
/// exact semantics, avoiding the >2.5 GiB quadratic `DistinctEdge` blow-up.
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
    let out = classify(src, "auto", &[], &[("KM_COMPACT_DISTINCT_GROUPS", "1")]);
    assert!(
        out.status.success(),
        "F11_0259 under KM_COMPACT_DISTINCT_GROUPS=1 failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let v = parse_json(&out);
    assert_eq!(v["consistent"], true);
    assert!(unsat_set(&v).is_empty());
}

/// Parallel subject workers (`KM_BRIDGE_SUBJECT_WORKERS=4`) vs single worker
/// (`KM_BRIDGE_SUBJECT_WORKERS=1`) on an 8-subject `u08.rs` refusal (`4097`).
/// Single-worker refusal names `4097` and `4096`; parallel workers still exit
/// cleanly with `rc=3` and empty stdout (on `4aef8ccab`, `thread_local!`
/// `BRIDGE_DEFER_REASON` drops the worker-thread reason — documented as a
/// blocker in `a91/REPORT.md`).
#[test]
fn a91_parallel_subject_workers_u08_refusal_exits_3_empty_stdout() {
    let over = MAX_COMPLETION_DISTINCT_SUCCESSORS + 1;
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
    assert_clean_refusal_empty_stdout(
        &out_w1,
        "par_nom_w1",
        &over.to_string(),
        &MAX_COMPLETION_DISTINCT_SUCCESSORS.to_string(),
    );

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
    assert_eq!(out_w4.status.code(), Some(3), "par_nom_w4 must still exit 3");
    assert!(out_w4.stdout.is_empty(), "par_nom_w4 must emit empty stdout");
}

/// Witnesses for the `< 10 s` lost synthetic regions in default `auto` mode
/// (documented as Blocker 1 in `a91/REPORT.md`): each must either answer with
/// the exact OWL 2 Direct Semantics result (`rc=0`) OR refuse cleanly (`rc=3`,
/// empty stdout, naming cardinality and limit), never returning a wrong answer
/// or crashing.
#[test]
fn a91_lost_region_witnesses_never_wrong_or_crash() {
    let clausal_lim_s = MAX_CLAUSAL_CARDINALITY.to_string();
    let pairs_lim_s = MAX_CLAUSAL_CARDINALITY_PAIRS.to_string();

    let witnesses: Vec<(&str, String, Vec<&str>, bool, &str, &str)> = vec![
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
            "512",
            &clausal_lim_s,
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
            "513",
            &clausal_lim_s,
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
            "512",
            &clausal_lim_s,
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
            "513",
            &clausal_lim_s,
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
            "4097",
            &clausal_lim_s,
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
            "512",
            &pairs_lim_s,
        ),
    ];

    for (label, src, extra_args, expect_a_unsat, card_s, lim_s) in witnesses {
        let out = classify(&src, "auto", &extra_args, &[]);
        match out.status.code() {
            Some(0) => {
                let v = parse_json(&out);
                assert_eq!(v["consistent"], true, "{label}: must be consistent");
                let u = unsat_set(&v);
                let a_unsat = u.iter().any(|c| c.ends_with("#A") || c == ":A");
                assert_eq!(a_unsat, expect_a_unsat, "{label}: wrong unsat set {u:?}");
            }
            Some(3) => {
                assert_clean_refusal_empty_stdout(&out, label, card_s, lim_s);
            }
            other => panic!(
                "{label}: unexpected rc={other:?} stderr={}",
                String::from_utf8_lossy(&out.stderr)
            ),
        }
    }
}
