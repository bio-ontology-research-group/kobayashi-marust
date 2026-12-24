//! Independent Round-2 Adversarial Review tests for agent a94's reworked BIPON
//! changes (`a1fa18d89..92bef07c6`, commits `98278d66c`, `f3b7a5b77`,
//! `5e82df258`, `1acc52f95`, `5fd8815e6`, `92bef07c6`), authored by agent a107.
//!
//! Covers:
//! - Survivors from the 26-mutant Round-2 mutation matrix (`N07`, `N10`, `N13`,
//!   `N14`, `N20`, `N21`, `N22`, `N23`, `N24`, `N25`, `N26`).
//! - Area 1: Native DL-safe rule execution (merging, DDB backtracking,
//!   recursion, NN-rule fresh nominals, anonymous probe roots, retained-base
//!   reuse, non-simple/inverse body roles, head clashes, free-variable binding).
//! - Area 2: Zero-TBox / RBox-only / ABox+rules parity across OWL 2 axiom kinds.
//! - Area 3: Retained-base `AtMost` deferral across all `KM_BRIDGE_FORK_DRAIN`
//!   values (`resume`, `konclude`, `off`, bogus), `KM_HT_ATMOST_REST=1`,
//!   multi-threading, and `1acc52f95` self-loop sibling witnesses.
//! - Area 4: `5fd8815e6` `is_data_name` guards (including `AtMost` and
//!   `Top <= Forall`) and `92bef07c6` base IEEE encoding / lazy CB fallback /
//!   above-512 KiB parity / two-pass float+double mixed range.

use std::collections::{BTreeSet, HashMap, HashSet};
use std::process::{Command, Output, Stdio};
use std::time::{Duration, Instant};

use kobayashi_marust::frontend::syntax::{Concept, Role};
use kobayashi_marust::json_io::SourceAxiomKind;

const OWL_THING_NAMES: &[&str] = &["http://www.w3.org/2002/07/owl#Thing", "owl:Thing"];
const OWL_NOTHING_NAMES: &[&str] = &["http://www.w3.org/2002/07/owl#Nothing", "owl:Nothing"];

const HDR: &str = "\
Prefix(:=<http://example.org/a107#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a107/test>
";

fn wrap(body: &str) -> String {
    format!("{HDR}{body}\n)\n")
}

fn is_top_or_bot(s: &str) -> bool {
    OWL_THING_NAMES.contains(&s) || OWL_NOTHING_NAMES.contains(&s)
}

fn short_name(iri: &str) -> String {
    let s = iri.trim().trim_start_matches('<').trim_end_matches('>');
    if let Some(rest) = s.strip_prefix("http://example.org/a107#") {
        format!(":{rest}")
    } else {
        s.to_string()
    }
}

fn run_km(name: &str, ofn: &str, extra_args: &[&str], extra_env: &[(&str, &str)]) -> Output {
    let dir = std::env::temp_dir().join(format!("km-rel212-a107-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("create test temp dir");
    let path = dir.join(format!("{name}.ofn"));
    std::fs::write(&path, ofn).expect("write test ontology");

    let mut cmd = Command::new(env!("CARGO_BIN_EXE_km"));
    for (key, _) in std::env::vars() {
        if key.starts_with("KM_") {
            cmd.env_remove(&key);
        }
    }
    cmd.arg("classify")
        .args(extra_args)
        .arg(&path)
        .env("KM_THREADS", "1")
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    if !extra_args.contains(&"--realize") {
        cmd.env("KM_JSON_GRAPH_EDGES", "1");
    }
    for &(k, v) in extra_env {
        cmd.env(k, v);
    }

    let mut child = cmd.spawn().expect("spawn km classify");
    let deadline = Instant::now() + Duration::from_secs(30);
    loop {
        match child.try_wait().expect("poll km classify") {
            Some(_) => break,
            None if Instant::now() >= deadline => {
                let _ = child.kill();
                let out = child.wait_with_output().expect("reap timed-out km");
                panic!(
                    "{name} timed out after 30s (env={extra_env:?}): stderr={}",
                    String::from_utf8_lossy(&out.stderr)
                );
            }
            None => std::thread::sleep(Duration::from_millis(10)),
        }
    }
    child.wait_with_output().expect("collect km output")
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct Signature {
    consistent: bool,
    unsat: BTreeSet<String>,
    subs_tc: BTreeSet<(String, String)>,
    dropped: u64,
}

fn parse_sig(name: &str, out: &Output) -> Signature {
    assert!(
        out.status.success(),
        "{name} failed (status={}): stderr={}",
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(
        !text.contains("urn:km:internal:") && !text.contains("__dt__") && !text.contains("__nom__"),
        "{name}: internal symbol leaked into JSON output: {text}"
    );
    let val: serde_json::Value =
        serde_json::from_str(&text).unwrap_or_else(|e| panic!("{name}: bad json ({e}): {text}"));
    let consistent = val["consistent"].as_bool().unwrap_or(true);
    let dropped = val["dropped"].as_u64().unwrap_or(0);
    if !consistent {
        return Signature {
            consistent: false,
            unsat: BTreeSet::new(),
            subs_tc: BTreeSet::new(),
            dropped,
        };
    }
    let unsat: BTreeSet<String> = val["unsatisfiable"]
        .as_array()
        .map(|arr| {
            arr.iter()
                .filter_map(|v| v.as_str())
                .filter(|s| !is_top_or_bot(s))
                .map(short_name)
                .collect()
        })
        .unwrap_or_default();

    let mut adj: HashMap<String, HashSet<String>> = HashMap::new();
    if let Some(obj) = val["subsumptions"].as_object() {
        for (a, bs) in obj {
            let sa = short_name(a);
            if is_top_or_bot(a) || unsat.contains(&sa) {
                continue;
            }
            if let Some(arr) = bs.as_array() {
                for b in arr.iter().filter_map(|v| v.as_str()) {
                    let sb = short_name(b);
                    if !is_top_or_bot(b) && sb != sa {
                        adj.entry(sa.clone()).or_default().insert(sb);
                    }
                }
            }
        }
    } else if let Some(arr) = val["subsumptions"].as_array() {
        for pair in arr {
            if let Some(p) = pair.as_array() {
                if p.len() == 2 {
                    if let (Some(a), Some(b)) = (p[0].as_str(), p[1].as_str()) {
                        let sa = short_name(a);
                        let sb = short_name(b);
                        if !is_top_or_bot(a) && !is_top_or_bot(b) && sa != sb && !unsat.contains(&sa)
                        {
                            adj.entry(sa).or_default().insert(sb);
                        }
                    }
                }
            }
        }
    }
    let mut subs_tc: BTreeSet<(String, String)> = BTreeSet::new();
    for a in adj.keys() {
        let mut seen = HashSet::new();
        let mut stack: Vec<String> = adj[a].iter().cloned().collect();
        while let Some(x) = stack.pop() {
            if x != *a && seen.insert(x.clone()) {
                subs_tc.insert((a.clone(), x.clone()));
                if let Some(nexts) = adj.get(&x) {
                    for y in nexts {
                        if !seen.contains(y) {
                            stack.push(y.clone());
                        }
                    }
                }
            }
        }
    }
    Signature {
        consistent,
        unsat,
        subs_tc,
        dropped,
    }
}

fn assert_native_matches_auto_and_slow(name: &str, ofn: &str, expect_consistent: bool) -> Signature {
    let auto_sig = parse_sig(&format!("{name}_auto"), &run_km(&format!("{name}_auto"), ofn, &[], &[]));
    let nat_sig = parse_sig(
        &format!("{name}_htb"),
        &run_km(&format!("{name}_htb"), ofn, &[], &[("KM_ROUTE", "ht_bridge")]),
    );
    let slow_sig = parse_sig(
        &format!("{name}_slow"),
        &run_km(
            &format!("{name}_slow"),
            ofn,
            &[],
            &[("KM_NO_NATIVE_BRIDGE_RULES", "1")],
        ),
    );
    assert_eq!(auto_sig.consistent, expect_consistent, "{name}: auto consistent mismatch");
    assert_eq!(nat_sig, auto_sig, "{name}: ht_bridge != auto");
    assert_eq!(slow_sig, auto_sig, "{name}: slow != auto");
    assert_eq!(nat_sig.dropped, 0, "{name}: dropped != 0");
    nat_sig
}

/// Kills `N07_bridge_drop_replay_guard_on_retained_reset`:
/// A consistent native-rule ontology with a nondeterministic ABox branch and
/// multiple named classes whose classification probes restore the retained
/// consistency base (`replay_snapshot = None`). Under debug-assertions, dropping
/// `!bridged.has_native_rules()` in `reset_classification_algorithm_on_retained_base`
/// installs phantom backend replay entries and immediately trips the debug_assert.
#[test]
fn a107_n07_native_rules_retained_base_classification_keeps_replay_empty() {
    let ofn = wrap(
        r#"
  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C))
  Declaration(Class(:D)) Declaration(Class(:E)) Declaration(Class(:F))
  Declaration(Class(:P1)) Declaration(Class(:P2)) Declaration(Class(:P3))
  Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s))
  Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
  Declaration(NamedIndividual(:c))

  SubClassOf(:A ObjectUnionOf(:B :C))
  SubClassOf(:B ObjectSomeValuesFrom(:r :D))
  SubClassOf(:C ObjectSomeValuesFrom(:r :E))
  SubClassOf(:D :F)
  SubClassOf(:E :F)
  SubClassOf(:P1 ObjectIntersectionOf(:A ObjectAllValuesFrom(:r :D)))
  SubClassOf(:P2 ObjectIntersectionOf(:A ObjectAllValuesFrom(:r :E)))
  SubClassOf(:P3 ObjectSomeValuesFrom(:s ObjectOneOf(:a)))
  SubClassOf(ObjectSomeValuesFrom(:s :F) :P2)

  ClassAssertion(:A :a)
  ObjectPropertyAssertion(:r :a :b)
  ObjectPropertyAssertion(:s :b :c)
  DLSafeRule(Body(ObjectPropertyAtom(:r Variable(:x) Variable(:y)) ClassAtom(:A Variable(:x)))
             Head(ClassAtom(:F Variable(:y))))
"#,
    );
    for drain in ["resume", "konclude", "off"] {
        let sig = parse_sig(
            &format!("n07_{drain}"),
            &run_km(
                &format!("n07_{drain}"),
                &ofn,
                &[],
                &[
                    ("KM_ROUTE", "ht_bridge"),
                    ("KM_BRIDGE_FORK_DRAIN", drain),
                    ("KM_BRIDGE_NO_LEAF_REUSE", "1"),
                ],
            ),
        );
        let auto = parse_sig("n07_auto", &run_km("n07_auto", &ofn, &[], &[]));
        assert!(sig.consistent);
        assert_eq!(sig, auto, "drain={drain} mismatch vs auto");
    }
}

/// Kills `N10_nr_install_edge_skip_target_requeue`:
/// Rule fires `r(:a, :b)` with `source != target` (`:a != :b`) where the
/// contradiction lives on the TARGET `:b` via an inverse cardinality /
/// universal / existential constraint after `:b` has already been processed
/// and dequeued in the base graph.
#[test]
fn a107_n10_native_rule_role_head_requeues_target_endpoint() {
    // Case A: target `:b` has `<= 1 inv(r).Thing`, already satisfied by one
    // edge `r(:a1, :b)`; rule adds second distinct edge `r(:a2, :b)` while `:b`
    // is otherwise quiescent, forcing a clash on `:b`.
    let ofn_card = wrap(
        r#"
  Declaration(Class(:Trig)) Declaration(Class(:Guard))
  Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:invr))
  InverseObjectProperties(:r :invr)
  Declaration(NamedIndividual(:a1)) Declaration(NamedIndividual(:a2))
  Declaration(NamedIndividual(:b))

  SubClassOf(:Guard ObjectMaxCardinality(1 :invr owl:Thing))
  ClassAssertion(:Guard :b)
  ObjectPropertyAssertion(:r :a1 :b)
  DifferentIndividuals(:a1 :a2)
  ClassAssertion(:Trig :a2)
  DLSafeRule(Body(ClassAtom(:Trig Variable(:x))) Head(ObjectPropertyAtom(:r Variable(:x) :b)))
"#,
    );
    assert_native_matches_auto_and_slow("n10_card", &ofn_card, false);

    // Case B: target `:b` is in a retained base and receives an incoming
    // rule-derived edge `r(:a, :b)` during a classification probe on `:Probe`,
    // triggering an existential-on-inverse clash on `:b`.
    let ofn_probe = wrap(
        r#"
  Declaration(Class(:Probe)) Declaration(Class(:Trig)) Declaration(Class(:Bad))
  Declaration(Class(:D1)) Declaration(Class(:D2))
  Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:invr))
  InverseObjectProperties(:r :invr)
  Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))

  SubClassOf(:D1 ObjectUnionOf(:D2 ObjectComplementOf(:D2)))
  SubClassOf(:Probe ObjectIntersectionOf(ObjectOneOf(:a) :Trig))
  SubClassOf(ObjectSomeValuesFrom(:invr :Trig) :Bad)
  ClassAssertion(:D1 :a)
  ClassAssertion(ObjectComplementOf(:Bad) :b)
  DLSafeRule(Body(ClassAtom(:Trig Variable(:x))) Head(ObjectPropertyAtom(:r Variable(:x) :b)))
"#,
    );
    let sig = assert_native_matches_auto_and_slow("n10_probe", &ofn_probe, true);
    assert!(
        sig.unsat.contains(":Probe"),
        ":Probe must be unsatisfiable via target requeue on :b: {sig:?}"
    );

    // Case C: target `:b` carries an inverse-role universal `∀invr.¬A` and
    // `:a` carries `:A`; `:b` has zero other pending work when rule adds `r(:a, :b)`.
    let ofn_inv_all = wrap(
        r#"
  Declaration(Class(:A)) Declaration(Class(:Trig)) Declaration(Class(:Holder))
  Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:invr))
  InverseObjectProperties(:r :invr)
  Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))

  SubClassOf(:Holder ObjectAllValuesFrom(:invr ObjectComplementOf(:A)))
  ClassAssertion(:A :a)
  ClassAssertion(:Trig :a)
  ClassAssertion(:Holder :b)
  DLSafeRule(Body(ClassAtom(:Trig Variable(:x))) Head(ObjectPropertyAtom(:r Variable(:x) :b)))
"#,
    );
    assert_native_matches_auto_and_slow("n10_inv_all", &ofn_inv_all, false);

    // Case D: target `:b` is blocked/retested via inverse `ObjectMinCardinality`
    // and `ObjectExactCardinality(0 :invr :A)` with backend-replay quiescent `:b`.
    let ofn_zero = wrap(
        r#"
  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C))
  Declaration(ObjectProperty(:r))
  Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))

  SubClassOf(:B ObjectMaxCardinality(0 ObjectInverseOf(:r) :A))
  ClassAssertion(:A :a)
  ClassAssertion(:B :b)
  DLSafeRule(Body(ClassAtom(:A Variable(:x)) ClassAtom(:B Variable(:y)))
             Head(ObjectPropertyAtom(:r Variable(:x) Variable(:y))))
"#,
    );
    assert_native_matches_auto_and_slow("n10_zero", &ofn_zero, false);
}

/// Kills `N13_ieee_drop_is_data_name_atmost` and
/// `N14_ieee_drop_is_data_name_top_forall_split` (5fd8815e6):
/// Object-property `ObjectMaxCardinality` whose nested float expression folds
/// to `Bottom` must NOT be routed through `data_at_most` (which collapses it to
/// `Concept::Top`), and object-property `Top <= Forall(r, And(A, B))` /
/// `Top <= Forall(r, Not(Exists(dp, empty_float)))` must NOT be routed through
/// the data-role range-split arm (`data_all`).
#[test]
fn a107_n13_n14_ieee_thresholds_preserves_object_atmost_and_top_forall() {
    let ofn = wrap(
        r#"
  Declaration(Class(:S1)) Declaration(Class(:S2))
  Declaration(Class(:A)) Declaration(Class(:B))
  Declaration(Class(:ObjAtMostEmpty))
  Declaration(ObjectProperty(:obj_r))
  Declaration(ObjectProperty(:obj_r2))
  Declaration(ObjectProperty(:obj_r3))
  Declaration(DataProperty(:dp))
  FunctionalDataProperty(:dp)

  SubClassOf(:S1 DataSomeValuesFrom(:dp DatatypeRestriction(xsd:float xsd:minInclusive "1.0"^^xsd:float xsd:maxInclusive "2.0"^^xsd:float)))
  SubClassOf(:S2 DataSomeValuesFrom(:dp DatatypeRestriction(xsd:float xsd:minInclusive "3.0"^^xsd:float xsd:maxInclusive "4.0"^^xsd:float)))

  SubClassOf(:ObjAtMostEmpty
    ObjectMaxCardinality(1 :obj_r
      ObjectIntersectionOf(
        DataSomeValuesFrom(:dp DatatypeRestriction(xsd:float xsd:minInclusive "1.0"^^xsd:float xsd:maxInclusive "2.0"^^xsd:float))
        DataSomeValuesFrom(:dp DatatypeRestriction(xsd:float xsd:minInclusive "3.0"^^xsd:float xsd:maxInclusive "4.0"^^xsd:float))
      )))

  SubClassOf(owl:Thing
    ObjectAllValuesFrom(:obj_r2
      ObjectComplementOf(
        ObjectIntersectionOf(
          DataSomeValuesFrom(:dp DatatypeRestriction(xsd:float xsd:minInclusive "1.0"^^xsd:float xsd:maxInclusive "2.0"^^xsd:float))
          DataSomeValuesFrom(:dp DatatypeRestriction(xsd:float xsd:minInclusive "3.0"^^xsd:float xsd:maxInclusive "4.0"^^xsd:float))
        ))))

  SubClassOf(owl:Thing
    ObjectAllValuesFrom(:obj_r3 ObjectIntersectionOf(:A :B)))
"#,
    );

    let dir = std::env::temp_dir().join(format!("km-rel212-a107-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("create test temp dir");
    let path = dir.join("n13_n14_ieee.ofn");
    let meta_path = dir.join("n13_n14_ieee.meta.json");
    std::fs::write(&path, &ofn).expect("write n13_n14 ontology");

    let mut cmd = Command::new(env!("CARGO_BIN_EXE_km"));
    for (key, _) in std::env::vars() {
        if key.starts_with("KM_") {
            cmd.env_remove(&key);
        }
    }
    let out = cmd
        .arg("ofn")
        .arg(&path)
        .arg("--meta")
        .arg(&meta_path)
        .env("KM_TRIGGER_ABSORB", "1")
        .env("KM_FORCE_IEEE_THRESHOLDS", "1")
        .stdin(Stdio::null())
        .output()
        .expect("run km ofn");
    assert!(
        out.status.success(),
        "km ofn failed: stderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
    let meta_json: serde_json::Value =
        serde_json::from_slice(&std::fs::read(&meta_path).expect("read meta")).expect("parse meta");
    assert!(
        meta_json["ieee_thresholds_intervals"].as_u64().unwrap_or(0) >= 2,
        "expected ieee_thresholds to activate, meta={meta_json}"
    );
    let jinput: kobayashi_marust::json_io::JInput =
        serde_json::from_slice(&out.stdout).expect("parse JInput from km ofn");

    // N13 check: ObjAtMostEmpty <= AtMost(1, obj_r, Bottom) must be preserved as
    // an AtMost concept in source_axioms (not folded to Top by data_at_most).
    let has_obj_atmost = jinput.source_axioms.iter().any(|ax| {
        ax.kind == SourceAxiomKind::SubClass
            && matches!(&ax.left, Concept::Name(n) if n.ends_with("ObjAtMostEmpty"))
            && matches!(
                &ax.right,
                Concept::AtMost(1, Role::Name(r), _) if r.ends_with("obj_r")
            )
    });
    assert!(
        has_obj_atmost,
        "N13: ObjectMaxCardinality over nested empty float expression must stay Concept::AtMost, not fold via data_at_most: {:?}",
        jinput.source_axioms
    );

    // N14 check 1: `Top <= Forall(obj_r2, Top)` must NOT be dropped by `data_all`.
    let has_obj_r2_top_forall = jinput.source_axioms.iter().any(|ax| {
        ax.kind == SourceAxiomKind::SubClass
            && ax.left == Concept::Top
            && matches!(
                &ax.right,
                Concept::Forall(Role::Name(r), inner) if r.ends_with("obj_r2") && **inner == Concept::Top
            )
    });
    assert!(
        has_obj_r2_top_forall,
        "N14: Top <= Forall(obj_r2, ...) must not be dropped by data_all: {:?}",
        jinput.source_axioms
    );

    // N14 check 2: `Top <= Forall(obj_r3, And(A, B))` must remain ONE axiom with
    // `Concept::And`, not be split into two data range axioms.
    let has_obj_r3_unsplit = jinput.source_axioms.iter().any(|ax| {
        ax.kind == SourceAxiomKind::SubClass
            && ax.left == Concept::Top
            && matches!(
                &ax.right,
                Concept::Forall(Role::Name(r), inner) if r.ends_with("obj_r3") && matches!(**inner, Concept::And(_))
            )
    });
    assert!(
        has_obj_r3_unsplit,
        "N14: Top <= Forall(obj_r3, And(A, B)) must stay unsplit (not routed through data_all range-split): {:?}",
        jinput.source_axioms
    );
}

/// Kills `N20_nr_eval_drop_same_atom_u_eq_v_check`:
/// When BOTH terms of `SameIndividualAtom(left, right)` are already resolved
/// (`(Some(u), Some(v))`) to DISTINCT individuals `:a != :b` (either via two
/// constants `:a, :b` or two already-bound variables), the rule must NOT fire.
#[test]
fn a107_n20_native_rule_same_atom_rejects_distinct_bound_vars() {
    let ofn_vars = wrap(
        r#"
  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:Bad))
  Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
  ClassAssertion(:A :a)
  ClassAssertion(:B :b)
  DifferentIndividuals(:a :b)
  ClassAssertion(ObjectComplementOf(:Bad) :a)
  DLSafeRule(Body(ClassAtom(:A Variable(:x)) ClassAtom(:B Variable(:y)) SameIndividualAtom(Variable(:x) Variable(:y)))
             Head(ClassAtom(:Bad Variable(:x))))
"#,
    );
    assert_native_matches_auto_and_slow("n20_same_distinct_vars", &ofn_vars, true);

    // Two explicit distinct constants force the `(Some(u), Some(v))` branch
    // directly (cost 0 in selectivity ordering).
    let ofn_consts = wrap(
        r#"
  Declaration(Class(:A)) Declaration(Class(:Bad))
  Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
  ClassAssertion(:A :a)
  DifferentIndividuals(:a :b)
  ClassAssertion(ObjectComplementOf(:Bad) :a)
  DLSafeRule(Body(ClassAtom(:A Variable(:x)) SameIndividualAtom(:a :b))
             Head(ClassAtom(:Bad Variable(:x))))
"#,
    );
    assert_native_matches_auto_and_slow("n20_same_distinct_consts", &ofn_consts, true);
}

/// Kills `N21_nr_eval_drop_diff_atom_u_eq_v_reject`:
/// When `x` and `y` both range over `{:a, :b}` and `:a != :b` is entailed
/// indirectly (via `:C(:a)` and `¬:C(:b)`, WITHOUT explicit
/// `DifferentIndividuals`), evaluating `Diff(?x, ?y)` on `(?x=:a, ?y=:a)` MUST
/// reject `u == v`; otherwise `first_undecided_diff` is poisoned with `(a, a)`,
/// blocking the real `{b} ⊔ ¬{b}` branch on `(a, b)` and falsely reporting
/// consistency!
#[test]
fn a107_n21_native_rule_diff_atom_rejects_self_pair_without_poisoning_branch() {
    let ofn = wrap(
        r#"
  Declaration(Class(:A)) Declaration(Class(:C)) Declaration(Class(:Bad))
  Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
  ClassAssertion(:A :a)
  ClassAssertion(:A :b)
  ClassAssertion(:C :a)
  ClassAssertion(ObjectComplementOf(:C) :b)
  ClassAssertion(ObjectComplementOf(:Bad) :a)
  ClassAssertion(ObjectComplementOf(:Bad) :b)
  DLSafeRule(Body(ClassAtom(:A Variable(:x)) ClassAtom(:A Variable(:y)) DifferentIndividualsAtom(Variable(:x) Variable(:y)))
             Head(ClassAtom(:Bad Variable(:x))))
"#,
    );
    assert_native_matches_auto_and_slow("n21_diff_self_poison", &ofn, false);
}

/// Kills `N22_nr_eval_role_fwd_ignore_bindable_dl_safety`:
/// When joining `ObjectPropertyAtom(:r, ?x, ?y)` forward from bound `?x = :a`
/// to an edge `r(:a, _:b0)` whose target `_:b0` is an ANONYMOUS individual
/// present in `live_set` (referenced as a constant in another rule), `?y` MUST
/// NOT bind to `_:b0` (DL-safety binds variables only to named individuals).
#[test]
fn a107_n22_native_rule_role_fwd_enforces_bindable_dl_safety_on_anon_target() {
    let ofn = wrap(
        r#"
  Declaration(Class(:A)) Declaration(Class(:Bad)) Declaration(Class(:Never))
  Declaration(ObjectProperty(:r))
  Declaration(NamedIndividual(:a))
  ClassAssertion(:A :a)
  ObjectPropertyAssertion(:r :a _:b0)
  ClassAssertion(ObjectComplementOf(:Bad) _:b0)
  DLSafeRule(Body(ClassAtom(:Never _:b0)) Head(ClassAtom(:Never _:b0)))
  DLSafeRule(Body(ClassAtom(:A Variable(:x)) ObjectPropertyAtom(:r Variable(:x) Variable(:y)))
             Head(ClassAtom(:Bad Variable(:y))))
"#,
    );
    let sig = parse_sig(
        "n22_htb",
        &run_km("n22_htb", &ofn, &[], &[("KM_ROUTE", "ht_bridge")]),
    );
    assert!(
        sig.consistent,
        "N22: variable ?y in role_fwd join must NOT bind to anonymous individual _:b0"
    );
}

/// Kills `N23_u08_defer_atmost_rest_choose_drops_descriptor` and
/// `N24_u08_defer_atmost_rest_merge_drops_descriptor`:
/// Under `KM_HT_ATMOST_REST=1` and ALL `KM_BRIDGE_FORK_DRAIN` modes (`resume`,
/// `konclude`, `off`), deferred `AtMost` choose-branching (complex qualifier
/// `ObjectIntersectionOf(:P :Q)`) and deferred `AtMost` merge-branching inside
/// the retained-base drain must NEVER drop the `AtMost` descriptor on
/// subsequent class probes.
#[test]
fn a107_n23_n24_atmost_rest_drain_preserves_deferred_choose_and_merge() {
    // N23: First fork is an OR on :a so consistency retains a base and runs
    // the drain. During the drain, :b deterministically acquires a complex
    // qualified `<= 1 r.(P ⊓ Q)` with 2 r-successors `:s1, :s2` neither carrying
    // `P ⊓ Q` nor `¬(P ⊓ Q)`, hitting `u08.rs:4416` (`ht_atmost_qualify_merge_rest`
    // choose branch). A probe `:Probe` forces `P ⊓ Q` on both `:s1, :s2` while
    // `DifferentIndividuals(:s1 :s2)` makes `:Probe` UNSAT iff the deferred
    // `AtMost` was NOT lost!
    let ofn_n23 = wrap(
        r#"
  Declaration(Class(:Start)) Declaration(Class(:U1)) Declaration(Class(:U2))
  Declaration(Class(:Cap)) Declaration(Class(:P)) Declaration(Class(:Q))
  Declaration(Class(:Probe)) Declaration(Class(:H))
  Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:t))
  Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
  Declaration(NamedIndividual(:s1)) Declaration(NamedIndividual(:s2))

  SubClassOf(:Start ObjectUnionOf(:U1 :U2))
  SubClassOf(:Cap ObjectMaxCardinality(1 :r ObjectIntersectionOf(:P :Q)))
  SubClassOf(:Probe ObjectIntersectionOf(:H ObjectAllValuesFrom(:t ObjectIntersectionOf(:P :Q))))
  SubClassOf(:H ObjectOneOf(:b))

  ClassAssertion(:Start :a)
  ClassAssertion(:Cap :b)
  ObjectPropertyAssertion(:r :b :s1)
  ObjectPropertyAssertion(:r :b :s2)
  ObjectPropertyAssertion(:t :b :s1)
  ObjectPropertyAssertion(:t :b :s2)
  DifferentIndividuals(:s1 :s2)
  ClassAssertion(:P :s1)
  ClassAssertion(:P :s2)
"#,
    );

    // N24: First fork is an OR on :a; during drain, :b acquires `<= 2 r.Thing`
    // with 3 r-successors `:s1, :s2, :s3` (`s1 != s2`), hitting `u08.rs:4560`
    // (`ht_atmost_qualify_merge_rest` merge branch). A probe `:Probe` forces
    // `:s3` to be distinct from both `:s1` and `:s2` (via `:K` vs `¬:K` and
    // `:L` vs `¬:L`), making `:Probe` UNSAT iff the deferred `AtMost` merge
    // constraint was NOT lost!
    let ofn_n24 = wrap(
        r#"
  Declaration(Class(:Start)) Declaration(Class(:U1)) Declaration(Class(:U2))
  Declaration(Class(:Cap)) Declaration(Class(:K)) Declaration(Class(:L))
  Declaration(Class(:Probe))
  Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:t1))
  Declaration(ObjectProperty(:t2)) Declaration(ObjectProperty(:t3))
  Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
  Declaration(NamedIndividual(:s1)) Declaration(NamedIndividual(:s2))
  Declaration(NamedIndividual(:s3))

  SubClassOf(:Start ObjectUnionOf(:U1 :U2))
  SubClassOf(:Cap ObjectMaxCardinality(2 :r owl:Thing))
  SubClassOf(:Probe ObjectIntersectionOf(
    ObjectOneOf(:b)
    ObjectAllValuesFrom(:t1 :K)
    ObjectAllValuesFrom(:t2 ObjectComplementOf(:K))
    ObjectAllValuesFrom(:t3 ObjectIntersectionOf(:L ObjectComplementOf(:K)))
  ))

  ClassAssertion(:Start :a)
  ClassAssertion(:Cap :b)
  ObjectPropertyAssertion(:r :b :s1)
  ObjectPropertyAssertion(:r :b :s2)
  ObjectPropertyAssertion(:r :b :s3)
  ObjectPropertyAssertion(:t1 :b :s1)
  ObjectPropertyAssertion(:t2 :b :s2)
  ObjectPropertyAssertion(:t3 :b :s3)
  ClassAssertion(ObjectComplementOf(:L) :s2)
  DifferentIndividuals(:s1 :s2)
"#,
    );

    for (label, ofn) in [("n23_choose", &ofn_n23), ("n24_merge", &ofn_n24)] {
        let ref_sig = parse_sig(
            &format!("{label}_ref"),
            &run_km(&format!("{label}_ref"), ofn, &[], &[("KM_BRIDGE_FORK_DRAIN", "off")]),
        );
        assert!(ref_sig.consistent, "{label}: expected consistent ontology");
        assert!(
            ref_sig.unsat.contains(":Probe"),
            "{label}: :Probe must be unsatisfiable in reference: {ref_sig:?}"
        );
        for drain in ["resume", "konclude", "off", "unknown_mode_xyz"] {
            for threads in ["1", "2"] {
                let tag = format!("{label}_{drain}_t{threads}");
                let sig = parse_sig(
                    &tag,
                    &run_km(
                        &tag,
                        ofn,
                        &[],
                        &[
                            ("KM_ROUTE", "ht_bridge"),
                            ("KM_HT_ATMOST_REST", "1"),
                            ("KM_BRIDGE_FORK_DRAIN", drain),
                            ("KM_THREADS", threads),
                        ],
                    ),
                );
                assert_eq!(
                    sig, ref_sig,
                    "{label}: drain={drain} threads={threads} with KM_HT_ATMOST_REST=1 lost deferred AtMost"
                );
            }
        }
    }
}

/// Kills `N25_nr_eval_drop_free_var_bind_dep`:
/// A DL-safe rule with a head-only (free) variable `?y`:
///   `Trig(:a) -> Mark(?y)`
/// When named individual `:b` merges into anonymous individual `_:b0` ONLY on
/// branch 0 of a disjunction (`Branch0 ⊔ Branch1`) while `_:b0` carries
/// `¬Mark(_:b0)` and `Branch1` is a valid model (no merge, `:a` and `:b` allow
/// `Mark`), the free-variable binding `?y = _:b0` MUST include `:b`'s merge
/// dependency `u_tp` so DDB backtracks to `Branch1` instead of blaming level 0
/// and falsely declaring the ontology inconsistent.
#[test]
fn a107_n25_native_rule_free_var_carries_merge_bind_dependency() {
    // Place _:b0 ahead of named individuals (and assert a small class on it so
    // it receives the earliest nominal id) so merging :b with _:b0 on branch 0
    // keeps _:b0 as representative with non-empty merge_tp = branch 0.
    let ofn = wrap(
        r#"
  Declaration(Class(:Trig)) Declaration(Class(:Mark))
  Declaration(Class(:Choice)) Declaration(Class(:Good)) Declaration(Class(:AnonFirst))
  Declaration(ObjectProperty(:f))
  FunctionalObjectProperty(:f)
  Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))

  SubClassOf(:Choice ObjectUnionOf(ObjectSomeValuesFrom(:f ObjectOneOf(:b)) :Good))
  ClassAssertion(:AnonFirst _:b0)
  ClassAssertion(ObjectComplementOf(:Mark) _:b0)
  ObjectPropertyAssertion(:f :a _:b0)
  ClassAssertion(:Trig :a)
  ClassAssertion(:Choice :a)
  DLSafeRule(Body(ClassAtom(:Trig Variable(:x))) Head(ClassAtom(:Mark Variable(:y))))
"#,
    );
    assert_native_matches_auto_and_slow("n25_free_var_ddb", &ofn, true);

    // Also test reverse merge direction (named :z declared last merges into _:a0).
    let ofn_rev = wrap(
        r#"
  Declaration(Class(:Trig)) Declaration(Class(:Mark))
  Declaration(Class(:Choice)) Declaration(Class(:Good))
  Declaration(ObjectProperty(:f))
  FunctionalObjectProperty(:f)
  Declaration(NamedIndividual(:z0)) Declaration(NamedIndividual(:z1))

  SubClassOf(:Choice ObjectUnionOf(ObjectOneOf(:z1) :Good))
  ClassAssertion(ObjectComplementOf(:Mark) _:a0)
  ClassAssertion(:Choice _:a0)
  ClassAssertion(:Trig :z0)
  DLSafeRule(Body(ClassAtom(:Trig Variable(:x))) Head(ClassAtom(:Mark Variable(:y))))
"#,
    );
    assert_native_matches_auto_and_slow("n25_free_var_ddb_rev", &ofn_rev, true);
}

/// Verifies that ObjectProperty/DataProperty punning in a DL-safe rule head is
/// rejected in strict OWL 2 DL mode before reaching `cb_to_ht` (showing `N26`
/// is a defense-in-depth guard at the CLI boundary), and that
/// `owl:bottomObjectProperty` in a rule head is handled soundly across routes.
#[test]
fn a107_n26_punning_and_builtin_role_in_native_rule_head() {
    let ofn_pun = wrap(
        r#"
  Declaration(Class(:A))
  Declaration(ObjectProperty(:p))
  Declaration(DataProperty(:p))
  Declaration(NamedIndividual(:a))
  ClassAssertion(:A :a)
  DataPropertyAssertion(:p :a "1"^^xsd:integer)
  DLSafeRule(Body(ClassAtom(:A Variable(:x))) Head(ObjectPropertyAtom(:p Variable(:x) Variable(:x))))
"#,
    );
    let strict_out = run_km("n26_strict", &ofn_pun, &[], &[("KM_ROUTE", "ht_bridge")]);
    assert!(
        !strict_out.status.success(),
        "strict mode must reject ObjectProperty/DataProperty punning"
    );

    let ofn_bot = wrap(
        r#"
  Declaration(Class(:A))
  Declaration(NamedIndividual(:a))
  ClassAssertion(:A :a)
  DLSafeRule(Body(ClassAtom(:A Variable(:x))) Head(ObjectPropertyAtom(owl:bottomObjectProperty Variable(:x) Variable(:x))))
"#,
    );
    assert_native_matches_auto_and_slow("n26_bot_head", &ofn_bot, false);
}

/// Area 3 (`1acc52f95` siblings): asymmetric, irreflexive, reflexive,
/// `Disjoint(r, inv(r))`, `¬HasSelf(r)`, and inverse/subrole self-loop head
/// clashes under native DL-safe rules.
#[test]
fn a107_self_loop_and_rbox_head_clash_siblings() {
    let cases: &[(&str, &str, bool)] = &[
        (
            "sym_irrefl_self",
            r#"
  Declaration(Class(:A)) Declaration(ObjectProperty(:r)) Declaration(NamedIndividual(:a))
  SymmetricObjectProperty(:r) IrreflexiveObjectProperty(:r)
  ClassAssertion(:A :a)
  DLSafeRule(Body(ClassAtom(:A Variable(:x))) Head(ObjectPropertyAtom(:r Variable(:x) Variable(:x))))
"#,
            false,
        ),
        (
            "asym_self",
            r#"
  Declaration(Class(:A)) Declaration(ObjectProperty(:r)) Declaration(NamedIndividual(:a))
  AsymmetricObjectProperty(:r)
  ClassAssertion(:A :a)
  DLSafeRule(Body(ClassAtom(:A Variable(:x))) Head(ObjectPropertyAtom(:r Variable(:x) Variable(:x))))
"#,
            false,
        ),
        (
            "disj_inv_self",
            r#"
  Declaration(Class(:A)) Declaration(ObjectProperty(:r)) Declaration(NamedIndividual(:a))
  DisjointObjectProperties(:r ObjectInverseOf(:r))
  ClassAssertion(:A :a)
  DLSafeRule(Body(ClassAtom(:A Variable(:x))) Head(ObjectPropertyAtom(:r Variable(:x) Variable(:x))))
"#,
            false,
        ),
        (
            "sym_subrole_irrefl_self",
            r#"
  Declaration(Class(:A)) Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s))
  Declaration(NamedIndividual(:a))
  SymmetricObjectProperty(:r) SubObjectPropertyOf(:r :s) IrreflexiveObjectProperty(:s)
  ClassAssertion(:A :a)
  DLSafeRule(Body(ClassAtom(:A Variable(:x))) Head(ObjectPropertyAtom(:r Variable(:x) Variable(:x))))
"#,
            false,
        ),
        (
            "neg_hasself_sym_self",
            r#"
  Declaration(Class(:A)) Declaration(ObjectProperty(:r)) Declaration(NamedIndividual(:a))
  SymmetricObjectProperty(:r)
  ClassAssertion(:A :a)
  ClassAssertion(ObjectComplementOf(ObjectHasSelf(:r)) :a)
  DLSafeRule(Body(ClassAtom(:A Variable(:x))) Head(ObjectPropertyAtom(:r Variable(:x) Variable(:x))))
"#,
            false,
        ),
        (
            "refl_body_triggers_rule",
            r#"
  Declaration(Class(:B)) Declaration(ObjectProperty(:r)) Declaration(NamedIndividual(:a))
  ReflexiveObjectProperty(:r)
  ClassAssertion(ObjectComplementOf(:B) :a)
  DLSafeRule(Body(ObjectPropertyAtom(:r Variable(:x) Variable(:y))) Head(ClassAtom(:B Variable(:x))))
"#,
            false,
        ),
    ];
    for &(name, body, expect_cons) in cases {
        assert_native_matches_auto_and_slow(name, &wrap(body), expect_cons);
    }
}

/// Area 2: Zero-TBox / RBox-only / ABox+rules parity across OWL 2 axiom kinds
/// (complex ObjectPropertyDomain/Range, HasKey, DisjointUnion, annotated
/// axioms, NegativeObjectPropertyAssertion).
#[test]
fn a107_zero_tbox_and_rbox_only_owl2_axiom_parity() {
    let cases: &[(&str, &str, bool)] = &[
        (
            "zt_complex_dom_union",
            r#"
  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C))
  Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s))
  Declaration(NamedIndividual(:i0)) Declaration(NamedIndividual(:i1))
  ObjectPropertyDomain(:s ObjectUnionOf(:B :C))
  ObjectPropertyAssertion(:r :i0 :i1)
  ClassAssertion(ObjectComplementOf(:B) :i0)
  ClassAssertion(ObjectComplementOf(:C) :i0)
  DLSafeRule(Body(ObjectPropertyAtom(:r Variable(:x) Variable(:y)))
             Head(ObjectPropertyAtom(:s Variable(:x) Variable(:y))))
"#,
            false,
        ),
        (
            "zt_annotated_range",
            r#"
  Declaration(Class(:A)) Declaration(Class(:B))
  Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s))
  Declaration(AnnotationProperty(:note))
  Declaration(NamedIndividual(:i0)) Declaration(NamedIndividual(:i1))
  ObjectPropertyRange(Annotation(:note "range") :s ObjectIntersectionOf(:A :B))
  ObjectPropertyAssertion(:r :i0 :i1)
  ClassAssertion(ObjectComplementOf(:B) :i1)
  DLSafeRule(Body(ObjectPropertyAtom(:r Variable(:x) Variable(:y)))
             Head(ObjectPropertyAtom(:s Variable(:x) Variable(:y))))
"#,
            false,
        ),
        (
            "zt_disjoint_union",
            r#"
  Declaration(Class(:U)) Declaration(Class(:A)) Declaration(Class(:B))
  Declaration(ObjectProperty(:r))
  Declaration(NamedIndividual(:i0)) Declaration(NamedIndividual(:i1))
  DisjointUnion(:U :A :B)
  ObjectPropertyAssertion(:r :i0 :i1)
  ClassAssertion(:B :i0)
  DLSafeRule(Body(ObjectPropertyAtom(:r Variable(:x) Variable(:y))) Head(ClassAtom(:A Variable(:x))))
"#,
            false,
        ),
        (
            "zt_haskey_complex",
            r#"
  Declaration(Class(:P)) Declaration(Class(:A))
  Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:k))
  Declaration(NamedIndividual(:i0)) Declaration(NamedIndividual(:i1))
  HasKey(ObjectIntersectionOf(:P :A) (:k) ())
  ObjectPropertyAssertion(:r :i0 :i1)
  ObjectPropertyAssertion(:r :i1 :i0)
  ClassAssertion(:A :i0) ClassAssertion(:A :i1)
  ObjectPropertyAssertion(:k :i0 :i1)
  ObjectPropertyAssertion(:k :i1 :i1)
  DifferentIndividuals(:i0 :i1)
  DLSafeRule(Body(ObjectPropertyAtom(:r Variable(:x) Variable(:y))) Head(ClassAtom(:P Variable(:x))))
"#,
            false,
        ),
        (
            "zt_neg_opa_rule_head",
            r#"
  Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s))
  Declaration(NamedIndividual(:i0)) Declaration(NamedIndividual(:i1))
  ObjectPropertyAssertion(:r :i0 :i1)
  NegativeObjectPropertyAssertion(:s :i0 :i1)
  DLSafeRule(Body(ObjectPropertyAtom(:r Variable(:x) Variable(:y)))
             Head(ObjectPropertyAtom(:s Variable(:x) Variable(:y))))
"#,
            false,
        ),
    ];
    for &(name, body, expect_cons) in cases {
        assert_native_matches_auto_and_slow(name, &wrap(body), expect_cons);
    }
}

/// Area 4 (`92bef07c6` & `5fd8815e6`): Two-pass Float32+Float64 mixed
/// `DataUnionOf`, plus CB fallback parity with and without `KM_NO_IEEE_THRESHOLDS`
/// and `KM_FORCE_IEEE_THRESHOLDS`.
#[test]
fn a107_ieee_two_pass_and_cb_fallback_parity() {
    let ofn = wrap(
        r#"
  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C)) Declaration(Class(:D))
  Declaration(ObjectProperty(:tr))
  TransitiveObjectProperty(:tr)
  Declaration(DataProperty(:p))
  DataPropertyRange(:p DataUnionOf(
    DatatypeRestriction(xsd:float xsd:minInclusive "0.0"^^xsd:float xsd:maxInclusive "10.0"^^xsd:float)
    DatatypeRestriction(xsd:double xsd:minInclusive "20.0"^^xsd:double xsd:maxInclusive "30.0"^^xsd:double)
  ))
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive "50.0"^^xsd:float xsd:maxInclusive "60.0"^^xsd:float)))
  SubClassOf(:B DataSomeValuesFrom(:p DatatypeRestriction(xsd:double xsd:minInclusive "25.0"^^xsd:double xsd:maxInclusive "26.0"^^xsd:double)))
  SubClassOf(:C DataSomeValuesFrom(:p DatatypeRestriction(xsd:double xsd:minInclusive "80.0"^^xsd:double xsd:maxInclusive "90.0"^^xsd:double)))
  SubClassOf(owl:Thing ObjectAllValuesFrom(:tr :B))
  SubClassOf(:D ObjectSomeValuesFrom(:tr :A))
"#,
    );
    let auto = parse_sig("ieee_tp_auto", &run_km("ieee_tp_auto", &ofn, &[], &[]));
    let no_ieee = parse_sig(
        "ieee_tp_no",
        &run_km("ieee_tp_no", &ofn, &[], &[("KM_NO_IEEE_THRESHOLDS", "1")]),
    );
    let force_ieee = parse_sig(
        "ieee_tp_force",
        &run_km("ieee_tp_force", &ofn, &[], &[("KM_FORCE_IEEE_THRESHOLDS", "1")]),
    );
    let cb_plain = parse_sig(
        "ieee_tp_cb",
        &run_km("ieee_tp_cb", &ofn, &[], &[("KM_ROUTE", "cb_plain1")]),
    );
    assert!(auto.consistent);
    assert!(auto.unsat.contains(":A") && auto.unsat.contains(":C") && auto.unsat.contains(":D"));
    assert!(!auto.unsat.contains(":B"));
    assert_eq!(no_ieee, auto);
    assert_eq!(force_ieee, auto);
    assert_eq!(cb_plain, auto);
}
