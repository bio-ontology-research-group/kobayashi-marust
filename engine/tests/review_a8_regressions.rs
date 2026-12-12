//! End-to-end regression tests for all 13 adversarial review-a8 defect
//! witnesses (plus `edp2_02`):
//! * Defect 1 (`iop_01`, `iop_02`, `iop_03`, `iop2_01`, `iop2_03`):
//!   `idle_object_properties` must preserve named individuals (and undeclared
//!   classes) occurring in the LHS of removed `SubClassOf(LHS ObjectHasSelf/HasValue)`.
//! * Defect 2 (`sc5_01`..`sc5_04`):
//!   query-root `no_sat_cache_blocking` lives on the journaled
//!   `IndividualProcessNode` so it follows merges and is restored on
//!   backtracking after a failed merge into a nominal.
//! * Baseline P1 (`edp_06`, `edp2_02`):
//!   `idle_data_properties::encode` under `--lenient` must scan class
//!   expressions inside `DataPropertyDomain`.
//! * Baseline P2 (`ir_08`, `ir_09`, `ir_10`):
//!   `ht_rules` (and `ground_rule_source`) must retain inverse/symmetric role
//!   bridges and seed declared-only named individuals so reflexive and
//!   self-loop-triggered DL-safe rules detect inconsistency.

use std::collections::BTreeSet;
use std::path::PathBuf;
use std::process::Command;

fn witness(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../tests/review-a8")
        .join(name)
}

fn run_km(name: &str, extra_args: &[&str], extra_env: &[(&str, &str)]) -> std::process::Output {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_km"));
    cmd.env_remove("KM_ROUTE")
        .env_remove("KM_NO_IDLE_OBJECT_PROPERTIES")
        .env_remove("KM_NO_IDLE_DATA_PROPERTIES")
        .env_remove("KM_NO_IDLE_RULES")
        .env_remove("KM_NO_HT_RULES")
        .env_remove("KM_JSON_GRAPH_EDGES");
    for (k, v) in extra_env {
        cmd.env(k, v);
    }
    cmd.arg("classify");
    for arg in extra_args {
        cmd.arg(arg);
    }
    cmd.arg(witness(name));
    cmd.output().expect("run km classify")
}

fn classify_json(name: &str, extra_args: &[&str], extra_env: &[(&str, &str)]) -> serde_json::Value {
    let out = run_km(name, extra_args, extra_env);
    assert!(
        out.status.success(),
        "{name} ({extra_args:?}, {extra_env:?}) failed with {:?}: {}",
        out.status.code(),
        String::from_utf8_lossy(&out.stderr)
    );
    let val: serde_json::Value = serde_json::from_slice(&out.stdout)
        .unwrap_or_else(|e| panic!("{name}: invalid JSON ({e}): {}", String::from_utf8_lossy(&out.stdout)));
    assert_eq!(val["dropped"], 0, "{name}: unexpected dropped axioms: {val}");
    val
}

fn pairs(val: &serde_json::Value) -> BTreeSet<(String, String)> {
    val["subsumptions"]
        .as_array()
        .unwrap()
        .iter()
        .map(|row| {
            let arr = row.as_array().unwrap();
            (
                arr[0].as_str().unwrap().to_string(),
                arr[1].as_str().unwrap().to_string(),
            )
        })
        .collect()
}

fn supers_of(val: &serde_json::Value, sub: &str) -> BTreeSet<String> {
    pairs(val)
        .into_iter()
        .filter(|(a, b)| a == sub && b != sub && b != "owl:Thing" && !b.ends_with("#Thing"))
        .map(|(_, b)| b)
        .collect()
}

const LENIENT: &[&str] = &["--lenient", "--unknown-datatypes=free"];

#[test]
fn defect1_idle_object_properties_preserves_lhs_named_individuals() {
    for name in [
        "iop_01_lhs_nominal_has_self_inconsistent.ofn",
        "iop_02_lhs_has_value_has_self_inconsistent.ofn",
        "iop2_03_has_self_inv_lhs_nominal_inconsistent.ofn",
    ] {
        for args in [&[][..], LENIENT] {
            let val = classify_json(name, args, &[]);
            assert_eq!(val["consistent"], false, "{name} ({args:?}): {val}");
        }
    }

    // Strict mode rightly rejects anonymous individual in ObjectHasValue;
    // lenient skolemizes it and must keep `:a` from LHS so the rule clashes.
    let strict_out = run_km("iop2_01_has_value_lhs_nominal_rhs_anon_inconsistent.ofn", &[], &[]);
    assert!(!strict_out.status.success(), "strict mode must reject anonymous ObjectHasValue");
    let lenient_val = classify_json(
        "iop2_01_has_value_lhs_nominal_rhs_anon_inconsistent.ofn",
        LENIENT,
        &[],
    );
    assert_eq!(lenient_val["consistent"], false, "iop2_01 lenient: {lenient_val}");

    // Consistent witness: `:a` triggers the rule deriving `owl:Thing ≡ :B`.
    for args in [&[][..], LENIENT] {
        let val = classify_json("iop_03_lhs_nominal_has_self_consistent_subsumption.ofn", args, &[]);
        assert_eq!(val["consistent"], true, "iop_03 ({args:?}): {val}");
        assert!(val["unsatisfiable"].as_array().unwrap().is_empty(), "iop_03 ({args:?}): {val}");
        let subs = pairs(&val);
        for (a, b) in [(":A", ":B"), (":B", ":A"), (":C", ":A"), (":C", ":B")] {
            assert!(
                subs.contains(&(a.to_string(), b.to_string())),
                "iop_03 ({args:?}) missing {a} <= {b}; got {subs:?}"
            );
        }
    }
}

#[test]
fn defect2_query_root_sat_cache_protection_survives_merge_backtrack() {
    let expected: &[(&str, &[&str])] = &[
        ("sc5_01_bug_s2_delayed_clash_plain_goal.ofn", &[":Goal", ":Guard", ":Mid"]),
        ("sc5_02_bug_s2_delayed_clash_cceq_goal.ofn", &[":Goal", ":Guard", ":H1", ":Mid"]),
        ("sc5_03_bug_s2_conj_delayed_clash_plain_goal.ofn", &[":Goal", ":Guard", ":Mid", ":TagZ"]),
        ("sc5_04_bug_s2_conj_delayed_clash_both_goals.ofn", &[":GoalEq", ":GoalPlain", ":Guard", ":H1", ":Mid", ":TagZ"]),
    ];
    for &(name, want_supers) in expected {
        for (args, env) in [
            (&[][..], &[][..]),
            (LENIENT, &[][..]),
            (&[][..], &[("KM_ROUTE", "ht_bridge")][..]),
        ] {
            let val = classify_json(name, args, env);
            assert_eq!(val["consistent"], true, "{name} ({args:?}, {env:?}): {val}");
            let got = supers_of(&val, ":ZTarget");
            for &sup in want_supers {
                assert!(
                    got.contains(sup),
                    "{name} ({args:?}, {env:?}) missing :ZTarget <= {sup}; got {got:?}"
                );
            }
        }
    }
}

#[test]
fn baseline_p1_idle_data_properties_scans_domain_class_expressions() {
    for name in [
        "edp_06_domain_nested_existence.ofn",
        "edp2_02_domain_killed_outer_free_inner.ofn",
    ] {
        for args in [&[][..], LENIENT] {
            let val = classify_json(name, args, &[]);
            assert_eq!(val["consistent"], true, "{name} ({args:?}): {val}");
            assert!(val["unsatisfiable"].as_array().unwrap().is_empty(), "{name} ({args:?}): {val}");
            let subs = pairs(&val);
            assert!(
                subs.contains(&(":A".to_string(), ":B".to_string())),
                "{name} ({args:?}) missing :A <= :B; got {subs:?}"
            );
        }
    }
}

#[test]
fn baseline_p2_ht_rules_and_ground_rules_detect_reflexive_and_self_loop_inconsistency() {
    for name in [
        "ir_08_rule_self_loop_inv_pair_chain_inconsistent.ofn",
        "ir_09_rule_self_loop_sym_trans_inconsistent.ofn",
        "ir_10_rule_reflexive_inconsistent.ofn",
    ] {
        for (args, env) in [
            (&[][..], &[][..]),
            (LENIENT, &[][..]),
            (&[][..], &[("KM_ROUTE", "ht_rules")][..]),
            (LENIENT, &[("KM_ROUTE", "ht_rules")][..]),
        ] {
            let val = classify_json(name, args, env);
            assert_eq!(
                val["consistent"], false,
                "{name} ({args:?}, {env:?}) must be inconsistent; got {val}"
            );
        }
    }
}
