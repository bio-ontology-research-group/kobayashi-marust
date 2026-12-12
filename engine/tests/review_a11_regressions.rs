//! End-to-end regression tests for all 18 adversarial review-a11 witnesses:
//! * D1 (`m1_01`, `m1_02`, `a1_03`, `m1_03`, `m1_04`):
//!   `SourceProfileBuilder::rule_atoms` must collect constant named individuals
//!   from every SWRL rule atom so `rule_chains` / `ground_rule_source` never
//!   drops chain rules or omits rule-only constants from `ObjectOneOf(...)`.
//! * R1 (`r06`, `m2_01`):
//!   data-atom rule constants are collected by `profile.rs`, and `rule_chains`
//!   rejects `ObjectHasSelf` on non-simple roles so both compile cleanly via
//!   `ground_rules` and detect inconsistency.
//! * L1 (`b3_01`, `b3_06`, `c3_04`):
//!   `no_sat_cache_blocking` protects query roots across
//!   `PRF_SATISFIABLECACHED`, `PRF_ANCESTORSATISFIABLECACHED`, and
//!   `PRF_COMPLETIONGRAPHCACHED`.
//! * L2 (`a4_01`, `a4_02`):
//!   fresh internal classes (`idle_rules::NAMESPACE`, `EXISTENCE_NAMESPACE`)
//!   are contracted before stripping so bridged subsumptions survive with zero
//!   leaked internals.
//! * Head-only rule variables (`a5_01`, `a5_02`) and self-loop/inverse-chain
//!   DL-safe rules (`ht06`, `ht13`, `po31`, `po33`): exact inconsistency.

use std::collections::BTreeSet;
use std::path::PathBuf;
use std::process::Command;

fn witness(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../tests/review-a11")
        .join(name)
}

fn run_km(name: &str, extra_args: &[&str], extra_env: &[(&str, &str)]) -> std::process::Output {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_km"));
    cmd.env_remove("KM_ROUTE")
        .env_remove("KM_NO_IDLE_OBJECT_PROPERTIES")
        .env_remove("KM_NO_IDLE_DATA_PROPERTIES")
        .env_remove("KM_NO_IDLE_RULES")
        .env_remove("KM_NO_HT_RULES")
        .env_remove("KM_NO_RULE_CHAINS")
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
    let val: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap_or_else(|e| {
        panic!(
            "{name}: invalid JSON ({e}): {}",
            String::from_utf8_lossy(&out.stdout)
        )
    });
    assert_eq!(val["dropped"], 0, "{name}: unexpected dropped axioms: {val}");
    for u in val["unsatisfiable"].as_array().unwrap() {
        let s = u.as_str().unwrap();
        assert!(
            !s.contains("urn:km:internal:") && !s.contains("__ground_"),
            "{name}: leaked internal class in unsatisfiable: {s}"
        );
    }
    for row in val["subsumptions"].as_array().unwrap() {
        for cell in row.as_array().unwrap() {
            let s = cell.as_str().unwrap();
            assert!(
                !s.contains("urn:km:internal:") && !s.contains("__ground_"),
                "{name}: leaked internal class in subsumptions: {s}"
            );
        }
    }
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

fn unsat(val: &serde_json::Value) -> BTreeSet<String> {
    val["unsatisfiable"]
        .as_array()
        .unwrap()
        .iter()
        .map(|x| x.as_str().unwrap().to_string())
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
fn d1_rule_chain_constant_individuals_inconsistent() {
    for name in [
        "m1_01_rule_chain_const_zero_other_inconsistent.ofn",
        "m1_02_rule_chain_const_with_other_ind_inconsistent.ofn",
        "a1_03_rule_chain_const_first_arg_inconsistent.ofn",
    ] {
        for (args, env) in [
            (&[][..], &[][..]),
            (LENIENT, &[][..]),
            (&[][..], &[("KM_ROUTE", "ht_rules")][..]),
        ] {
            let val = classify_json(name, args, env);
            assert_eq!(
                val["consistent"], false,
                "{name} ({args:?}, {env:?}) must be inconsistent; got {val}"
            );
        }
    }
}

#[test]
fn d1_rule_chain_constant_individuals_subsumptions_and_top() {
    for name in [
        "m1_03_rule_chain_const_zero_other_subsumption.ofn",
        "m1_04_rule_chain_const_with_other_ind_subsumption.ofn",
    ] {
        for args in [&[][..], LENIENT] {
            let val = classify_json(name, args, &[]);
            assert_eq!(val["consistent"], true, "{name} ({args:?}): {val}");
            assert!(unsat(&val).is_empty(), "{name} ({args:?}): {val}");
            let subs = pairs(&val);
            for (a, b) in [(":A", ":B"), (":D", ":B")] {
                assert!(
                    subs.contains(&(a.to_string(), b.to_string())),
                    "{name} ({args:?}) missing {a} <= {b}; got {subs:?}"
                );
            }
        }
        let top_val = classify_json(name, &["--top"], &[]);
        assert_eq!(top_val["consistent"], true, "{name} (--top): {top_val}");
        let top: BTreeSet<String> = top_val["top"]
            .as_array()
            .unwrap()
            .iter()
            .map(|x| x.as_str().unwrap().to_string())
            .collect();
        assert!(
            top.contains(":B"),
            "{name} (--top) missing owl:Thing <= :B; got {top:?}"
        );
    }
}

#[test]
fn r1_data_atom_rule_constant_and_non_simple_rule_chain_self_atom() {
    for args in [&[][..], LENIENT] {
        let val = classify_json("r06_const_ind_only_in_data_atom_inconsistent.ofn", args, &[]);
        assert_eq!(val["consistent"], false, "r06 ({args:?}): {val}");
    }
    for (args, env) in [
        (&[][..], &[][..]),
        (LENIENT, &[][..]),
        (&[][..], &[("KM_ROUTE", "ht_rules")][..]),
    ] {
        let val = classify_json(
            "m2_01_rule_chain_self_atom_transitive_refusal.ofn",
            args,
            env,
        );
        assert_eq!(
            val["consistent"], false,
            "m2_01 ({args:?}, {env:?}) must be inconsistent; got {val}"
        );
    }
}

#[test]
fn l1_ancestor_sat_cache_and_non_nominal_merge_witnesses() {
    for name in [
        "b3_01_anc_cached_func_unsat.ofn",
        "c3_04_nonnom_anc_cached_max1_unsat.ofn",
    ] {
        for (args, env) in [
            (&[][..], &[][..]),
            (LENIENT, &[][..]),
            (&[][..], &[("KM_ROUTE", "ht_bridge")][..]),
        ] {
            let val = classify_json(name, args, env);
            assert_eq!(val["consistent"], true, "{name} ({args:?}, {env:?}): {val}");
            assert_eq!(
                unsat(&val),
                BTreeSet::from([":ZTarget".to_string()]),
                "{name} ({args:?}, {env:?}): {val}"
            );
        }
    }

    for (args, env) in [
        (&[][..], &[][..]),
        (LENIENT, &[][..]),
        (&[][..], &[("KM_ROUTE", "ht_bridge")][..]),
    ] {
        let val = classify_json("b3_06_anc_cached_max1_sub_plain.ofn", args, env);
        assert_eq!(val["consistent"], true, "b3_06 ({args:?}, {env:?}): {val}");
        assert!(unsat(&val).is_empty(), "b3_06 ({args:?}, {env:?}): {val}");
        let got = supers_of(&val, ":ZTarget");
        for sup in [":CClass", ":Goal", ":Q"] {
            assert!(
                got.contains(sup),
                "b3_06 ({args:?}, {env:?}) missing :ZTarget <= {sup}; got {got:?}"
            );
        }
    }
}

#[test]
fn l2_fresh_class_bridges_preserve_transitive_subsumptions_without_leaks() {
    for (args, env) in [
        (&[][..], &[][..]),
        (LENIENT, &[("KM_JSON_GRAPH_EDGES", "1")][..]),
    ] {
        let val = classify_json("a4_01_sandwich_fresh_class_bridge_A_N_B.ofn", args, env);
        assert_eq!(val["consistent"], true, "a4_01 ({args:?}): {val}");
        assert_eq!(
            unsat(&val),
            BTreeSet::from([":Bad".to_string()]),
            "a4_01 ({args:?}): {val}"
        );
        assert!(
            pairs(&val).contains(&(":A".to_string(), ":B".to_string())),
            "a4_01 ({args:?}) missing :A <= :B; got {val}"
        );

        let val2 = classify_json(
            "a4_02_existence_only_fresh_class_bridge_A_HasP_B.ofn",
            args,
            env,
        );
        assert_eq!(val2["consistent"], true, "a4_02 ({args:?}): {val2}");
        assert!(unsat(&val2).is_empty(), "a4_02 ({args:?}): {val2}");
        let subs2 = pairs(&val2);
        for (a, b) in [(":A", ":B"), (":A", ":C"), (":B", ":C")] {
            assert!(
                subs2.contains(&(a.to_string(), b.to_string())),
                "a4_02 ({args:?}) missing {a} <= {b}; got {subs2:?}"
            );
        }
    }
}

#[test]
fn head_only_rule_vars_and_self_loop_inverse_chain_rules_are_inconsistent() {
    for name in [
        "a5_01_head_only_var_same_ind.ofn",
        "a5_02_head_only_var_class_atom.ofn",
        "ht06_concept_inverse_chain_selfloop_rule_inconsistent.ofn",
        "ht13_3step_chain_selfloop_rule_inconsistent.ofn",
        "po31_idle_rules_indirect_inv_chain_selfloop_inconsistent.ofn",
        "po33_idle_rules_inverse_of_reflexive_inconsistent.ofn",
    ] {
        for (args, env) in [
            (&[][..], &[][..]),
            (LENIENT, &[][..]),
            (&[][..], &[("KM_ROUTE", "ht_rules")][..]),
        ] {
            let val = classify_json(name, args, env);
            assert_eq!(
                val["consistent"], false,
                "{name} ({args:?}, {env:?}) must be inconsistent; got {val}"
            );
        }
    }
}
