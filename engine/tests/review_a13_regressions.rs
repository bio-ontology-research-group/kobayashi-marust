//! End-to-end regression tests for all 12 adversarial review-a13 witnesses
//! plus collision/tracking and allow-list regression checks:
//! * D1 (`d1a..d1d`): user ontology using `<urn:km:internal:universal-role#hub>`
//!   (without or with `owl:topObjectProperty`, in full or prefixed form) must
//!   never have its named individual filtered; synthetic entities are filtered
//!   only when KM itself synthesized them in the active run, and collisions
//!   rename the internal namespace.
//! * D2 (`d2a..d2c`): `data_rule_tables` `equality_free` allow-list catches
//!   `ObjectMinCardinality` (and `DifferentIndividualsAtom` in rule bodies).
//! * D3 (`d3a..d3b`): `data_rule_tables` retains anonymous-individual
//!   `DataPropertyAssertion` values when `!equality_free` so functional-role
//!   merges with named individuals fire rules completely.
//! * D4 (`d4a..d4c`): `rule_data_atoms` restricts `Body -> ¬C(t) => Body ∧ C(t) -> ⊥`
//!   to single-atom heads (`head.len() == 1`), naming `ObjectComplementOf` in
//!   multi-atom heads so sibling positive head conjuncts are preserved.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;

fn witness(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../tests/review-a13")
        .join(name)
}

fn run_km_path(path: &Path, extra_args: &[&str], extra_env: &[(&str, &str)]) -> std::process::Output {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_km"));
    cmd.env_remove("KM_ROUTE")
        .env_remove("KM_NO_IDLE_OBJECT_PROPERTIES")
        .env_remove("KM_NO_IDLE_DATA_PROPERTIES")
        .env_remove("KM_NO_IDLE_RULES")
        .env_remove("KM_NO_HT_RULES")
        .env_remove("KM_NO_RULE_CHAINS")
        .env_remove("KM_NO_DATA_RULE_TABLES")
        .env_remove("KM_NO_RULE_DATA_ATOMS")
        .env_remove("KM_NO_RULE_COMPONENTS")
        .env_remove("KM_NO_UNIVERSAL_ROLE_HUB")
        .env_remove("KM_JSON_GRAPH_EDGES")
        .env_remove("KM_LENIENT")
        .env_remove("KM_LENIENT_SKOLEM_IRIS");
    for (k, v) in extra_env {
        cmd.env(k, v);
    }
    cmd.arg("classify");
    for arg in extra_args {
        cmd.arg(arg);
    }
    cmd.arg(path);
    cmd.output().expect("run km classify")
}

fn classify_path(
    label: &str,
    path: &Path,
    extra_args: &[&str],
    extra_env: &[(&str, &str)],
    allow_internal_namespace: bool,
) -> serde_json::Value {
    let out = run_km_path(path, extra_args, extra_env);
    assert!(
        out.status.success(),
        "{label} ({extra_args:?}, {extra_env:?}) failed with {:?}: {}",
        out.status.code(),
        String::from_utf8_lossy(&out.stderr)
    );
    let val: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap_or_else(|e| {
        panic!(
            "{label}: invalid JSON ({e}): {}",
            String::from_utf8_lossy(&out.stdout)
        )
    });
    assert_eq!(val["dropped"], 0, "{label}: unexpected dropped axioms: {val}");
    if !allow_internal_namespace {
        for u in val["unsatisfiable"].as_array().unwrap() {
            let s = u.as_str().unwrap();
            assert!(
                !s.contains("urn:km:internal:") && !s.contains("__ground_"),
                "{label}: leaked internal class in unsatisfiable: {s}"
            );
        }
        for row in val["subsumptions"].as_array().unwrap() {
            for cell in row.as_array().unwrap() {
                let s = cell.as_str().unwrap();
                assert!(
                    !s.contains("urn:km:internal:") && !s.contains("__ground_"),
                    "{label}: leaked internal class in subsumptions: {s}"
                );
            }
        }
    }
    val
}

fn classify_witness(
    name: &str,
    extra_args: &[&str],
    extra_env: &[(&str, &str)],
) -> serde_json::Value {
    classify_path(name, &witness(name), extra_args, extra_env, false)
}

fn canon_test_iri(s: &str) -> String {
    if let Some(rest) = s.strip_prefix("http://ex.org/a13#") {
        format!(":{rest}")
    } else if let Some(rest) = s.strip_prefix("http://ex.org/a13t#") {
        format!(":{rest}")
    } else {
        s.to_string()
    }
}

fn pairs(val: &serde_json::Value) -> BTreeSet<(String, String)> {
    val["subsumptions"]
        .as_array()
        .unwrap()
        .iter()
        .map(|row| {
            let arr = row.as_array().unwrap();
            (
                canon_test_iri(arr[0].as_str().unwrap()),
                canon_test_iri(arr[1].as_str().unwrap()),
            )
        })
        .collect()
}

fn unsat(val: &serde_json::Value) -> BTreeSet<String> {
    val["unsatisfiable"]
        .as_array()
        .unwrap()
        .iter()
        .map(|x| canon_test_iri(x.as_str().unwrap()))
        .collect()
}

fn top_set(val: &serde_json::Value) -> BTreeSet<String> {
    val["top"]
        .as_array()
        .unwrap()
        .iter()
        .map(|x| canon_test_iri(x.as_str().unwrap()))
        .collect()
}

fn write_temp_ofn(tag: &str, body: &str) -> PathBuf {
    let dir = std::env::temp_dir();
    let path = dir.join(format!("km-review-a13-{tag}-{}.ofn", std::process::id()));
    std::fs::write(&path, body).expect("write temp ofn");
    path
}

const LENIENT: &[&str] = &["--lenient", "--unknown-datatypes=free"];

#[test]
fn d1_user_hub_individual_witnesses() {
    for name in [
        "d1a_user_hub_ind_alone_inconsistent.ofn",
        "d1b_user_hub_ind_with_other_inconsistent.ofn",
        "d1d_user_hub_ind_nominal_rule_inconsistent.ofn",
    ] {
        for args in [&[][..], LENIENT, &["--realize"][..]] {
            let val = classify_witness(name, args, &[]);
            assert_eq!(
                val["consistent"], false,
                "{name} ({args:?}) must be inconsistent; got {val}"
            );
        }
    }

    let name = "d1c_user_hub_ind_subsumption.ofn";
    for args in [&[][..], LENIENT, &["--realize"][..]] {
        let val = classify_witness(name, args, &[]);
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
    let top_val = classify_witness(name, &["--top"], &[]);
    assert!(
        top_set(&top_val).contains(":B"),
        "{name} (--top) missing :B in top; got {top_val}"
    );
}

#[test]
fn d1_internal_name_collisions_and_tracking_across_passes() {
    // 1. User individual `<urn:km:internal:universal-role#hub>` WITH `owl:topObjectProperty`:
    //    hub namespace must rename so BOTH universal role AND rule grounding work.
    let src_hub_plus_u = "\
Prefix(:=<http://ex.org/a13t#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://ex.org/a13t/hub_plus_u>
Declaration(Class(:A))
Declaration(Class(:B))
Declaration(Class(:D))
Declaration(NamedIndividual(<urn:km:internal:universal-role#hub>))
ClassAssertion(:A <urn:km:internal:universal-role#hub>)
SubClassOf(:D ObjectAllValuesFrom(owl:topObjectProperty :B))
DLSafeRule(Body(ClassAtom(:A Variable(:x))) Head(ClassAtom(:D Variable(:x))))
)";
    let p1 = write_temp_ofn("hub_plus_u", src_hub_plus_u);
    let v1 = classify_path("hub_plus_u", &p1, &["--top"], &[], false);
    let _ = std::fs::remove_file(&p1);
    assert_eq!(v1["consistent"], true, "{v1}");
    assert!(top_set(&v1).contains(":B"), "{v1}");
    assert!(pairs(&v1).contains(&(":A".to_string(), ":B".to_string())), "{v1}");

    // 2. User individual in lenient Skolem namespace / short-prefix in STRICT mode
    //    must NEVER be filtered by name alone.
    for ind in [
        "<urn:km:lenient:anon#km_lenient_anon_0>",
        "<http://ex.org/a13t#km_lenient_anon_0>",
    ] {
        let src = format!(
            "\
Prefix(:=<http://ex.org/a13t#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://ex.org/a13t/skolem_user>
Declaration(Class(:A))
Declaration(Class(:Bad))
Declaration(NamedIndividual({ind}))
ClassAssertion(:A {ind})
SubClassOf(:Bad owl:Nothing)
DLSafeRule(Body(ClassAtom(:A Variable(:x))) Head(ClassAtom(:Bad Variable(:x))))
)"
        );
        let p = write_temp_ofn("skolem_user", &src);
        let v = classify_path("skolem_user", &p, &[], &[], false);
        let _ = std::fs::remove_file(&p);
        assert_eq!(v["consistent"], false, "{ind} must not be filtered in strict mode: {v}");
    }

    // 3. User class `<urn:km:internal:rule-data#c0>` and `<urn:km:internal:idle-rules#Unrelated>`
    //    survive classification even when those passes fire (internal namespace renames).
    let src_user_internal_cls = "\
Prefix(:=<http://ex.org/a13t#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://ex.org/a13t/user_internal_cls>
Declaration(Class(<urn:km:internal:rule-data#c0>))
Declaration(Class(<urn:km:internal:idle-rules#Unrelated>))
Declaration(Class(:A))
Declaration(Class(:B))
Declaration(ObjectProperty(:r))
Declaration(NamedIndividual(:a))
SubClassOf(<urn:km:internal:rule-data#c0> :B)
SubClassOf(<urn:km:internal:idle-rules#Unrelated> :B)
DLSafeRule(Body(ClassAtom(ObjectSomeValuesFrom(:r :A) Variable(:x))) Head(ClassAtom(:B Variable(:x))))
)";
    let p3 = write_temp_ofn("user_internal_cls", src_user_internal_cls);
    let v3 = classify_path("user_internal_cls", &p3, &[], &[], true);
    let _ = std::fs::remove_file(&p3);
    assert_eq!(v3["consistent"], true, "{v3}");
    let subs3 = pairs(&v3);
    assert!(
        subs3.contains(&("urn:km:internal:rule-data#c0".to_string(), ":B".to_string())),
        "user class rule-data#c0 must not be stripped: {subs3:?}"
    );
    assert!(
        subs3.contains(&("urn:km:internal:idle-rules#Unrelated".to_string(), ":B".to_string())),
        "user class idle-rules#Unrelated must not be stripped: {subs3:?}"
    );
    assert!(
        !subs3.iter().any(|(a, b)| a.contains("-1#") || b.contains("-1#")),
        "renamed internal classes must be stripped: {subs3:?}"
    );
}

#[test]
fn d2_data_rule_tables_min_cardinality_and_diff_atom_merges() {
    for name in [
        "d2a_drt_neg_mincard2_const_merge_inconsistent.ofn",
        "d2b_drt_sub_mincard2_bot_vars_inconsistent.ofn",
    ] {
        for args in [&[][..], LENIENT, &["--realize"][..]] {
            let val = classify_witness(name, args, &[]);
            assert_eq!(
                val["consistent"], false,
                "{name} ({args:?}) must be inconsistent; got {val}"
            );
        }
    }

    let name = "d2c_drt_disj_mincard2_vars_subsumption.ofn";
    for args in [&[][..], LENIENT, &["--realize"][..]] {
        let val = classify_witness(name, args, &[]);
        assert_eq!(val["consistent"], true, "{name} ({args:?}): {val}");
        assert!(unsat(&val).is_empty(), "{name} ({args:?}): {val}");
        let subs = pairs(&val);
        for (a, b) in [(":A", ":B"), (":D", ":B"), (":X", ":B")] {
            assert!(
                subs.contains(&(a.to_string(), b.to_string())),
                "{name} ({args:?}) missing {a} <= {b}; got {subs:?}"
            );
        }
    }
    let top_val = classify_witness(name, &["--top"], &[]);
    assert!(
        top_set(&top_val).contains(":B"),
        "{name} (--top) missing :B in top; got {top_val}"
    );

    // Allow-list bonus: `DifferentIndividualsAtom(?x ?y) -> Bad(?x)` forces `a = b`.
    let src_diff = "\
Prefix(:=<http://ex.org/a13t#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://ex.org/a13t/diff_atom_merge>
Declaration(Class(:Bad))
Declaration(DataProperty(:dp1))
Declaration(DataProperty(:dp2))
Declaration(NamedIndividual(:a))
Declaration(NamedIndividual(:b))
SubClassOf(:Bad owl:Nothing)
DataPropertyAssertion(:dp1 :a \"5\"^^xsd:integer)
DataPropertyAssertion(:dp2 :b \"5\"^^xsd:integer)
DLSafeRule(Body(DifferentIndividualsAtom(Variable(:x) Variable(:y))) Head(ClassAtom(:Bad Variable(:x))))
DLSafeRule(Body(DataPropertyAtom(:dp1 Variable(:u) Variable(:v)) DataPropertyAtom(:dp2 Variable(:u) Variable(:v))) Head(ClassAtom(:Bad Variable(:u))))
)";
    let pd = write_temp_ofn("diff_atom_merge", src_diff);
    let vd = classify_path("diff_atom_merge", &pd, &[], &[], false);
    let _ = std::fs::remove_file(&pd);
    assert_eq!(vd["consistent"], false, "diff-atom merge must be inconsistent: {vd}");
}

#[test]
fn d3_data_rule_tables_anonymous_individual_functional_merge() {
    for args in [&[][..], LENIENT, &["--realize"][..]] {
        let val = classify_witness("d3a_drt_anon_func_merge_inconsistent.ofn", args, &[]);
        assert_eq!(
            val["consistent"], false,
            "d3a ({args:?}) must be inconsistent; got {val}"
        );
    }

    let name = "d3b_drt_anon_func_merge_subsumption.ofn";
    for args in [&[][..], LENIENT, &["--realize"][..]] {
        let val = classify_witness(name, args, &[]);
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
    let top_val = classify_witness(name, &["--top"], &[]);
    assert!(
        top_set(&top_val).contains(":B"),
        "{name} (--top) missing :B in top; got {top_val}"
    );
}

#[test]
fn d4_rule_data_atoms_multi_atom_head_with_complement() {
    for name in [
        "d4a_rda_multi_head_neg_pos_const_inconsistent.ofn",
        "d4c_rda_multi_head_neg_pos_var_inconsistent.ofn",
    ] {
        for args in [&[][..], LENIENT, &["--realize"][..]] {
            let val = classify_witness(name, args, &[]);
            assert_eq!(
                val["consistent"], false,
                "{name} ({args:?}) must be inconsistent; got {val}"
            );
        }
        // Explicit `ht_rules` route must treat SWRL multi-atom heads as
        // conjunctive Horn clauses (never a single disjunctive HT head).
        let hr = classify_witness(name, &[], &[("KM_ROUTE", "ht_rules")]);
        assert_eq!(
            hr["consistent"], false,
            "{name} (KM_ROUTE=ht_rules) must be inconsistent; got {hr}"
        );
    }

    // Pure multi-atom head SWRL rule (without complement) on `KM_ROUTE=ht_rules`.
    let src_multi = "\
Prefix(:=<http://ex.org/a13t#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://ex.org/a13t/multi_head_ht_rules>
Declaration(Class(:A))
Declaration(Class(:B))
Declaration(Class(:C))
Declaration(NamedIndividual(:c))
ClassAssertion(:A :c)
SubClassOf(:B owl:Nothing)
DLSafeRule(Body(ClassAtom(:A :c)) Head(ClassAtom(:C :c) ClassAtom(:B :c)))
)";
    let pm = write_temp_ofn("multi_head_ht_rules", src_multi);
    let vm = classify_path(
        "multi_head_ht_rules",
        &pm,
        &[],
        &[("KM_ROUTE", "ht_rules")],
        false,
    );
    let _ = std::fs::remove_file(&pm);
    assert_eq!(
        vm["consistent"], false,
        "pure multi-atom head rule on KM_ROUTE=ht_rules must be inconsistent: {vm}"
    );

    let name = "d4b_rda_multi_head_neg_pos_var_subsumption.ofn";
    for args in [&[][..], LENIENT, &["--realize"][..]] {
        let val = classify_witness(name, args, &[]);
        assert_eq!(val["consistent"], true, "{name} ({args:?}): {val}");
        assert!(unsat(&val).is_empty(), "{name} ({args:?}): {val}");
        let subs = pairs(&val);
        for (a, b) in [(":A", ":C"), (":D", ":C"), (":Goal", ":C")] {
            assert!(
                subs.contains(&(a.to_string(), b.to_string())),
                "{name} ({args:?}) missing {a} <= {b}; got {subs:?}"
            );
        }
    }
    let top_val = classify_witness(name, &["--top"], &[]);
    assert!(
        top_set(&top_val).contains(":C"),
        "{name} (--top) missing :C in top; got {top_val}"
    );
}
