//! Second-round adversarial review tests for reworked F20 (`fd1fb11ed`)
//! authored by reviewer agent `a93`.
//!
//! Covers all six review axes:
//! (a) Default compact `DistinctGroup` (`n >= 128`): exactness at thresholds
//!     `126..130`, mixed/overlapping groups, merges, nominal members, caching,
//!     `--realize`, `--realize --values`, `--realize --different` vs
//!     `KM_NO_COMPACT_DISTINCT_GROUPS=1`.
//! (b) Deduplicating dependency track points in pairwise distinct clashes
//!     (`ht_individuals_mergeable_with_clashes_dedup` and
//!     `ht_atmost_initialize_merging_nodes`): multi-branch disjunctions whose
//!     branches each add part of a clash over root links, so only `dis_tp`
//!     carries the branch dependency (kills `M06` and `M07`).
//! (c) `O(N^3)` blocking fix (`u20` `last_blocker` hint `>= 64`, `u19`
//!     `min_locate=64` & B4 early exit, `rs1` readonly): termination and
//!     completeness with deep clashes, inverse roles, nominals, and
//!     backtracking around `n = 63..65, 128`.
//! (d) Model-preserving cardinality simplification (`n >= 64`): exact `K-1, K,
//!     K+1` boundaries (killing `M10`, `M11`, `M14`, `M15`, `M16`), empty
//!     ranges, `DataOneOf` value-equal duplicates, functional super/sub/inverse
//!     roles (object & data), second-axiom & super-property ranges,
//!     `--unknown-datatypes=free`, and `--lenient` dropped non-simple axioms.
//! (e) Memory-budget invariance across `KM_EXPANSION_BUDGET_MB` budgets and
//!     multi-thread refusal messages across `KM_THREADS` x
//!     `KM_BRIDGE_SUBJECT_WORKERS`.

use std::collections::BTreeSet;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

use kobayashi_marust::frontend::iri::IriRegistry;
use kobayashi_marust::frontend::parse::parse_axioms;
use kobayashi_marust::frontend::syntax::{Axiom, Concept};

static COUNTER: AtomicU64 = AtomicU64::new(0);

const PFX: &str = "\
Prefix(:=<http://example.org/a93t#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
";

fn wrap_ont(name: &str, body: &str) -> String {
    format!("{PFX}Ontology(<http://example.org/a93t/{name}>\n{body}\n)\n")
}

fn run_km(source: &str, args: &[&str], extra_env: &[(&str, &str)]) -> Output {
    let seq = COUNTER.fetch_add(1, Ordering::Relaxed);
    let stamp = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let input = std::env::temp_dir().join(format!(
        "km-rel211-a93-{}-{stamp}-{seq}.ofn",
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

fn classify(source: &str, extra_args: &[&str], extra_env: &[(&str, &str)]) -> Output {
    let mut args = vec!["classify", "--iris", "full"];
    args.extend_from_slice(extra_args);
    run_km(source, &args, extra_env)
}

fn parse_json(output: &Output, label: &str) -> serde_json::Value {
    assert!(
        output.status.success(),
        "{label}: expected rc=0, got {:?}; stdout={} stderr={}",
        output.status.code(),
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    );
    serde_json::from_slice(&output.stdout).unwrap_or_else(|err| {
        panic!(
            "{label}: invalid JSON ({err}): stdout={}",
            String::from_utf8_lossy(&output.stdout),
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

fn subs_closure(v: &serde_json::Value) -> BTreeSet<(String, String)> {
    let top = "http://www.w3.org/2002/07/owl#Thing";
    let bot = "http://www.w3.org/2002/07/owl#Nothing";
    let uset = unsat_set(v);
    let mut adj: std::collections::BTreeMap<String, BTreeSet<String>> = Default::default();
    let mut nodes: BTreeSet<String> = Default::default();
    if let Some(arr) = v["subsumptions"].as_array() {
        for pair in arr {
            let a = pair[0].as_str().unwrap().to_string();
            let b = pair[1].as_str().unwrap().to_string();
            if a != b && a != top && a != bot && b != top && b != bot && !uset.contains(&a) && !uset.contains(&b) {
                nodes.insert(a.clone());
                nodes.insert(b.clone());
                adj.entry(a).or_default().insert(b);
            }
        }
    }
    let mut out = BTreeSet::new();
    for n in &nodes {
        let mut seen = BTreeSet::new();
        seen.insert(n.clone());
        let mut stack = vec![n.clone()];
        while let Some(cur) = stack.pop() {
            if let Some(nexts) = adj.get(&cur) {
                for y in nexts {
                    if seen.insert(y.clone()) {
                        stack.push(y.clone());
                    }
                }
            }
        }
        seen.remove(n);
        for y in seen {
            out.insert((n.clone(), y));
        }
    }
    out
}

fn assert_cls_equal(a: &serde_json::Value, b: &serde_json::Value, label: &str) {
    assert_eq!(a["consistent"], b["consistent"], "{label}: consistent mismatch");
    if a["consistent"] == true {
        assert_eq!(unsat_set(a), unsat_set(b), "{label}: unsat mismatch");
        assert_eq!(subs_closure(a), subs_closure(b), "{label}: subsumptions mismatch");
    }
}

fn has_type(v: &serde_json::Value, ind_suffix: &str, cls_suffix: &str) -> bool {
    match &v["types"] {
        serde_json::Value::Object(map) => map.iter().any(|(ind, clss)| {
            ind.ends_with(ind_suffix)
                && clss
                    .as_array()
                    .is_some_and(|arr| arr.iter().any(|c| c.as_str().is_some_and(|s| s.ends_with(cls_suffix))))
        }),
        serde_json::Value::Array(arr) => arr.iter().any(|pair| {
            pair[0].as_str().is_some_and(|s| s.ends_with(ind_suffix))
                && pair[1].as_str().is_some_and(|s| s.ends_with(cls_suffix))
        }),
        _ => false,
    }
}

#[test]
fn a93_compact_distinct_group_thresholds_126_to_130_exact_parity() {
    for n in [126i64, 127, 128, 129, 130] {
        // 1. Exact Min(n) + Max(k) boundary for k = n-1 (UNSAT), n (SAT), n+1 (SAT)
        for (k, expect_unsat) in [(n - 1, true), (n, false), (n + 1, false)] {
            let src = wrap_ont(
                &format!("cdg_bound_{n}_{k}"),
                &format!(
                    "  Declaration(Class(:A)) Declaration(Class(:C)) Declaration(ObjectProperty(:r))
  SubClassOf(:A ObjectIntersectionOf(ObjectMinCardinality({n} :r :C) ObjectMaxCardinality({k} :r :C)))"
                ),
            );
            let def = parse_json(&classify(&src, &[], &[]), &format!("def_{n}_{k}"));
            let cdg0 = parse_json(
                &classify(&src, &[], &[("KM_NO_COMPACT_DISTINCT_GROUPS", "1")]),
                &format!("cdg0_{n}_{k}"),
            );
            assert_cls_equal(&def, &cdg0, &format!("bound_{n}_{k}"));
            assert_eq!(
                unsat_set(&def).contains("http://example.org/a93t#A"),
                expect_unsat,
                "bound n={n} k={k}: unexpected unsat={:?}",
                unsat_set(&def)
            );
        }

        // 2. Overlapping compact + explicit groups via role hierarchy (r1, r2 <= t) + Disjoint(C, D)
        for (k, expect_unsat) in [(n + 2, true), (n + 3, false)] {
            let src = wrap_ont(
                &format!("cdg_overlap_{n}_{k}"),
                &format!(
                    "  Declaration(Class(:A)) Declaration(Class(:C)) Declaration(Class(:D)) Declaration(Class(:U))
  Declaration(ObjectProperty(:r1)) Declaration(ObjectProperty(:r2)) Declaration(ObjectProperty(:t))
  SubObjectPropertyOf(:r1 :t) SubObjectPropertyOf(:r2 :t)
  SubClassOf(:C :U) SubClassOf(:D :U) DisjointClasses(:C :D)
  SubClassOf(:A ObjectIntersectionOf(
    ObjectMinCardinality({n} :r1 :C)
    ObjectMinCardinality(3 :r2 :D)
    ObjectMaxCardinality({k} :t :U)))"
                ),
            );
            let def = parse_json(&classify(&src, &[], &[]), &format!("ov_def_{n}_{k}"));
            let cdg0 = parse_json(
                &classify(&src, &[], &[("KM_NO_COMPACT_DISTINCT_GROUPS", "1")]),
                &format!("ov_cdg0_{n}_{k}"),
            );
            assert_cls_equal(&def, &cdg0, &format!("overlap_{n}_{k}"));
            assert_eq!(
                unsat_set(&def).contains("http://example.org/a93t#A"),
                expect_unsat,
                "overlap n={n} k={k}"
            );
        }

        // 3. Nominal member interacting with compact group: disjoint nominal forces n+1 > n -> UNSAT;
        //    non-disjoint nominal can merge into one of the n successors -> SAT.
        for (disjoint, expect_unsat) in [(true, true), (false, false)] {
            let disj_ax = if disjoint { "DisjointClasses(:C :D)" } else { "" };
            let src = wrap_ont(
                &format!("cdg_nom_{n}_{disjoint}"),
                &format!(
                    "  Declaration(Class(:A)) Declaration(Class(:C)) Declaration(Class(:D)) Declaration(Class(:U))
  Declaration(ObjectProperty(:r)) Declaration(NamedIndividual(:o))
  SubClassOf(:C :U) SubClassOf(:D :U) {disj_ax}
  ClassAssertion(:D :o)
  SubClassOf(:A ObjectIntersectionOf(
    ObjectMinCardinality({n} :r :C)
    ObjectHasValue(:r :o)
    ObjectMaxCardinality({n} :r :U)))"
                ),
            );
            let def = parse_json(&classify(&src, &[], &[]), &format!("nom_def_{n}_{disjoint}"));
            let cdg0 = parse_json(
                &classify(&src, &[], &[("KM_NO_COMPACT_DISTINCT_GROUPS", "1")]),
                &format!("nom_cdg0_{n}_{disjoint}"),
            );
            assert_cls_equal(&def, &cdg0, &format!("nom_{n}_{disjoint}"));
            assert_eq!(
                unsat_set(&def).contains("http://example.org/a93t#A"),
                expect_unsat,
                "nom n={n} disjoint={disjoint}"
            );
        }
    }
}

#[test]
fn a93_compact_distinct_group_realize_values_different_and_caching() {
    // Realization + --values + --different parity at n=127, 128, 129
    for n in [127i64, 128, 129] {
        let src = wrap_ont(
            &format!("cdg_real_{n}"),
            &format!(
                r#"  Declaration(Class(:A)) Declaration(Class(:C))
  Declaration(ObjectProperty(:r)) Declaration(DataProperty(:p))
  Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b)) Declaration(NamedIndividual(:c))
  EquivalentClasses(:A ObjectMinCardinality({n} :r :C))
  ClassAssertion(ObjectMinCardinality({n} :r :C) :a)
  DataPropertyAssertion(:p :a "42"^^xsd:integer)
  DifferentIndividuals(:a :b :c)"#
            ),
        );
        let args = ["--realize", "--values", "--different"];
        let def = parse_json(&classify(&src, &args, &[]), &format!("real_def_{n}"));
        let cdg0 = parse_json(
            &classify(&src, &args, &[("KM_NO_COMPACT_DISTINCT_GROUPS", "1")]),
            &format!("real_cdg0_{n}"),
        );
        assert_cls_equal(&def, &cdg0, &format!("real_cls_{n}"));
        assert_eq!(def["types"], cdg0["types"], "real types parity n={n}");
        assert_eq!(def["different"], cdg0["different"], "real different parity n={n}");
        assert_eq!(def["values"], cdg0["values"], "real values parity n={n}");
        assert!(has_type(&def, "#a", "#A"), "n={n}: expected :a : :A, got {def}");
    }

    // Sibling satcache consistency across n=128
    let cache_src = wrap_ont(
        "cdg_cache_128",
        "  Declaration(Class(:A1)) Declaration(Class(:A2)) Declaration(Class(:A3))
  Declaration(Class(:B1)) Declaration(Class(:B2)) Declaration(Class(:C))
  Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s))
  SubClassOf(:A1 ObjectMinCardinality(128 :r :C))
  SubClassOf(:A2 ObjectIntersectionOf(:A1 ObjectMaxCardinality(127 :r :C)))
  SubClassOf(:A3 ObjectIntersectionOf(:A1 ObjectMaxCardinality(128 :r :C)))
  SubClassOf(:B1 ObjectSomeValuesFrom(:s :A1))
  SubClassOf(:B2 ObjectSomeValuesFrom(:s :A2))",
    );
    let def = parse_json(&classify(&cache_src, &[], &[]), "cache_def");
    let cdg0 = parse_json(
        &classify(&cache_src, &[], &[("KM_NO_COMPACT_DISTINCT_GROUPS", "1")]),
        "cache_cdg0",
    );
    assert_cls_equal(&def, &cdg0, "cache_128");
    let expected_unsat: BTreeSet<String> = [
        "http://example.org/a93t#A2".to_string(),
        "http://example.org/a93t#B2".to_string(),
    ]
    .into_iter()
    .collect();
    assert_eq!(unsat_set(&def), expected_unsat);
}

/// Attacks `ht_individuals_mergeable_with_clashes_dedup` (M06) and
/// `ht_atmost_initialize_merging_nodes` (M07): all role links and the AtMost
/// live at the ROOT (dependency NONE), while disjunction branches add the
/// pairwise distinctness constraints (`¬{:a_j}`). Thus the ONLY dependency
/// linking the AtMost clash to each branch is `dis_tp` on the distinct edge.
/// Dropping `dis_tp` causes backjumping to skip the surviving disjunct and
/// falsely report INCONSISTENT.
#[test]
fn a93_dedup_pairwise_distinct_clash_deps_multi_branch_backjump() {
    // 1. Two root successors (succs.len() == 2 -> pairwise dedup loop, kills M06):
    //    :x has r(:x, :a1), r(:x, :a2), Max(1 r Thing) at ROOT;
    //    :a1 has (¬{:a2} ⊔ :G). Branch 1 clashes ONLY via dis_tp(a1 != a2),
    //    so KM must backtrack to :G (consistent=true, :a1 : :G).
    let two_node_src = wrap_ont(
        "dedup_2node_m06",
        "  Declaration(Class(:G))
  Declaration(ObjectProperty(:r))
  Declaration(NamedIndividual(:x)) Declaration(NamedIndividual(:a1)) Declaration(NamedIndividual(:a2))
  ObjectPropertyAssertion(:r :x :a1)
  ObjectPropertyAssertion(:r :x :a2)
  ClassAssertion(ObjectMaxCardinality(1 :r owl:Thing) :x)
  ClassAssertion(ObjectUnionOf(ObjectComplementOf(ObjectOneOf(:a2)) :G) :a1)",
    );
    for (tag, env) in [
        ("default", &[][..]),
        ("all_pairs", &[("KM_ATMOST_ALL_PAIRS", "1")][..]),
        ("or_choice", &[("KM_BRIDGE_OR_CHOICE_ALWAYS", "1")][..]),
    ] {
        let v = parse_json(&classify(&two_node_src, &["--realize"], env), &format!("m06_{tag}"));
        assert_eq!(v["consistent"], true, "m06_{tag}: must be consistent, got {v}");
        assert!(has_type(&v, "#a1", "#G"), "m06_{tag}: must entail :a1 : :G, got {v}");
    }

    // 2. Three root successors (succs.len() == 3 -> canonical clique path
    //    `ht_atmost_initialize_merging_nodes`, kills M07; and with
    //    `KM_ATMOST_ALL_PAIRS=1` also exercises M06!):
    //    Two independent disjunctions each contribute part of the 3-clique clash:
    //      branch_1 on :a1: (¬{:a2} ⊔ :G1)
    //      branch_2 on :a3: ((¬{:a1} ⊓ ¬{:a2}) ⊔ :G2)
    let make_3node = |extra_ax: &str, name: &str| {
        wrap_ont(
            name,
            &format!(
                "  Declaration(Class(:G1)) Declaration(Class(:G2))
  Declaration(ObjectProperty(:r))
  Declaration(NamedIndividual(:x))
  Declaration(NamedIndividual(:a1)) Declaration(NamedIndividual(:a2)) Declaration(NamedIndividual(:a3))
  ObjectPropertyAssertion(:r :x :a1)
  ObjectPropertyAssertion(:r :x :a2)
  ObjectPropertyAssertion(:r :x :a3)
  ClassAssertion(ObjectMaxCardinality(2 :r owl:Thing) :x)
  ClassAssertion(ObjectUnionOf(ObjectComplementOf(ObjectOneOf(:a2)) :G1) :a1)
  ClassAssertion(ObjectUnionOf(
    ObjectIntersectionOf(ObjectComplementOf(ObjectOneOf(:a1)) ObjectComplementOf(ObjectOneOf(:a2)))
    :G2) :a3)
  {extra_ax}"
            ),
        )
    };

    // Subcase (i): kill :G2 -> must backjump past branch_2 to branch_1 (:a1 : :G1)!
    let kill_g2 = make_3node("SubClassOf(:G2 owl:Nothing)", "dedup_3node_kill_g2");
    for (tag, env) in [
        ("canon", &[][..]),
        ("all_pairs", &[("KM_ATMOST_ALL_PAIRS", "1")][..]),
    ] {
        let v = parse_json(&classify(&kill_g2, &["--realize"], env), &format!("m07_g1_{tag}"));
        assert_eq!(v["consistent"], true, "m07_g1_{tag}: must backjump to :G1, got {v}");
        assert!(has_type(&v, "#a1", "#G1"), "m07_g1_{tag}: must entail :a1 : :G1, got {v}");
    }

    // Subcase (ii): kill :G1 -> must keep branch_1 and take :G2 (:a3 : :G2)!
    let kill_g1 = make_3node("SubClassOf(:G1 owl:Nothing)", "dedup_3node_kill_g1");
    for (tag, env) in [
        ("canon", &[][..]),
        ("all_pairs", &[("KM_ATMOST_ALL_PAIRS", "1")][..]),
    ] {
        let v = parse_json(&classify(&kill_g1, &["--realize"], env), &format!("m07_g2_{tag}"));
        assert_eq!(v["consistent"], true, "m07_g2_{tag}: must take :G2, got {v}");
        assert!(has_type(&v, "#a3", "#G2"), "m07_g2_{tag}: must entail :a3 : :G2, got {v}");
    }

    // Subcase (iii): kill both :G1 and :G2 -> INCONSISTENT!
    let kill_both = make_3node(
        "SubClassOf(:G1 owl:Nothing) SubClassOf(:G2 owl:Nothing)",
        "dedup_3node_kill_both",
    );
    let vb = parse_json(&classify(&kill_both, &[], &[]), "m07_both");
    assert_eq!(vb["consistent"], false, "m07_both must be inconsistent");

    // 3. Compact n=128 split clash across two disjunctions + intermediate (P ⊔ Q)
    let split_128 = wrap_ont(
        "dedup_compact_128_split",
        "  Declaration(Class(:A)) Declaration(Class(:G1)) Declaration(Class(:G2))
  Declaration(Class(:C1)) Declaration(Class(:C2)) Declaration(Class(:U))
  Declaration(Class(:P)) Declaration(Class(:Q))
  Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s)) Declaration(ObjectProperty(:t))
  SubObjectPropertyOf(:r :t) SubObjectPropertyOf(:s :t)
  SubClassOf(:C1 :U) SubClassOf(:C2 :U) DisjointClasses(:C1 :C2)
  SubClassOf(:A ObjectUnionOf(:P :Q))
  SubClassOf(:A ObjectIntersectionOf(
    ObjectUnionOf(ObjectMinCardinality(128 :r :C1) :G1)
    ObjectUnionOf(ObjectMinCardinality(4 :s :C2) :G2)
    ObjectMaxCardinality(131 :t :U)))
  SubClassOf(:G2 owl:Nothing)",
    );
    let def = parse_json(&classify(&split_128, &[], &[]), "split128_def");
    let cdg0 = parse_json(
        &classify(&split_128, &[], &[("KM_NO_COMPACT_DISTINCT_GROUPS", "1")]),
        "split128_cdg0",
    );
    assert_cls_equal(&def, &cdg0, "split_128");
    assert!(!unsat_set(&def).contains("http://example.org/a93t#A"));
    assert!(subs_closure(&def).contains(&(
        "http://example.org/a93t#A".to_string(),
        "http://example.org/a93t#G1".to_string(),
    )));
}

#[test]
fn a93_blocking_high_degree_64_128_inverse_nominals_and_backtracking() {
    // 1. Cyclic fan-out >= 64 with depth-2 and depth-3 clashes below blocked candidates
    for n in [63i64, 64, 65, 128] {
        let depth3 = wrap_ont(
            &format!("blk_depth3_{n}"),
            &format!(
                "  Declaration(Class(:A)) Declaration(Class(:B))
  Declaration(Class(:C1)) Declaration(Class(:C2)) Declaration(Class(:C3))
  Declaration(ObjectProperty(:r))
  SubClassOf(:A ObjectMinCardinality({n} :r :B))
  SubClassOf(:B ObjectMinCardinality(2 :r :B))
  SubClassOf(:A ObjectAllValuesFrom(:r :C1))
  SubClassOf(:C1 ObjectAllValuesFrom(:r :C2))
  SubClassOf(:C2 ObjectAllValuesFrom(:r :C3))
  DisjointClasses(:B :C3)"
            ),
        );
        let v = parse_json(&classify(&depth3, &[], &[]), &format!("depth3_{n}"));
        assert!(
            unsat_set(&v).contains("http://example.org/a93t#A"),
            "n={n}: depth-3 clash must make :A unsat"
        );
        assert!(
            !unsat_set(&v).contains("http://example.org/a93t#B"),
            "n={n}: :B alone must stay sat"
        );
    }

    // 2. Inverse role on high-degree blocked/blocker pair: UNSAT vs tree-SAT
    let inv_unsat = wrap_ont(
        "blk_inv_unsat_65",
        "  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C)) Declaration(Class(:D))
  Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:ri))
  InverseObjectProperties(:r :ri)
  SubClassOf(:A ObjectMinCardinality(65 :r :B))
  SubClassOf(:B ObjectIntersectionOf(ObjectMinCardinality(2 :r :B) ObjectAllValuesFrom(:ri :C)))
  SubClassOf(:C ObjectAllValuesFrom(:r :D))
  DisjointClasses(:B :D)",
    );
    let vu = parse_json(&classify(&inv_unsat, &[], &[]), "inv_unsat_65");
    assert!(unsat_set(&vu).contains("http://example.org/a93t#A"));
    assert!(unsat_set(&vu).contains("http://example.org/a93t#B"));

    let inv_sat = wrap_ont(
        "blk_inv_sat_65",
        "  Declaration(Class(:A)) Declaration(Class(:B))
  Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:ri))
  InverseObjectProperties(:r :ri)
  SubClassOf(:B ObjectIntersectionOf(ObjectMinCardinality(65 :r :B) ObjectMaxCardinality(1 :ri :B)))
  SubClassOf(:A :B)",
    );
    let vs = parse_json(&classify(&inv_sat, &[], &[]), "inv_sat_65");
    assert!(unsat_set(&vs).is_empty(), "tree with Max(1 ri B) must be SAT");

    // 3. Nominal inverse-cardinality blocking soundness trap at n=65
    let nom_trap = wrap_ont(
        "blk_nom_trap_65",
        "  Declaration(Class(:A)) Declaration(Class(:B))
  Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:ri)) Declaration(ObjectProperty(:s))
  Declaration(NamedIndividual(:o1))
  InverseObjectProperties(:r :ri)
  ClassAssertion(ObjectMaxCardinality(1 :ri :B) :o1)
  SubClassOf(:B ObjectIntersectionOf(ObjectHasValue(:r :o1) ObjectMinCardinality(65 :s :B)))
  SubClassOf(:A :B)",
    );
    let vn = parse_json(&classify(&nom_trap, &[], &[]), "nom_trap_65");
    assert!(unsat_set(&vn).contains("http://example.org/a93t#A"));
    assert!(unsat_set(&vn).contains("http://example.org/a93t#B"));

    // 4. Stale `last_blocker` across backtracking branches (cand_count >= 64)
    let bt_sat = wrap_ont(
        "blk_bt_stale_65",
        "  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:D))
  Declaration(Class(:G1)) Declaration(Class(:G2))
  Declaration(ObjectProperty(:r))
  SubClassOf(:A ObjectUnionOf(
    ObjectIntersectionOf(ObjectMinCardinality(65 :r :B) :G1)
    ObjectIntersectionOf(ObjectMinCardinality(65 :r :B) :G2)))
  SubClassOf(:B ObjectMinCardinality(2 :r :B))
  SubClassOf(:G1 ObjectAllValuesFrom(:r ObjectAllValuesFrom(:r :D)))
  DisjointClasses(:B :D)",
    );
    let vbt = parse_json(&classify(&bt_sat, &[], &[]), "bt_stale_65");
    assert!(!unsat_set(&vbt).contains("http://example.org/a93t#A"));
    assert!(subs_closure(&vbt).contains(&(
        "http://example.org/a93t#A".to_string(),
        "http://example.org/a93t#G2".to_string(),
    )));
}

#[test]
fn a93_simplification_n64_boundaries_duplicates_functional_and_lenient() {
    let range_64 =
        r#"DatatypeRestriction(xsd:integer xsd:minInclusive "1"^^xsd:integer xsd:maxInclusive "64"^^xsd:integer)"#;
    let range_65 =
        r#"DatatypeRestriction(xsd:integer xsd:minInclusive "0"^^xsd:integer xsd:maxInclusive "64"^^xsd:integer)"#;

    // 0. Direct AST proof of `Ontology::simplify_global_cardinality_bounds` boundaries
    //    (kills M14 `>= cap` and M15 `n+1 >= cap` in <1 ms without triggering CB 64-cover blowup!)
    let simplify_ast = |src: &str| {
        let mut reg = IriRegistry::new();
        let mut ont = parse_axioms(&mut reg, src).unwrap();
        ont.simplify_global_cardinality_bounds(true);
        ont
    };
    let has_bot_rhs = |ont: &kobayashi_marust::frontend::syntax::Ontology| {
        ont.axioms_iter()
            .any(|ax| matches!(ax, Axiom::SubClassOf(_, Concept::Bottom)))
    };
    let has_top_lhs = |ont: &kobayashi_marust::frontend::syntax::Ontology| {
        ont.axioms_iter()
            .any(|ax| matches!(ax, Axiom::SubClassOf(Concept::Top, _)))
    };

    let min_64 = wrap_ont(
        "simp_min64",
        &format!("  Declaration(Class(:A)) Declaration(DataProperty(:p))\n  SubClassOf(:A DataMinCardinality(64 :p {range_64}))"),
    );
    let min_65 = wrap_ont(
        "simp_min65",
        &format!("  Declaration(Class(:A)) Declaration(DataProperty(:p))\n  SubClassOf(:A DataMinCardinality(65 :p {range_64}))"),
    );
    let max_64 = wrap_ont(
        "simp_max64",
        &format!("  Declaration(Class(:A)) Declaration(Class(:W)) Declaration(DataProperty(:p))\n  SubClassOf(DataMaxCardinality(64 :p {range_65}) :A)"),
    );
    let max_65 = wrap_ont(
        "simp_max65",
        &format!("  Declaration(Class(:A)) Declaration(Class(:W)) Declaration(DataProperty(:p))\n  SubClassOf(DataMaxCardinality(65 :p {range_65}) :A)"),
    );
    assert!(!has_bot_rhs(&simplify_ast(&min_64)), "M14: AtLeast(64 on [1..64]) MUST NOT simplify to Bottom");
    assert!(has_bot_rhs(&simplify_ast(&min_65)), "AtLeast(65 on [1..64]) MUST simplify to Bottom");
    assert!(!has_top_lhs(&simplify_ast(&max_64)), "M15: AtMost(64 on [0..64]) MUST NOT simplify to Top");
    assert!(has_top_lhs(&simplify_ast(&max_65)), "AtMost(65 on [0..64]) MUST simplify to Top");

    // 1. End-to-end exact boundaries in `auto` (kills M10 & M16!) and simplified cases in `nosym`
    let w_a = (
        "http://example.org/a93t#W".to_string(),
        "http://example.org/a93t#A".to_string(),
    );
    // Use xsd:byte (size 256) with n=256 (SAT, kills M16!) vs n=257 (UNSAT, kills M10!) in auto:
    let byte_256 = wrap_ont(
        "simp_byte_256",
        "  Declaration(Class(:A)) Declaration(DataProperty(:p))
  DataPropertyRange(:p xsd:byte)
  SubClassOf(:A DataMinCardinality(256 :p rdfs:Literal))",
    );
    let byte_257 = wrap_ont(
        "simp_byte_257",
        "  Declaration(Class(:A)) Declaration(DataProperty(:p))
  DataPropertyRange(:p xsd:byte)
  SubClassOf(:A DataMinCardinality(257 :p rdfs:Literal))",
    );
    assert!(
        !unsat_set(&parse_json(&classify(&byte_256, &[], &[]), "byte256_auto"))
            .contains("http://example.org/a93t#A"),
        "M16: DataMinCardinality(256 :p xsd:byte) MUST remain SAT in auto"
    );
    assert!(
        !unsat_set(&parse_json(&classify(&min_64, &[], &[]), "min64_auto"))
            .contains("http://example.org/a93t#A"),
        "M16: DataMinCardinality(64 on [1..64]) MUST remain SAT in auto"
    );
    for (tag, env) in [("auto", &[][..]), ("nosym", &[("KM_NO_SYMBOLIC_SOURCE_BRIDGE", "1")][..])] {
        assert!(
            unsat_set(&parse_json(&classify(&min_65, &[], env), &format!("min65_{tag}")))
                .contains("http://example.org/a93t#A"),
            "{tag}: DataMinCardinality(65 on [1..64]) MUST be UNSAT"
        );
        assert!(
            subs_closure(&parse_json(&classify(&max_65, &[], env), &format!("max65_{tag}")))
                .contains(&w_a),
            "{tag}: DataMaxCardinality(65 on [0..64]) MUST be a tautology (W <= A)"
        );
        assert!(
            unsat_set(&parse_json(&classify(&byte_257, &[], env), &format!("byte257_{tag}")))
                .contains("http://example.org/a93t#A"),
            "{tag}: DataMinCardinality(257 :p xsd:byte) must be UNSAT"
        );
        let empty_r = wrap_ont(
            "simp_empty",
            r#"  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(DataProperty(:p))
  SubClassOf(:A DataMinCardinality(64 :p DatatypeRestriction(xsd:integer xsd:minInclusive "5"^^xsd:integer xsd:maxInclusive "4"^^xsd:integer)))
  SubClassOf(:B DataMinCardinality(64 :p DataComplementOf(rdfs:Literal)))"#,
        );
        let ve = parse_json(&classify(&empty_r, &[], env), &format!("empty_{tag}"));
        assert!(unsat_set(&ve).contains("http://example.org/a93t#A"));
        assert!(unsat_set(&ve).contains("http://example.org/a93t#B"));
    }

    // 2. DataOneOf with duplicate literals of equal value: 64 distinct values written as 70 literals
    let mut lits: Vec<String> = (0..64).map(|i| format!(r#""{i}"^^xsd:int"#)).collect();
    lits.extend([
        r#""00"^^xsd:int"#.into(),
        r#""+0"^^xsd:integer"#.into(),
        r#""0.0"^^xsd:decimal"#.into(),
        r#""01"^^xsd:int"#.into(),
        r#""1.0"^^xsd:decimal"#.into(),
        r#""2/1"^^owl:rational"#.into(),
    ]);
    let oneof = format!("DataOneOf({})", lits.join(" "));
    let oneof_64 = wrap_ont(
        "simp_oneof_64",
        &format!("  Declaration(Class(:A)) Declaration(Class(:W)) Declaration(DataProperty(:p))\n  SubClassOf(:A DataMinCardinality(64 :p {oneof}))"),
    );
    let oneof_65 = wrap_ont(
        "simp_oneof_65",
        &format!("  Declaration(Class(:A)) Declaration(Class(:W)) Declaration(DataProperty(:p))\n  SubClassOf(:A DataMinCardinality(65 :p {oneof}))"),
    );
    assert!(!has_bot_rhs(&simplify_ast(&oneof_64)), "DataOneOf(64 distinct) AtLeast(64) must not simplify to Bot");
    assert!(has_bot_rhs(&simplify_ast(&oneof_65)), "DataOneOf(64 distinct) AtLeast(65) must simplify to Bot");
    assert!(!unsat_set(&parse_json(&classify(&oneof_64, &[], &[]), "oneof64")).contains("http://example.org/a93t#A"));
    assert!(unsat_set(&parse_json(&classify(&oneof_65, &[], &[]), "oneof65")).contains("http://example.org/a93t#A"));

    // 3. Second-axiom range restriction & super-property range ([10..73] -> exact size 64)
    let two_range_64 = wrap_ont(
        "simp_two_range_64",
        r#"  Declaration(Class(:A)) Declaration(DataProperty(:p)) Declaration(DataProperty(:q))
  SubDataPropertyOf(:p :q)
  DataPropertyRange(:p DatatypeRestriction(xsd:integer xsd:minInclusive "10"^^xsd:integer))
  DataPropertyRange(:q DatatypeRestriction(xsd:integer xsd:maxInclusive "73"^^xsd:integer))
  SubClassOf(:A DataMinCardinality(64 :p rdfs:Literal))"#,
    );
    let two_range_65 = wrap_ont(
        "simp_two_range_65",
        r#"  Declaration(Class(:A)) Declaration(DataProperty(:p)) Declaration(DataProperty(:q))
  SubDataPropertyOf(:p :q)
  DataPropertyRange(:p DatatypeRestriction(xsd:integer xsd:minInclusive "10"^^xsd:integer))
  DataPropertyRange(:q DatatypeRestriction(xsd:integer xsd:maxInclusive "73"^^xsd:integer))
  SubClassOf(:A DataMinCardinality(65 :p rdfs:Literal))"#,
    );
    assert!(!has_bot_rhs(&simplify_ast(&two_range_64)));
    assert!(has_bot_rhs(&simplify_ast(&two_range_65)));
    assert!(!unsat_set(&parse_json(&classify(&two_range_64, &[], &[]), "two_range_64")).contains("http://example.org/a93t#A"));
    assert!(unsat_set(&parse_json(&classify(&two_range_65, &[], &[]), "two_range_65")).contains("http://example.org/a93t#A"));

    // 4. Functional super/sub/inverse roles (object & data) — kills M11 and traps false-functional bugs
    let func_cases: &[(&str, &str, bool)] = &[
        (
            "func_super_obj",
            "Declaration(Class(:A)) Declaration(Class(:C)) Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s))
             SubObjectPropertyOf(:r :s) FunctionalObjectProperty(:s)
             SubClassOf(:A ObjectMinCardinality(64 :r :C))",
            true,
        ),
        (
            "func_sub_obj_not_func",
            "Declaration(Class(:A)) Declaration(Class(:C)) Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s))
             SubObjectPropertyOf(:r :s) FunctionalObjectProperty(:r)
             SubClassOf(:A ObjectMinCardinality(64 :s :C))",
            false,
        ),
        (
            "invfunc_dir_not_func",
            "Declaration(Class(:A)) Declaration(Class(:C)) Declaration(ObjectProperty(:r))
             InverseFunctionalObjectProperty(:r)
             SubClassOf(:A ObjectMinCardinality(64 :r :C))",
            false,
        ),
        (
            "invfunc_inv_is_func",
            "Declaration(Class(:A)) Declaration(Class(:C)) Declaration(ObjectProperty(:r))
             InverseFunctionalObjectProperty(:r)
             SubClassOf(:A ObjectMinCardinality(64 ObjectInverseOf(:r) :C))",
            true,
        ),
        (
            "func_super_data",
            "Declaration(Class(:A)) Declaration(DataProperty(:p)) Declaration(DataProperty(:q))
             SubDataPropertyOf(:p :q) FunctionalDataProperty(:q)
             SubClassOf(:A DataMinCardinality(64 :p xsd:integer))",
            true,
        ),
        (
            "func_sub_data_not_func",
            "Declaration(Class(:A)) Declaration(DataProperty(:p)) Declaration(DataProperty(:q))
             SubDataPropertyOf(:p :q) FunctionalDataProperty(:p)
             SubClassOf(:A DataMinCardinality(64 :q xsd:integer))",
            false,
        ),
    ];
    for &(name, body, expect_unsat) in func_cases {
        let src = wrap_ont(name, body);
        for (tag, env) in [("auto", &[][..]), ("nosym", &[("KM_NO_SYMBOLIC_SOURCE_BRIDGE", "1")][..])] {
            let v = parse_json(&classify(&src, &[], env), &format!("{name}_{tag}"));
            assert_eq!(
                unsat_set(&v).contains("http://example.org/a93t#A"),
                expect_unsat,
                "{name}_{tag}: unexpected unsat={:?}",
                unsat_set(&v)
            );
        }
    }

    // 5. Unknown datatype (--unknown-datatypes=free) & --lenient dropped non-simple functional role
    let unk_src = wrap_ont(
        "simp_unk_dt",
        "  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C))
  Declaration(DataProperty(:p1)) Declaration(DataProperty(:p2)) Declaration(DataProperty(:p3))
  Declaration(Datatype(:CustomDT))
  DataPropertyRange(:p1 :CustomDT)
  DataPropertyRange(:p2 DataIntersectionOf(xsd:byte :CustomDT))
  DataPropertyRange(:p3 DataUnionOf(xsd:byte :CustomDT))
  SubClassOf(:A DataMinCardinality(257 :p1 rdfs:Literal))
  SubClassOf(:B DataMinCardinality(257 :p2 rdfs:Literal))
  SubClassOf(:C DataMinCardinality(257 :p3 rdfs:Literal))",
    );
    let vu = parse_json(
        &classify(&unk_src, &["--lenient", "--unknown-datatypes=free"], &[]),
        "unk_dt",
    );
    assert!(!unsat_set(&vu).contains("http://example.org/a93t#A"), ":CustomDT is unbounded");
    assert!(unsat_set(&vu).contains("http://example.org/a93t#B"), "byte ∩ :CustomDT <= 256");
    assert!(!unsat_set(&vu).contains("http://example.org/a93t#C"), "byte ∪ :CustomDT is unbounded");

    let lenient_nonsimple = wrap_ont(
        "simp_lenient_nonsimple",
        "  Declaration(Class(:A)) Declaration(ObjectProperty(:r))
  TransitiveObjectProperty(:r)
  FunctionalObjectProperty(:r)
  SubClassOf(:A ObjectMinCardinality(257 :r owl:Thing))",
    );
    let vl = parse_json(
        &classify(&lenient_nonsimple, &["--lenient", "--unknown-datatypes=free"], &[]),
        "lenient_nonsimple",
    );
    assert!(
        !unsat_set(&vl).contains("http://example.org/a93t#A"),
        "--lenient drops non-simple Functional/MinCard, so :A must remain SAT"
    );
}

#[test]
fn a93_memory_budget_invariance_and_multithread_refusals() {
    // 1. Answer invariance across budgets: two rc=0 answers must be identical;
    //    every rc=3 refusal must have empty stdout and informative stderr.
    let inv_src = wrap_ont(
        "budget_inv_256",
        "  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C))
  Declaration(ObjectProperty(:r))
  SubClassOf(:A ObjectIntersectionOf(ObjectMinCardinality(256 :r :C) ObjectMaxCardinality(255 :r :C)))
  SubClassOf(:B ObjectMinCardinality(256 :r :C))",
    );
    let mut ref_ans: Option<serde_json::Value> = None;
    for mb in ["8", "32", "128", "512", "2048"] {
        let out = classify(
            &inv_src,
            &[],
            &[
                ("KM_NO_SYMBOLIC_SOURCE_BRIDGE", "1"),
                ("KM_EXPANSION_BUDGET_MB", mb),
            ],
        );
        match out.status.code() {
            Some(0) => {
                let v = parse_json(&out, &format!("inv_mb_{mb}"));
                if let Some(prev) = &ref_ans {
                    assert_cls_equal(prev, &v, &format!("inv_mb_{mb}"));
                } else {
                    ref_ans = Some(v);
                }
            }
            Some(3) => {
                assert!(out.stdout.is_empty(), "mb={mb}: rc=3 must have empty stdout");
                let err = String::from_utf8_lossy(&out.stderr);
                assert!(err.contains("256") && err.contains("memory budget"), "mb={mb}: bad stderr: {err}");
            }
            other => panic!("mb={mb}: unexpected rc={other:?} stderr={}", String::from_utf8_lossy(&out.stderr)),
        }
    }
    assert!(ref_ans.is_some(), "2048 MiB budget must solve n=256");

    // 2. Multi-thread refusal messages from every thread count (T x W)
    let mut body = String::from("  Declaration(ObjectProperty(:r))\n");
    for i in 0..8 {
        body.push_str(&format!(
            "  Declaration(Class(:S{i})) Declaration(NamedIndividual(:o{i}))\n"
        ));
        let card = if i == 5 { 500_000 } else { 2 };
        body.push_str(&format!(
            "  SubClassOf(:S{i} ObjectIntersectionOf(ObjectOneOf(:o{i}) ObjectMinCardinality({card} :r owl:Thing)))\n"
        ));
    }
    let mt_src = wrap_ont("mt_refusal_8subj", &body);
    for t in ["1", "2", "4"] {
        for w in ["1", "2", "4"] {
            let out = classify(
                &mt_src,
                &[],
                &[
                    ("KM_THREADS", t),
                    ("KM_BRIDGE_SUBJECT_WORKERS", w),
                    ("KM_SYMBOLIC_SOURCE_BRIDGE", "1"),
                ],
            );
            assert_eq!(out.status.code(), Some(3), "T={t} W={w}: expected rc=3");
            assert!(out.stdout.is_empty(), "T={t} W={w}: stdout must be empty");
            let err = String::from_utf8_lossy(&out.stderr);
            assert!(
                err.contains("500000") && err.contains("memory budget"),
                "T={t} W={w}: missing cardinality/budget in stderr: {err}"
            );
        }
    }
}
