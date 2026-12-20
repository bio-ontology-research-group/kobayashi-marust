//! Regression tests for ORE 2015 release 2.1.0/2.1.1 regressions (agent a76).
//!
//! Each test constructs a small, self-contained OWL 2 DL ontology in a unique
//! scratch path under `std::env::temp_dir()` and checks exact consistency,
//! unsatisfiable class set, and transitive subsumption closure across routes.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

type Answer = (bool, BTreeSet<(String, String)>, BTreeSet<String>);

static COUNTER: AtomicUsize = AtomicUsize::new(0);

struct TempOfn(PathBuf);

impl TempOfn {
    fn new(tag: &str, body: &str) -> Self {
        let n = COUNTER.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "km_release211_a76_{}_{}_{}.ofn",
            tag,
            std::process::id(),
            n
        ));
        std::fs::write(&path, body).expect("write temp ofn");
        Self(path)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempOfn {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

fn short_name(raw: &str) -> String {
    let trimmed = raw.trim_start_matches('<').trim_end_matches('>');
    if let Some((_, local)) = trimmed.rsplit_once('#') {
        local.to_string()
    } else {
        trimmed.trim_start_matches(':').to_string()
    }
}

fn transitive_closure(
    edges: &[(String, String)],
    unsat: &BTreeSet<String>,
) -> BTreeSet<(String, String)> {
    let mut up: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut nodes: BTreeSet<String> = BTreeSet::new();
    for (a, b) in edges {
        if a == b || a == "Thing" || b == "Thing" || a == "Nothing" || b == "Nothing" {
            continue;
        }
        if unsat.contains(a) || unsat.contains(b) {
            continue;
        }
        up.entry(a.clone()).or_default().push(b.clone());
        nodes.insert(a.clone());
        nodes.insert(b.clone());
    }
    let mut closed = BTreeSet::new();
    for c in nodes {
        let mut seen = BTreeSet::new();
        let mut stack = vec![c.clone()];
        seen.insert(c.clone());
        while let Some(cur) = stack.pop() {
            if let Some(parents) = up.get(&cur) {
                for p in parents {
                    if seen.insert(p.clone()) {
                        stack.push(p.clone());
                    }
                }
            }
        }
        seen.remove(&c);
        for p in seen {
            closed.insert((c.clone(), p));
        }
    }
    closed
}

fn normalise(value: &serde_json::Value) -> Answer {
    let consistent = value["consistent"].as_bool().unwrap();
    if !consistent {
        return (false, BTreeSet::new(), BTreeSet::new());
    }
    let unsat: BTreeSet<String> = value["unsatisfiable"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| short_name(v.as_str().unwrap()))
        .filter(|s| s != "Thing" && s != "Nothing")
        .collect();
    let edges: Vec<(String, String)> = value["subsumptions"]
        .as_array()
        .unwrap()
        .iter()
        .map(|pair| {
            let arr = pair.as_array().unwrap();
            (
                short_name(arr[0].as_str().unwrap()),
                short_name(arr[1].as_str().unwrap()),
            )
        })
        .collect();
    let subs = transitive_closure(&edges, &unsat);
    (true, subs, unsat)
}

fn classify_ofn(name: &str, body: &str, env: &[(&str, &str)]) -> Answer {
    let f = TempOfn::new(name, body);
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_km"));
    for (k, _) in std::env::vars() {
        if k.starts_with("KM_") {
            cmd.env_remove(k);
        }
    }
    cmd.env("KM_JSON_GRAPH_EDGES", "1");
    cmd.env("KM_THREADS", "1");
    for (k, v) in env {
        cmd.env(k, v);
    }
    cmd.arg("classify").arg(f.path());
    let out = cmd.output().expect("run km classify");
    assert!(
        out.status.success(),
        "{name} ({env:?}) failed with {:?}: {}",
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
    normalise(&val)
}

fn build_nested_empty_refutation_ontology(
    range_on_r3: bool,
    with_abox: bool,
    num_unrelated_or: usize,
) -> String {
    let mut s = String::from(
        "Prefix(:=<http://example.org/a76#>)\n\
         Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n\
         Ontology(<http://example.org/a76>\n\
           Declaration(Class(:Target))\n\
           Declaration(Class(:Block))\n\
           Declaration(Class(:Seed))\n\
           Declaration(Class(:Good))\n\
           Declaration(Class(:R1))\n\
           Declaration(Class(:R2))\n\
           Declaration(Class(:R3))\n\
           Declaration(ObjectProperty(:r1))\n\
           Declaration(ObjectProperty(:r2))\n\
           Declaration(ObjectProperty(:r3))\n\
           ObjectPropertyRange(:r1 :R1)\n\
           ObjectPropertyRange(:r2 :R2)\n",
    );
    if range_on_r3 {
        s.push_str("  ObjectPropertyRange(:r3 :R3)\n");
    }
    // EquivalentClasses(:Target, ∀r1.R1 ⊓ ∀r2.R2 ⊓ ∀r3.R3) forces the
    // nested disjunction `owl:Thing ⊑ Target ⊔ (∃r1.¬R1 ⊔ ∃r2.¬R2 ⊔ ∃r3.¬R3)`
    // onto every node. When all three ranges hold, each inner disjunct clashes
    // unconditionally with an empty filtered DDB refutation; inductive
    // empty-alternative witnesses prove the inner disjuncts and then the
    // nested disjunction unsatisfiable, avoiding 2^N chronological backtracking
    // over the unrelated disjunctions below.
    s.push_str(
        "  EquivalentClasses(:Target ObjectIntersectionOf(\
             ObjectAllValuesFrom(:r1 :R1) \
             ObjectAllValuesFrom(:r2 :R2) \
             ObjectAllValuesFrom(:r3 :R3)))\n\
           DisjointClasses(:Target :Block)\n\
           SubClassOf(:Good :Seed)\n",
    );
    for i in 0..num_unrelated_or {
        s.push_str(&format!(
            "  Declaration(Class(:P{i}))\n\
               Declaration(Class(:Q{i}))\n\
               SubClassOf(:Seed ObjectUnionOf(:P{i} :Q{i}))\n"
        ));
    }
    if with_abox {
        s.push_str(
            "  Declaration(NamedIndividual(:a1))\n\
               ClassAssertion(:Seed :a1)\n\
               ClassAssertion(:Block :a1)\n",
        );
    } else {
        s.push_str(
            "  Declaration(Class(:Bad))\n\
               SubClassOf(:Bad :Seed)\n\
               SubClassOf(:Bad :Block)\n",
        );
    }
    s.push_str(")\n");
    s
}

/// Regression for ore_ont_1123: nested empty-stored-refutation disjunctions
/// inside `native_nominal_consistency` behind 24 unrelated disjunctions must
/// prove inconsistency quickly without chronological blow-up.
#[test]
fn ore1123_nested_empty_refutation_inconsistent_abox() {
    let ofn = build_nested_empty_refutation_ontology(true, true, 24);
    for env in [
        &[][..],
        &[("KM_ROUTE", "ht_bridge"), ("KM_BRIDGE_PROBE_BUDGET_S", "10")][..],
    ] {
        let (cons, _, _) = classify_ofn("ore1123_inconsistent", &ofn, env);
        assert!(!cons, "expected inconsistent ontology for env={env:?}");
    }
}

/// Soundness control for ore_ont_1123: dropping `Range(r3, R3)` makes the
/// third inner disjunct `∃r3.¬R3` satisfiable, so the ontology is consistent
/// and witness probing must NOT falsely refute `¬Target`.
#[test]
fn ore1123_nested_empty_refutation_satisfiable_control() {
    let ofn = build_nested_empty_refutation_ontology(false, true, 10);
    for env in [
        &[][..],
        &[("KM_ROUTE", "ht_bridge"), ("KM_BRIDGE_PROBE_BUDGET_S", "10")][..],
    ] {
        let (cons, subs, unsat) = classify_ofn("ore1123_sat_control", &ofn, env);
        assert!(cons, "expected consistent ontology for env={env:?}");
        assert!(
            unsat.is_empty(),
            "expected no unsatisfiable classes for env={env:?}, got {unsat:?}"
        );
        assert!(
            !subs.contains(&("Good".into(), "Target".into())),
            "Good must not be subsumed by Target without Range(r3, R3)"
        );
    }
}

/// TBox-only variant of the ore_ont_1123 motif: `Bad` is unsatisfiable behind
/// 24 unrelated disjunctions while `Good ⊑ Target` holds and the ontology is
/// consistent.
#[test]
fn ore1123_nested_empty_refutation_tbox_unsat_class() {
    let ofn = build_nested_empty_refutation_ontology(true, false, 24);
    for env in [
        &[][..],
        &[("KM_ROUTE", "ht_bridge"), ("KM_BRIDGE_PROBE_BUDGET_S", "10")][..],
    ] {
        let (cons, subs, unsat) = classify_ofn("ore1123_tbox", &ofn, env);
        assert!(cons, "expected consistent TBox ontology for env={env:?}");
        assert_eq!(
            unsat,
            BTreeSet::from(["Bad".to_string(), "Block".to_string()]),
            "unexpected unsat classes for env={env:?}"
        );
        assert!(
            subs.contains(&("Good".into(), "Target".into())),
            "expected Good <= Target for env={env:?}, got {subs:?}"
        );
    }
}
