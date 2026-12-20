//! Adversarial review regression tests for release 2.1.1 fixes F11 (758a16925)
//! and F12 (200502788), authored by reviewer agent a81.
//!
//! Structure:
//! - F11 blocker witnesses (`f11_blocker_*`): assert the exact OWL 2 DL Direct
//!   Semantics answers (verified against HermiT 1.4.5.519, JFact, Konclude 1138,
//!   and KM base b94dd091a). These FAIL on buggy F11 commit `758a16925` / HEAD
//!   `200502788` because `verify_empty_alternative_operand_in_env` resets its
//!   probe environment with `initialize_nominals = false` while allocating the
//!   fresh query root at `next_indi_id = 0`, colliding with the first named
//!   individual's `nominal_id = -0 = 0` (`bridge.rs:6880,9751,9782,9887`;
//!   `u08.rs:5228,5405`) and falsely certifying satisfiable `¬{n0}` operands as
//!   globally unsatisfiable. They PASS once F11 is fixed (and on base b94dd091a).
//! - F11 non-regression controls and F12 soundness / base-bug-fix / mutant-killer
//!   tests: verify exact OWL 2 DL answers across `auto`, `ht_bridge`,
//!   `KM_SAT_PRED_VERIFY_SHUFFLE=7`, and `KM_BRIDGE_NO_SATURATION=1`, and assert
//!   that F12's backward-link repair and DP-3 Case (e) actually fire with zero
//!   insufficient subjects on Case-(e)-exercising Horn-SRIF inputs.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

type Answer = (bool, BTreeSet<(String, String)>, BTreeSet<String>);
type RealizeAnswer = (
    bool,
    BTreeSet<(String, String)>,
    BTreeSet<String>,
    BTreeSet<(String, String)>,
);

static COUNTER: AtomicUsize = AtomicUsize::new(0);

struct TempOfn(PathBuf);

impl TempOfn {
    fn new(tag: &str, body: &str) -> Self {
        let n = COUNTER.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "km_release211_a81_{}_{}_{}.ofn",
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
    let mut edges: Vec<(String, String)> = Vec::new();
    if let Some(arr) = value["subsumptions"].as_array() {
        for pair in arr {
            let p = pair.as_array().unwrap();
            edges.push((
                short_name(p[0].as_str().unwrap()),
                short_name(p[1].as_str().unwrap()),
            ));
        }
    } else if let Some(obj) = value["subsumptions"].as_object() {
        for (a, bs) in obj {
            let sa = short_name(a);
            for b in bs.as_array().unwrap() {
                edges.push((sa.clone(), short_name(b.as_str().unwrap())));
            }
        }
    }
    let subs = transitive_closure(&edges, &unsat);
    (true, subs, unsat)
}

fn normalise_types(value: &serde_json::Value) -> BTreeSet<(String, String)> {
    let mut types = BTreeSet::new();
    if let Some(arr) = value.get("types").and_then(|v| v.as_array()) {
        for pair in arr {
            if let Some(p) = pair.as_array() {
                if p.len() == 2 {
                    let i = short_name(p[0].as_str().unwrap());
                    let c = short_name(p[1].as_str().unwrap());
                    if c != "Thing" && c != "Nothing" {
                        types.insert((i, c));
                    }
                }
            }
        }
    } else if let Some(obj) = value.get("types").and_then(|v| v.as_object()) {
        for (ind, clss) in obj {
            let si = short_name(ind);
            for c in clss.as_array().unwrap() {
                let sc = short_name(c.as_str().unwrap());
                if sc != "Thing" && sc != "Nothing" {
                    types.insert((si.clone(), sc));
                }
            }
        }
    }
    types
}

fn run_km_raw(
    name: &str,
    body: &str,
    extra_args: &[&str],
    env: &[(&str, &str)],
) -> (serde_json::Value, String) {
    let f = TempOfn::new(name, body);
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_km"));
    for (k, _) in std::env::vars() {
        if k.starts_with("KM_") {
            cmd.env_remove(k);
        }
    }
    if !extra_args.contains(&"--realize") {
        cmd.env("KM_JSON_GRAPH_EDGES", "1");
    }
    cmd.env("KM_THREADS", "1");
    for (k, v) in env {
        cmd.env(k, v);
    }
    cmd.arg("classify");
    for a in extra_args {
        cmd.arg(a);
    }
    cmd.arg(f.path());
    let out = cmd.output().expect("run km classify");
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    assert!(
        out.status.success(),
        "{name} ({extra_args:?}, {env:?}) failed with {:?}: {stderr}",
        out.status.code()
    );
    let val: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap_or_else(|e| {
        panic!(
            "{name}: invalid JSON ({e}): {}",
            String::from_utf8_lossy(&out.stdout)
        )
    });
    assert_eq!(val["dropped"], 0, "{name}: unexpected dropped axioms: {val}");
    (val, stderr)
}

fn classify_ofn(name: &str, body: &str, env: &[(&str, &str)]) -> Answer {
    let (val, _) = run_km_raw(name, body, &[], env);
    normalise(&val)
}

fn realize_ofn(name: &str, body: &str, extra_args: &[&str], env: &[(&str, &str)]) -> RealizeAnswer {
    let mut args: Vec<&str> = extra_args.to_vec();
    args.push("--realize");
    let (val, _) = run_km_raw(name, body, &args, env);
    let (cons, subs, unsat) = normalise(&val);
    let types = if cons {
        normalise_types(&val)
    } else {
        BTreeSet::new()
    };
    (cons, subs, unsat, types)
}

fn pair_set(pairs: &[(&str, &str)]) -> BTreeSet<(String, String)> {
    pairs
        .iter()
        .map(|(a, b)| ((*a).to_string(), (*b).to_string()))
        .collect()
}

fn name_set(names: &[&str]) -> BTreeSet<String> {
    names.iter().map(|s| (*s).to_string()).collect()
}

// ============================================================================
// PART 1: F11 (758a16925) SOUNDNESS BLOCKER WITNESSES
// ============================================================================

const F11_MIN_6AX: &str = r#"Prefix(:=<http://example.org/f11#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/f11>
  Declaration(Class(:B))
  Declaration(Class(:C))
  Declaration(Class(:R0))
  Declaration(Class(:Target))
  Declaration(ObjectProperty(:r0))
  Declaration(NamedIndividual(:n0))
  Declaration(NamedIndividual(:n3))
  Declaration(NamedIndividual(:n4))
  ObjectPropertyRange(:r0 :R0)
  EquivalentClasses(:Target ObjectIntersectionOf(ObjectAllValuesFrom(:r0 :R0) ObjectComplementOf(ObjectOneOf(:n0))))
  SubClassOf(:Target ObjectHasValue(:r0 :n3))
  SubClassOf(:Target ObjectComplementOf(:R0))
  ClassAssertion(:C :n3)
  ClassAssertion(:B :n4)
)
"#;

const F11_MIN_7AX: &str = r#"Prefix(:=<http://example.org/f11#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/f11>
  Declaration(Class(:B))
  Declaration(Class(:Block))
  Declaration(Class(:C))
  Declaration(Class(:D))
  Declaration(Class(:R0))
  Declaration(Class(:R1))
  Declaration(Class(:Target))
  Declaration(ObjectProperty(:r0))
  Declaration(ObjectProperty(:r1))
  Declaration(NamedIndividual(:n0))
  Declaration(NamedIndividual(:n3))
  Declaration(NamedIndividual(:n4))
  ObjectPropertyRange(:r0 :R0)
  ObjectPropertyRange(:r1 :R1)
  EquivalentClasses(:Target ObjectIntersectionOf(ObjectAllValuesFrom(:r0 :R0) ObjectAllValuesFrom(:r1 :R1) ObjectComplementOf(ObjectOneOf(:n0))))
  SubClassOf(:Target ObjectHasValue(:r0 :n3))
  SubClassOf(:Target ObjectIntersectionOf(:D ObjectComplementOf(:R0)))
  ClassAssertion(:C :n3)
  ClassAssertion(:B :n4)
)
"#;

const F11_ORIG_FUZZ_S04_0607: &str = r#"Prefix(:=<http://example.org/f11#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/f11>
  Declaration(Class(:A))
  Declaration(Class(:B))
  Declaration(Class(:Block))
  Declaration(Class(:C))
  Declaration(Class(:D))
  Declaration(Class(:R0))
  Declaration(Class(:R1))
  Declaration(Class(:Seed))
  Declaration(Class(:Target))
  Declaration(Class(:Up0))
  Declaration(Class(:Up1))
  Declaration(Class(:Up2))
  Declaration(Class(:Up3))
  Declaration(Class(:Up4))
  Declaration(Class(:Up5))
  Declaration(Class(:Uq0))
  Declaration(Class(:Uq1))
  Declaration(Class(:Uq2))
  Declaration(Class(:Uq3))
  Declaration(Class(:Uq4))
  Declaration(Class(:Uq5))
  Declaration(ObjectProperty(:p))
  Declaration(ObjectProperty(:q))
  Declaration(ObjectProperty(:r0))
  Declaration(ObjectProperty(:r1))
  Declaration(NamedIndividual(:n0))
  Declaration(NamedIndividual(:n1))
  Declaration(NamedIndividual(:n2))
  Declaration(NamedIndividual(:n3))
  Declaration(NamedIndividual(:n4))
  ObjectPropertyRange(:r0 :R0)
  ObjectPropertyRange(:r1 :R1)
  EquivalentClasses(:Target ObjectIntersectionOf(ObjectAllValuesFrom(:r0 :R0) ObjectAllValuesFrom(:r1 :R1) ObjectComplementOf(ObjectOneOf(:n0))))
  DisjointClasses(:Target :Block)
  SubClassOf(:A ObjectUnionOf(ObjectOneOf(:n0) :B))
  SubClassOf(:Seed ObjectUnionOf(:A :C))
  SubClassOf(:Target ObjectHasValue(:r0 :n3))
  SubClassOf(:Block :R0)
  SubClassOf(:Block ObjectComplementOf(:R0))
  SubClassOf(:Seed ObjectComplementOf(:Block))
  SubClassOf(:C :R1)
  SubClassOf(:Target ObjectIntersectionOf(:D ObjectComplementOf(:R0)))
  ClassAssertion(:Seed :n0)
  ClassAssertion(:A :n1)
  ClassAssertion(:B :n2)
  ClassAssertion(:C :n3)
  ClassAssertion(:B :n4)
  SubClassOf(:Seed ObjectUnionOf(:Up0 :Uq0))
  SubClassOf(:Seed ObjectUnionOf(:Up1 :Uq1))
  SubClassOf(:Up1 ObjectComplementOf(:Uq1))
  SubClassOf(:Seed ObjectUnionOf(:Up2 :Uq2))
  SubClassOf(:Up2 ObjectComplementOf(:Uq2))
  SubClassOf(:Seed ObjectUnionOf(:Up3 :Uq3))
  SubClassOf(:Seed ObjectUnionOf(:Up4 :Uq4))
  SubClassOf(:Seed ObjectUnionOf(:Up5 :Uq5))
)
"#;

const F11_FALSE_INCONSISTENT_7AX: &str = r#"Prefix(:=<http://example.org/f11#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/f11>
  Declaration(Class(:B))
  Declaration(Class(:C))
  Declaration(Class(:R0))
  Declaration(Class(:Target))
  Declaration(ObjectProperty(:r0))
  Declaration(NamedIndividual(:n0))
  Declaration(NamedIndividual(:n3))
  Declaration(NamedIndividual(:n4))
  ObjectPropertyRange(:r0 :R0)
  EquivalentClasses(:Target ObjectIntersectionOf(ObjectAllValuesFrom(:r0 :R0) ObjectComplementOf(ObjectOneOf(:n0))))
  SubClassOf(:Target ObjectHasValue(:r0 :n3))
  SubClassOf(:Target ObjectComplementOf(:R0))
  ClassAssertion(:C :n3)
  ClassAssertion(:B :n4)
  DisjointClasses(:B :C)
)
"#;

#[test]
fn f11_blocker_7ax_false_inconsistency() {
    // Ground truth (HermiT 1.4.5.519, JFact, Konclude 1138, KM base b94dd091a,
    // and OWL 2 Direct Semantics model Delta={0,1}, n0=n3=0, n4=1, r0={(1,0)},
    // R0={0}, C={0}, B={1}, Target={1}): CONSISTENT with unsat=[], subs={(B,Target),(R0,C)}.
    // Buggy F11 (758a16925) falsely reports consistent=false (#INCONSISTENT).
    let expected_subs = pair_set(&[("B", "Target"), ("R0", "C")]);
    let expected_unsat = name_set(&[]);
    for (tag, args, env) in [
        ("auto", &[][..], &[("KM_ROUTE", "auto")][..]),
        ("ht", &[][..], &[("KM_ROUTE", "ht_bridge")][..]),
        ("lenient", &["--lenient"][..], &[("KM_ROUTE", "auto")][..]),
    ] {
        let (val, _) = run_km_raw(&format!("f11_incons_{tag}"), F11_FALSE_INCONSISTENT_7AX, args, env);
        let (cons, subs, unsat) = normalise(&val);
        assert!(cons, "f11_incons_{tag} MUST be consistent");
        assert_eq!(unsat, expected_unsat, "f11_incons_{tag} unsat mismatch");
        assert_eq!(subs, expected_subs, "f11_incons_{tag} subs mismatch");
    }
}

#[test]
fn f11_blocker_6ax_nominal_id_zero_collision() {
    // Ground truth (HermiT 1.4.5.519, JFact, KM base b94dd091a, OWL 2 Direct Semantics):
    // Model Delta={0,1}, n0=n3=0, n4=1, r0={(1,0)}, R0={0}, C={0}, B={1}, Target={1}
    // refutes B <= C, C <= B, R0 <= B, B(n0), B(n3), C(n4).
    let expected_subs = pair_set(&[("R0", "C")]);
    let expected_unsat = name_set(&[]);
    let expected_types = pair_set(&[("n0", "C"), ("n3", "C"), ("n4", "B")]);

    for (tag, args, env) in [
        ("auto", &[][..], &[("KM_ROUTE", "auto")][..]),
        ("ht", &[][..], &[("KM_ROUTE", "ht_bridge")][..]),
        ("lenient", &["--lenient"][..], &[("KM_ROUTE", "auto")][..]),
        (
            "ht_nosat",
            &[][..],
            &[("KM_ROUTE", "ht_bridge"), ("KM_BRIDGE_NO_SATURATION", "1")][..],
        ),
        (
            "ht_noleaf",
            &[][..],
            &[
                ("KM_ROUTE", "ht_bridge"),
                ("KM_BRIDGE_NO_RETAINED_LEAF", "1"),
            ][..],
        ),
    ] {
        let (val, _) = run_km_raw(&format!("f11_6ax_{tag}"), F11_MIN_6AX, args, env);
        let (cons, subs, unsat) = normalise(&val);
        assert!(cons, "f11_6ax_{tag} must be consistent");
        assert_eq!(unsat, expected_unsat, "f11_6ax_{tag} unsat mismatch");
        assert_eq!(subs, expected_subs, "f11_6ax_{tag} subs mismatch");
    }

    let (cons, subs, unsat, types) = realize_ofn("f11_6ax_realize", F11_MIN_6AX, &[], &[]);
    assert!(cons, "f11_6ax_realize must be consistent");
    assert_eq!(unsat, expected_unsat);
    assert_eq!(subs, expected_subs);
    assert_eq!(types, expected_types, "f11_6ax_realize spurious types");
}

#[test]
fn f11_blocker_7ax_unconstrained_class_collapse() {
    // Unconstrained class :Block must not collapse into :B or :C.
    let expected_subs = pair_set(&[("R0", "C"), ("Target", "D")]);
    let expected_unsat = name_set(&[]);
    let expected_types = pair_set(&[("n0", "C"), ("n3", "C"), ("n4", "B")]);

    for route in ["auto", "ht_bridge"] {
        let (cons, subs, unsat) = classify_ofn(
            &format!("f11_7ax_{route}"),
            F11_MIN_7AX,
            &[("KM_ROUTE", route)],
        );
        assert!(cons);
        assert_eq!(unsat, expected_unsat);
        assert_eq!(subs, expected_subs, "f11_7ax_{route} subs mismatch");
    }

    let (cons, subs, unsat, types) = realize_ofn("f11_7ax_realize", F11_MIN_7AX, &[], &[]);
    assert!(cons);
    assert_eq!(unsat, expected_unsat);
    assert_eq!(subs, expected_subs);
    assert_eq!(types, expected_types);
}

#[test]
fn f11_blocker_original_fuzz_s04_0607() {
    let expected_unsat = name_set(&["Block"]);
    for route in ["auto", "ht_bridge"] {
        let (cons, subs, unsat) = classify_ofn(
            &format!("f11_s04_0607_{route}"),
            F11_ORIG_FUZZ_S04_0607,
            &[("KM_ROUTE", route)],
        );
        assert!(cons, "f11_s04_0607 must be consistent");
        assert_eq!(unsat, expected_unsat);
        for forbidden in [
            ("A", "B"),
            ("A", "C"),
            ("A", "R1"),
            ("A", "Seed"),
            ("B", "C"),
            ("C", "B"),
        ] {
            assert!(
                !subs.contains(&(forbidden.0.to_string(), forbidden.1.to_string())),
                "f11_s04_0607_{route} derived spurious subsumption {forbidden:?}"
            );
        }
        assert!(subs.contains(&("C".to_string(), "R1".to_string())));
    }
}

// ============================================================================
// PART 2: F12 (200502788) BASE-BUG-FIX, SOUNDNESS, AND MUTANT-KILLER TESTS
// ============================================================================

const F12_S01_0429: &str = r#"Prefix(:=<http://example.org/f12#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/f12>
  Declaration(Class(:Bearer))
  Declaration(Class(:Detected))
  Declaration(Class(:DisjC))
  Declaration(Class(:Extra))
  Declaration(Class(:Other))
  Declaration(Class(:Special))
  Declaration(Class(:Status))
  Declaration(Class(:SubB0))
  Declaration(Class(:SubB1))
  Declaration(Class(:SubB2))
  Declaration(Class(:SubB3))
  Declaration(Class(:X0))
  Declaration(Class(:X1))
  Declaration(Class(:X2))
  Declaration(Class(:X3))
  Declaration(ObjectProperty(:c0))
  Declaration(ObjectProperty(:c1))
  Declaration(ObjectProperty(:c2))
  Declaration(ObjectProperty(:c3))
  Declaration(ObjectProperty(:f))
  Declaration(ObjectProperty(:invC0))
  Declaration(ObjectProperty(:invC1))
  Declaration(ObjectProperty(:invC2))
  Declaration(ObjectProperty(:invC3))
  Declaration(ObjectProperty(:invF))
  FunctionalObjectProperty(:f)
  InverseObjectProperties(:f :invF)
  InverseObjectProperties(:c0 :invC0)
  SubObjectPropertyOf(:c0 :f)
  SubObjectPropertyOf(:invC0 :invF)
  InverseObjectProperties(:c1 :invC1)
  SubObjectPropertyOf(:c1 :f)
  SubObjectPropertyOf(:invC1 :invF)
  InverseObjectProperties(:c2 :invC2)
  SubObjectPropertyOf(:c2 :f)
  SubObjectPropertyOf(:invC2 :invF)
  InverseObjectProperties(:c3 :invC3)
  SubObjectPropertyOf(:c3 :f)
  SubObjectPropertyOf(:invC3 :invF)
  SubClassOf(:Status ObjectSomeValuesFrom(:c0 :Bearer))
  SubClassOf(:Status ObjectSomeValuesFrom(:c1 :Bearer))
  SubClassOf(:Bearer ObjectSomeValuesFrom(:invF :Status))
  SubClassOf(:SubB0 :Bearer)
  SubClassOf(:SubB0 :Extra)
  SubClassOf(:SubB1 :SubB0)
  SubClassOf(:SubB1 :Extra)
  SubClassOf(:SubB2 :SubB1)
  SubClassOf(:SubB3 :SubB2)
  SubClassOf(:SubB3 :Extra)
  SubClassOf(:SubB3 ObjectAllValuesFrom(:invC0 :Special))
  EquivalentClasses(:Detected ObjectIntersectionOf(:Bearer ObjectSomeValuesFrom(:invF :Special)))
  SubClassOf(:X3 ObjectAllValuesFrom(:c2 :SubB0))
  EquivalentClasses(:X3 ObjectIntersectionOf(:SubB3 ObjectSomeValuesFrom(:c3 :X3)))
  EquivalentClasses(:X1 ObjectIntersectionOf(:Bearer ObjectSomeValuesFrom(:invF :Bearer)))
  DisjointClasses(:DisjC :X0)
  SubClassOf(:Extra ObjectSomeValuesFrom(:c2 :Extra))
  DisjointClasses(:X2 :Other)
  SubClassOf(:Status ObjectAllValuesFrom(:f :Status))
)
"#;

const F12_S10_0848: &str = r#"Prefix(:=<http://example.org/f12#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/f12>
  Declaration(Class(:Bearer))
  Declaration(Class(:Detected))
  Declaration(Class(:DisjC))
  Declaration(Class(:Extra))
  Declaration(Class(:M0))
  Declaration(Class(:M1))
  Declaration(Class(:M2))
  Declaration(Class(:M3))
  Declaration(Class(:M4))
  Declaration(Class(:M5))
  Declaration(Class(:M6))
  Declaration(Class(:M7))
  Declaration(Class(:M8))
  Declaration(Class(:M9))
  Declaration(Class(:Other))
  Declaration(Class(:Special))
  Declaration(Class(:Status))
  Declaration(Class(:SubB0))
  Declaration(Class(:SubB1))
  Declaration(Class(:SubB2))
  Declaration(Class(:SubB3))
  Declaration(ObjectProperty(:c0))
  Declaration(ObjectProperty(:c1))
  Declaration(ObjectProperty(:c2))
  Declaration(ObjectProperty(:ch0))
  Declaration(ObjectProperty(:f))
  Declaration(ObjectProperty(:g0))
  Declaration(ObjectProperty(:g1))
  Declaration(ObjectProperty(:h0))
  Declaration(ObjectProperty(:invC0))
  Declaration(ObjectProperty(:invC1))
  Declaration(ObjectProperty(:invC2))
  Declaration(ObjectProperty(:invF))
  Declaration(ObjectProperty(:invG0))
  FunctionalObjectProperty(:f)
  InverseObjectProperties(:f :invF)
  InverseObjectProperties(:c0 :invC0)
  SubObjectPropertyOf(:c0 :f)
  SubObjectPropertyOf(:invC0 :invF)
  InverseObjectProperties(:c1 :invC1)
  SubObjectPropertyOf(:c1 :f)
  InverseObjectProperties(:c2 :invC2)
  SubObjectPropertyOf(:c2 :f)
  SubObjectPropertyOf(:invC2 :invF)
  SubClassOf(:Status ObjectSomeValuesFrom(:c0 :Bearer))
  SubClassOf(:Status ObjectSomeValuesFrom(:c1 :Bearer))
  SubClassOf(:Bearer ObjectSomeValuesFrom(:invF :Status))
  SubClassOf(:SubB0 :Bearer)
  SubClassOf(:SubB0 :Extra)
  SubClassOf(:SubB1 :SubB0)
  SubClassOf(:SubB1 :Extra)
  SubClassOf(:SubB2 :SubB1)
  SubClassOf(:SubB2 :Extra)
  SubClassOf(:SubB3 :SubB2)
  SubClassOf(:SubB3 :Extra)
  SubClassOf(:SubB3 ObjectAllValuesFrom(:invC0 :Special))
  EquivalentClasses(:Detected ObjectIntersectionOf(:Bearer ObjectSomeValuesFrom(:invF :Special)))
  DisjointClasses(:Special :DisjC)
  InverseObjectProperties(:g0 :invG0)
  SubClassOf(:M6 ObjectMaxCardinality(2 :g0 :M2))
  SubClassOf(:M2 ObjectSomeValuesFrom(:invC2 :Status))
  SubClassOf(:Other ObjectMinCardinality(2 :invC0 :SubB0))
  SubClassOf(:M3 ObjectIntersectionOf(:M6 :Special))
  SubClassOf(:M1 ObjectAllValuesFrom(:invC1 :M1))
  SubClassOf(:Bearer ObjectSomeValuesFrom(:c0 :M5))
  SubClassOf(:M4 ObjectSomeValuesFrom(:g1 :SubB2))
  SubClassOf(:M7 ObjectMaxCardinality(1 :invC2 :M4))
  DisjointClasses(:Bearer :M6)
  SubClassOf(:Special ObjectAllValuesFrom(:g0 :SubB3))
  DisjointClasses(:SubB3 :M2)
  SubClassOf(:M9 ObjectMaxCardinality(2 :invG0 :M0))
  SubClassOf(:Special ObjectUnionOf(:Status :M7))
  SubClassOf(:M9 ObjectIntersectionOf(:M8 :M2))
  SubClassOf(:SubB0 ObjectIntersectionOf(:M8 :M0))
  SubClassOf(:SubB1 ObjectAllValuesFrom(:invC1 :SubB3))
  SubClassOf(:M6 ObjectSomeValuesFrom(:f :Bearer))
)
"#;

#[test]
fn f12_base_bug_fixes_match_hermit_across_routes() {
    // On f12_s01_0429, base b94dd091a derived 7 spurious `<= X1` subsumptions
    // (refuted by infinite chain s -> b0 -> b1 -> ... with s not in Bearer).
    // F12 matches HermiT 1.4.5.519 and JFact.
    let ans_auto = classify_ofn("f12_s01_0429_auto", F12_S01_0429, &[("KM_ROUTE", "auto")]);
    assert!(ans_auto.0);
    assert!(ans_auto.2.is_empty());
    assert!(
        !ans_auto.1.contains(&("Bearer".to_string(), "X1".to_string())),
        "Bearer <= X1 is not entailed"
    );
    assert!(
        ans_auto
            .1
            .contains(&("SubB3".to_string(), "Detected".to_string())),
        "SubB3 <= Detected must be entailed"
    );
    for (tag, env) in [
        ("ht", &[("KM_ROUTE", "ht_bridge")][..]),
        (
            "ht_shuf7",
            &[("KM_ROUTE", "ht_bridge"), ("KM_SAT_PRED_VERIFY_SHUFFLE", "7")][..],
        ),
        (
            "ht_nosat",
            &[("KM_ROUTE", "ht_bridge"), ("KM_BRIDGE_NO_SATURATION", "1")][..],
        ),
    ] {
        let got = classify_ofn(&format!("f12_s01_0429_{tag}"), F12_S01_0429, env);
        assert_eq!(got, ans_auto, "f12_s01_0429 route mismatch on {tag}");
    }

    // On f12_s10_0848, base b94dd091a derived spurious M9 <= Detected; F12 matches HermiT/JFact.
    let ans2 = classify_ofn("f12_s10_0848_auto", F12_S10_0848, &[("KM_ROUTE", "auto")]);
    assert!(ans2.0);
    assert!(
        !ans2.1.contains(&("M9".to_string(), "Detected".to_string())),
        "M9 <= Detected is not entailed"
    );
    for (tag, env) in [
        ("ht", &[("KM_ROUTE", "ht_bridge")][..]),
        (
            "ht_shuf7",
            &[("KM_ROUTE", "ht_bridge"), ("KM_SAT_PRED_VERIFY_SHUFFLE", "7")][..],
        ),
        (
            "ht_nosat",
            &[("KM_ROUTE", "ht_bridge"), ("KM_BRIDGE_NO_SATURATION", "1")][..],
        ),
    ] {
        let got = classify_ofn(&format!("f12_s10_0848_{tag}"), F12_S10_0848, env);
        assert_eq!(got, ans2, "f12_s10_0848 route mismatch on {tag}");
    }
}

fn case_e_ontology(extra: &str) -> String {
    format!(
        r#"Prefix(:=<http://example.org/w3#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/w3>
  Declaration(Class(:Bearer)) Declaration(Class(:MidBearer)) Declaration(Class(:RichBearer))
  Declaration(Class(:SuperStatus)) Declaration(Class(:Status)) Declaration(Class(:SpecialStatus))
  Declaration(Class(:ExtraTag)) Declaration(Class(:Detected))
  Declaration(ObjectProperty(:statusAttr)) Declaration(ObjectProperty(:invStatusAttr))
  Declaration(ObjectProperty(:hasAbnormality)) Declaration(ObjectProperty(:isAbnormalityOf))
  Declaration(ObjectProperty(:hasFeature)) Declaration(ObjectProperty(:isFeatureOf))
  FunctionalObjectProperty(:statusAttr)
  InverseObjectProperties(:statusAttr :invStatusAttr)
  InverseObjectProperties(:hasAbnormality :isAbnormalityOf)
  InverseObjectProperties(:hasFeature :isFeatureOf)
  SubObjectPropertyOf(:hasAbnormality :statusAttr)
  SubObjectPropertyOf(:hasFeature :statusAttr)
  SubClassOf(:Status :SuperStatus)
  SubClassOf(:Status ObjectSomeValuesFrom(:hasAbnormality :Bearer))
  SubClassOf(:SuperStatus ObjectSomeValuesFrom(:hasFeature :Bearer))
  SubClassOf(:Bearer ObjectSomeValuesFrom(:invStatusAttr :Status))
  SubClassOf(:Bearer ObjectSomeValuesFrom(:invStatusAttr :SuperStatus))
  SubClassOf(:MidBearer :Bearer)
  SubClassOf(:RichBearer :MidBearer)
  SubClassOf(:RichBearer :ExtraTag)
  SubClassOf(:RichBearer ObjectAllValuesFrom(:isAbnormalityOf :SpecialStatus))
  EquivalentClasses(:Detected ObjectIntersectionOf(:Bearer ObjectSomeValuesFrom(:invStatusAttr :SpecialStatus)))
{extra}
)
"#
    )
}

#[test]
fn f12_case_e_firing_soundness_controls_match_across_routes() {
    let cases: &[(&str, &str, &[&str], &[(&str, &str)])] = &[
        ("w3_01_baseline", "", &[], &[("RichBearer", "Detected")]),
        (
            "w3_02_neg_atleast1",
            "  SubClassOf(:SpecialStatus ObjectComplementOf(ObjectMinCardinality(1 :statusAttr :ExtraTag)))",
            &["RichBearer"],
            &[],
        ),
        (
            "w3_03_atmost0",
            "  SubClassOf(:SpecialStatus ObjectMaxCardinality(0 :statusAttr :ExtraTag))",
            &["RichBearer"],
            &[],
        ),
        (
            "w3_08_dep_atmost1",
            "  Declaration(Class(:OtherS)) DisjointClasses(:SpecialStatus :OtherS)\n\
               SubClassOf(:RichBearer ObjectMaxCardinality(1 :invStatusAttr :SuperStatus))\n\
               SubClassOf(:RichBearer ObjectSomeValuesFrom(:invStatusAttr :OtherS))",
            &[],
            &[("RichBearer", "Detected")],
        ),
        (
            "w3_10_all_hasabn_not_extra",
            "  SubClassOf(:SpecialStatus ObjectAllValuesFrom(:hasAbnormality ObjectComplementOf(:ExtraTag)))",
            &["RichBearer"],
            &[],
        ),
        (
            "w3_11_all_hasfeat_not_extra_on_u",
            "  SubClassOf(:SuperStatus ObjectAllValuesFrom(:hasFeature ObjectComplementOf(:ExtraTag)))",
            &["RichBearer"],
            &[],
        ),
        (
            "w3_13_chain_hasabn_s_t",
            "  Declaration(Class(:Good)) Declaration(Class(:Bad))\n\
               Declaration(ObjectProperty(:s)) Declaration(ObjectProperty(:t))\n\
               DisjointClasses(:Good :Bad)\n\
               SubObjectPropertyOf(ObjectPropertyChain(:hasAbnormality :s) :t)\n\
               SubClassOf(:RichBearer ObjectSomeValuesFrom(:s :Good))\n\
               SubClassOf(:SpecialStatus ObjectAllValuesFrom(:t :Bad))",
            &["RichBearer"],
            &[],
        ),
        (
            "w3_15_bundle_all_hasfeat_not_extra",
            "  SubClassOf(:Status ObjectSomeValuesFrom(:hasFeature :Bearer))\n\
               SubClassOf(:SpecialStatus ObjectAllValuesFrom(:hasFeature ObjectComplementOf(:ExtraTag)))",
            &["RichBearer"],
            &[],
        ),
        (
            "w3_16_bundle_disjoint_roles",
            "  SubClassOf(:Status ObjectSomeValuesFrom(:hasFeature :Bearer))\n\
               DisjointObjectProperties(:hasAbnormality :hasFeature)",
            &["Bearer", "Detected", "MidBearer", "RichBearer", "Status"],
            &[],
        ),
        (
            "w3_22_data_has_value",
            "  Declaration(DataProperty(:dp)) FunctionalDataProperty(:dp)\n\
               SubClassOf(:RichBearer DataHasValue(:dp \"1\"^^xsd:integer))\n\
               SubClassOf(:SpecialStatus ObjectAllValuesFrom(:hasAbnormality DataHasValue(:dp \"2\"^^xsd:integer)))",
            &["RichBearer"],
            &[],
        ),
        (
            "w3_23_2hop_copy_dep",
            "  Declaration(Class(:LeafBearer)) Declaration(Class(:LeafTag))\n\
               SubClassOf(:LeafBearer :RichBearer)\n\
               SubClassOf(:LeafBearer :LeafTag)\n\
               SubClassOf(:SpecialStatus ObjectAllValuesFrom(:statusAttr ObjectComplementOf(:LeafTag)))",
            &["LeafBearer"],
            &[("RichBearer", "Detected")],
        ),
    ];

    for &(name, extra, must_unsat, must_subs) in cases {
        let ofn = case_e_ontology(extra);
        let auto_ans = classify_ofn(&format!("{name}_auto"), &ofn, &[("KM_ROUTE", "auto")]);
        assert!(auto_ans.0, "{name}: must be consistent");
        for u in must_unsat {
            assert!(
                auto_ans.2.contains(*u),
                "{name}: expected {u} unsatisfiable, got {:?}",
                auto_ans.2
            );
        }
        for &(a, b) in must_subs {
            assert!(
                auto_ans.1.contains(&(a.to_string(), b.to_string())),
                "{name}: expected ({a}, {b}) entailed"
            );
        }
        for (tag, env) in [
            ("ht", &[("KM_ROUTE", "ht_bridge")][..]),
            (
                "ht_shuf7",
                &[("KM_ROUTE", "ht_bridge"), ("KM_SAT_PRED_VERIFY_SHUFFLE", "7")][..],
            ),
            (
                "ht_nosat",
                &[("KM_ROUTE", "ht_bridge"), ("KM_BRIDGE_NO_SATURATION", "1")][..],
            ),
        ] {
            let got = classify_ofn(&format!("{name}_{tag}"), &ofn, env);
            assert_eq!(got, auto_ans, "{name} route mismatch on {tag}");
        }
    }
}

#[test]
fn f12_backlink_repair_and_case_e_fire_cleanly_in_saturation() {
    // Directly kills surviving mutant M_F12_01_drop_s01_backlink_repair:
    // without s01's pre-verification backward-link repair, DP-3 marks copy-dependent
    // nodes insufficient instead of achieving marked=0 / insufficient=0.
    let ofn = case_e_ontology("");
    let (val, stderr) = run_km_raw(
        "f12_repair_fires",
        &ofn,
        &[],
        &[
            ("KM_ROUTE", "ht_bridge"),
            ("KM_BRIDGE_PROGRESS", "1"),
            ("KM_SAT_PRED_TRACE", "1"),
        ],
    );
    let (cons, subs, unsat) = normalise(&val);
    assert!(cons);
    assert!(unsat.is_empty());
    assert!(subs.contains(&("RichBearer".to_string(), "Detected".to_string())));
    assert!(
        stderr.contains("SAT-PRED-REPAIR installed="),
        "expected SAT-PRED-REPAIR to fire; stderr:\n{stderr}"
    );
    assert!(
        stderr.contains("marked=0") && stderr.contains("insufficient=0"),
        "expected DP-3 Case (e) + repair to certify with marked=0 & insufficient=0; stderr:\n{stderr}"
    );
}
