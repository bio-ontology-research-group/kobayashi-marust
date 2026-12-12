//! Regression tests for all minimal soundness witnesses from adversarial
//! review a10 (`engine/tests/fixtures/review_a10/*.ofn` plus reflexive,
//! disjoint/asymmetric ABox, and 2-hop look-ahead variants).
//!
//! Every fixture is verified for exact consistency, unsatisfiable class set,
//! and transitive subsumption closure across all five execution routes:
//! `auto`, `ht_bridge`, `ht_bridge+no_or_lookahead`, `ht_bridge+no_or_choice`,
//! and `ht_bridge+no_saturation`.
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::process::Command;

type Answer = (bool, BTreeSet<(String, String)>, BTreeSet<String>);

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

fn classify_path(name: &str, path: &Path, env: &[(&str, &str)]) -> Answer {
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
    let output = cmd
        .args(["classify", "--lenient", "--unknown-datatypes=free"])
        .arg(path)
        .output()
        .expect("run km classify");
    assert!(
        output.status.success(),
        "{name} ({env:?}) failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let parsed: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    normalise(&parsed)
}

fn check_exact_all_routes(
    name: &str,
    path: &Path,
    expected_unsat: &[&str],
    expected_subs: &[(&str, &str)],
) {
    let configs: &[(&str, &[(&str, &str)])] = &[
        ("auto", &[]),
        ("ht_bridge", &[("KM_ROUTE", "ht_bridge")]),
        (
            "ht_bridge+no_or_lookahead",
            &[
                ("KM_ROUTE", "ht_bridge"),
                ("KM_BRIDGE_SAT_NO_OR_LOOKAHEAD", "1"),
            ],
        ),
        (
            "ht_bridge+no_or_choice",
            &[("KM_ROUTE", "ht_bridge"), ("KM_BRIDGE_NO_OR_CHOICE", "1")],
        ),
        (
            "ht_bridge+no_saturation",
            &[("KM_ROUTE", "ht_bridge"), ("KM_HT_NO_SATURATION", "1")],
        ),
    ];
    let want_unsat: BTreeSet<String> = expected_unsat.iter().map(|s| s.to_string()).collect();
    let want_subs: BTreeSet<(String, String)> = expected_subs
        .iter()
        .map(|(a, b)| (a.to_string(), b.to_string()))
        .collect();
    let want: Answer = (true, want_subs, want_unsat);
    for (label, env) in configs {
        let got = classify_path(&format!("{name}_{label}"), path, env);
        assert_eq!(got, want, "{name} [{label}] mismatch");
    }
}

fn check_fixture(file: &str, expected_unsat: &[&str], expected_subs: &[(&str, &str)]) {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/review_a10")
        .join(file);
    check_exact_all_routes(file, &path, expected_unsat, expected_subs);
}

fn check_inline(name: &str, ofn: &str, expected_unsat: &[&str], expected_subs: &[(&str, &str)]) {
    let dir = std::env::temp_dir().join(format!(
        "km_bridge_review_a10_{}_{}",
        std::process::id(),
        name
    ));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join(format!("{name}.ofn"));
    std::fs::write(&path, ofn).unwrap();
    check_exact_all_routes(name, &path, expected_unsat, expected_subs);
    let _ = std::fs::remove_dir_all(&dir);
}

// ---- Defect 1: SELF/Reflexive + tight-cardinality saturation-cache blocking ----

#[test]
fn a10_area_a_self_gate_reg_neg_ge2() {
    check_fixture(
        "a10_area_a_self_gate_reg_neg_ge2.ofn",
        &[],
        &[("C7", "C3"), ("C7", "C6")],
    );
}

#[test]
fn a10_area_a_self_gate_reg_le2() {
    check_fixture(
        "a10_area_a_self_gate_reg_le2.ofn",
        &[],
        &[("C7", "C3"), ("C7", "C6")],
    );
}

#[test]
fn a10_area_a_self_on_c7_reg() {
    check_fixture(
        "a10_area_a_self_on_c7_reg.ofn",
        &[],
        &[("C7", "C3"), ("C7", "C6")],
    );
}

#[test]
fn a10_area_a_reflexive_gate_reg_le1() {
    let ofn = r#"Prefix(:=<http://example.org/a10r2#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a10r2/r2_a04>
  Declaration(Class(:C3))
  Declaration(Class(:C6))
  Declaration(Class(:C7))
  Declaration(ObjectProperty(:r0))
  Declaration(ObjectProperty(:r1))
  Declaration(ObjectProperty(:h))
  ReflexiveObjectProperty(:h)
  SubObjectPropertyOf(:r0 :r1)
  SymmetricObjectProperty(:r1)
  ObjectPropertyDomain(:r0 :C6)
  SubClassOf(ObjectSomeValuesFrom(ObjectInverseOf(:r0) :C6) :C7)
  SubClassOf(:C7 ObjectExactCardinality(1 :r0 :C3))
  SubClassOf(:C7 ObjectMaxCardinality(1 :r1 :C7))
)
"#;
    check_inline(
        "r2_a04_refl_gate_reg_le1",
        ofn,
        &[],
        &[("C7", "C3"), ("C7", "C6")],
    );
}

// ---- Defect 2A/2B: Native ABox per-node saturation + non-dependent INSUFFICIENT masking ----

#[test]
fn a10_area_c_abox_irrefl_la_nocopy() {
    check_fixture(
        "a10_area_c_abox_irrefl_la_nocopy.ofn",
        &["B2", "N"],
        &[("D1", "C"), ("D2", "C"), ("M", "B1")],
    );
}

#[test]
fn a10_area_c_abox_classonly_la_nocopy() {
    check_fixture(
        "a10_area_c_abox_classonly_la_nocopy.ofn",
        &["B2", "N"],
        &[("D1", "C"), ("D2", "C"), ("M", "B1")],
    );
}

#[test]
fn a10_area_c_abox_irrefl_orchoice_copy() {
    check_fixture(
        "a10_area_c_abox_irrefl_orchoice_copy.ofn",
        &["N", "X"],
        &[("D1", "C"), ("D2", "C"), ("D3", "C")],
    );
}

#[test]
fn a10_area_c_abox_disjoint_and_asymmetric_la_nocopy() {
    let disjoint_ofn = r#"Prefix(:=<http://example.org/a10r3#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a10r3/r3_c04>
  Declaration(Class(:M)) Declaration(Class(:N))
  Declaration(Class(:B1)) Declaration(Class(:B2))
  Declaration(Class(:E1)) Declaration(Class(:E2))
  Declaration(Class(:C)) Declaration(Class(:D1)) Declaration(Class(:D2))
  Declaration(ObjectProperty(:s1)) Declaration(ObjectProperty(:s2))
  Declaration(ObjectProperty(:t)) Declaration(ObjectProperty(:p))
  Declaration(ObjectProperty(:q))
  Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
  DisjointObjectProperties(:p :q)
  ObjectPropertyAssertion(:p :a :b)
  ClassAssertion(:C :a)
  SubObjectPropertyOf(:s1 :t) SubObjectPropertyOf(:s2 :t)
  SubClassOf(:D1 :C) SubClassOf(:D2 :C)
  DisjointClasses(:D1 :D2) DisjointClasses(:N :D1) DisjointClasses(:N :D2)
  SubClassOf(:B2 :D1) SubClassOf(:B2 :D2)
  SubClassOf(:M ObjectMaxCardinality(2 :t :C))
  SubClassOf(:M ObjectSomeValuesFrom(:s1 :D1))
  SubClassOf(:M ObjectUnionOf(:B1 :B2))
  SubClassOf(:B1 ObjectSomeValuesFrom(:s2 :D2))
  SubClassOf(:N :C)
  SubClassOf(:N ObjectSomeValuesFrom(ObjectInverseOf(:s1) :M))
  SubClassOf(:N ObjectUnionOf(:E1 :E2))
)
"#;
    let asym_ofn = r#"Prefix(:=<http://example.org/a10r3#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a10r3/r3_c05>
  Declaration(Class(:M)) Declaration(Class(:N))
  Declaration(Class(:B1)) Declaration(Class(:B2))
  Declaration(Class(:E1)) Declaration(Class(:E2))
  Declaration(Class(:C)) Declaration(Class(:D1)) Declaration(Class(:D2))
  Declaration(ObjectProperty(:s1)) Declaration(ObjectProperty(:s2))
  Declaration(ObjectProperty(:t)) Declaration(ObjectProperty(:p))
  Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
  AsymmetricObjectProperty(:p)
  ObjectPropertyAssertion(:p :a :b)
  ClassAssertion(:C :a)
  SubObjectPropertyOf(:s1 :t) SubObjectPropertyOf(:s2 :t)
  SubClassOf(:D1 :C) SubClassOf(:D2 :C)
  DisjointClasses(:D1 :D2) DisjointClasses(:N :D1) DisjointClasses(:N :D2)
  SubClassOf(:B2 :D1) SubClassOf(:B2 :D2)
  SubClassOf(:M ObjectMaxCardinality(2 :t :C))
  SubClassOf(:M ObjectSomeValuesFrom(:s1 :D1))
  SubClassOf(:M ObjectUnionOf(:B1 :B2))
  SubClassOf(:B1 ObjectSomeValuesFrom(:s2 :D2))
  SubClassOf(:N :C)
  SubClassOf(:N ObjectSomeValuesFrom(ObjectInverseOf(:s1) :M))
  SubClassOf(:N ObjectUnionOf(:E1 :E2))
)
"#;
    check_inline(
        "r3_c04_abox_disjoint_d12",
        disjoint_ofn,
        &["B2", "N"],
        &[("D1", "C"), ("D2", "C"), ("M", "B1")],
    );
    check_inline(
        "r3_c05_abox_asym_d12",
        asym_ofn,
        &["B2", "N"],
        &[("D1", "C"), ("D2", "C"), ("M", "B1")],
    );
}

// ---- Defect 2A/2B: Pure TBox non-dependent INSUFFICIENT masking ----

#[test]
fn a10_area_d_la_only_pred_probes_nocopy() {
    check_fixture(
        "a10_area_d_la_only_pred_probes_nocopy.ofn",
        &["B2", "N"],
        &[("D1", "C"), ("D2", "C"), ("M", "B1")],
    );
}

#[test]
fn a10_area_d_la_only_pred_probes_le1_nocopy() {
    check_fixture(
        "a10_area_d_la_only_pred_probes_le1_nocopy.ofn",
        &["B2", "N"],
        &[("D1", "C"), ("M", "B1")],
    );
}

#[test]
fn a10_area_d_orchoice_pred_copy() {
    check_fixture(
        "a10_area_d_orchoice_pred_copy.ofn",
        &["N", "X"],
        &[("D1", "C"), ("D2", "C"), ("D3", "C")],
    );
}

#[test]
fn a10_area_d_la_only_9way_copy() {
    check_fixture(
        "a10_area_d_la_only_9way_copy.ofn",
        &["B2", "N", "X"],
        &[("D1", "C"), ("D2", "C"), ("M", "B1")],
    );
}

#[test]
fn a10_area_d_2hop_la_nocopy() {
    let ofn = r#"Prefix(:=<http://example.org/a10r3#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a10r3/r3_d06>
  Declaration(Class(:M)) Declaration(Class(:N)) Declaration(Class(:P))
  Declaration(Class(:B1)) Declaration(Class(:B2))
  Declaration(Class(:E1)) Declaration(Class(:E2))
  Declaration(Class(:F1)) Declaration(Class(:F2))
  Declaration(Class(:C)) Declaration(Class(:D1)) Declaration(Class(:D2))
  Declaration(ObjectProperty(:s1)) Declaration(ObjectProperty(:s2))
  Declaration(ObjectProperty(:t)) Declaration(ObjectProperty(:u))
  SubObjectPropertyOf(:s1 :t) SubObjectPropertyOf(:s2 :t)
  SubClassOf(:D1 :C) SubClassOf(:D2 :C)
  DisjointClasses(:D1 :D2) DisjointClasses(:N :D1) DisjointClasses(:N :D2)
  SubClassOf(:B2 :D1) SubClassOf(:B2 :D2)
  SubClassOf(:M ObjectMaxCardinality(2 :t :C))
  SubClassOf(:M ObjectSomeValuesFrom(:s1 :D1))
  SubClassOf(:M ObjectUnionOf(:B1 :B2))
  SubClassOf(:B1 ObjectSomeValuesFrom(:s2 :D2))
  SubClassOf(:N :C)
  SubClassOf(:N ObjectSomeValuesFrom(ObjectInverseOf(:s1) :M))
  SubClassOf(:N ObjectUnionOf(:E1 :E2))
  SubClassOf(:P ObjectSomeValuesFrom(:u :N))
  SubClassOf(:P ObjectUnionOf(:F1 :F2))
)
"#;
    check_inline(
        "r3_d06_2hop_la_nocopy",
        ofn,
        &["B2", "N", "P"],
        &[("D1", "C"), ("D2", "C"), ("M", "B1")],
    );
}
