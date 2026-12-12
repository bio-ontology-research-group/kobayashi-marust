//! Regression tests for all minimal soundness, completeness, and diagnostic
//! witnesses from adversarial review a14 (`engine/tests/fixtures/review_a14/*.ofn`)
//! plus semantic controls for sub-role vs sibling cardinality counting.
//!
//! Every fixture is verified for exact consistency, unsatisfiable class set,
//! and transitive subsumption closure (matching HermiT 1.4.5.519 and direct
//! OWL 2 DL semantics) across all five execution routes:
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
        "{name} ({env:?}) failed (status {:?}): {}",
        output.status,
        String::from_utf8_lossy(&output.stderr)
    );
    let parsed: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    normalise(&parsed)
}

fn want_answer(expected_unsat: &[&str], expected_subs: &[(&str, &str)]) -> Answer {
    let want_unsat: BTreeSet<String> = expected_unsat.iter().map(|s| s.to_string()).collect();
    let want_subs: BTreeSet<(String, String)> = expected_subs
        .iter()
        .map(|(a, b)| (a.to_string(), b.to_string()))
        .collect();
    (true, want_subs, want_unsat)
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
    let want = want_answer(expected_unsat, expected_subs);
    for (label, env) in configs {
        let got = classify_path(&format!("{name}_{label}"), path, env);
        assert_eq!(got, want, "{name} [{label}] mismatch");
    }
}

fn fixture_path(file: &str) -> std::path::PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/review_a14")
        .join(file)
}

fn check_fixture(file: &str, expected_unsat: &[&str], expected_subs: &[(&str, &str)]) {
    let path = fixture_path(file);
    check_exact_all_routes(file, &path, expected_unsat, expected_subs);
}

fn check_inline(name: &str, ofn: &str, expected_unsat: &[&str], expected_subs: &[(&str, &str)]) {
    let dir = std::env::temp_dir().join(format!(
        "km_bridge_review_a14_{}_{}",
        std::process::id(),
        name
    ));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join(format!("{name}.ofn"));
    std::fs::write(&path, ofn).unwrap();
    check_exact_all_routes(name, &path, expected_unsat, expected_subs);
    let _ = std::fs::remove_dir_all(&dir);
}

// ---- Defect 1: Stale blocker retained when setting PRF_SATISFIABLECACHED ----

#[test]
fn a14_d1_satcache_blocker_alchiq() {
    check_fixture(
        "a14_d1_satcache_blocker_alchiq.ofn",
        &["C2"],
        &[("C0", "C1"), ("C9", "C0"), ("C9", "C1"), ("C9", "C6")],
    );
}

#[test]
fn a14_d1_satcache_blocker_self_reg() {
    check_fixture(
        "a14_d1_satcache_blocker_self_reg.ofn",
        &["C2"],
        &[("C0", "C1"), ("C9", "C0"), ("C9", "C1"), ("C9", "C6")],
    );
}

#[test]
fn a14_d1_satcache_blocker_refl_reg() {
    check_fixture(
        "a14_d1_satcache_blocker_refl_reg.ofn",
        &["C2"],
        &[("C0", "C1"), ("C9", "C0"), ("C9", "C1"), ("C9", "C6")],
    );
}

// ---- Defect 2: Cross-role cardinality bleed in saturation ----

#[test]
fn a14_d2_cardbleed_4ax_horn_alchq() {
    check_fixture("a14_d2_cardbleed_4ax_horn_alchq.ofn", &[], &[]);
}

#[test]
fn a14_d2_cardbleed_5ax_siblings_horn() {
    check_fixture("a14_d2_cardbleed_5ax_siblings_horn.ofn", &[], &[]);
}

#[test]
fn a14_d2_cardbleed_5ax_func_horn() {
    check_fixture("a14_d2_cardbleed_5ax_func_horn.ofn", &[], &[]);
}

#[test]
fn a14_d2_cardbleed_5ax_disj_s0471() {
    check_fixture("a14_d2_cardbleed_5ax_disj_s0471.ofn", &[], &[]);
}

#[test]
fn a14_d2_cardbleed_8ax_false_unsat_s0395() {
    check_fixture(
        "a14_d2_cardbleed_8ax_false_unsat_s0395.ofn",
        &[],
        &[("C8", "C3")],
    );
}

#[test]
fn a14_d2_cardbleed_7ax_abox_irrefl_reg() {
    check_fixture("a14_d2_cardbleed_7ax_abox_irrefl_reg.ofn", &[], &[]);
}

#[test]
fn a14_d2_cardbleed_7ax_disj_abox_reg() {
    check_fixture("a14_d2_cardbleed_7ax_disj_abox_reg.ofn", &[], &[]);
}

#[test]
fn a14_d2_cardbleed_10ax_false_unsat_abox_reg() {
    check_fixture(
        "a14_d2_cardbleed_10ax_false_unsat_abox_reg.ofn",
        &[],
        &[("C8", "C3")],
    );
}

#[test]
fn a14_d2_control_genuine_subrole_cardinality_clash() {
    let ofn = r#"Prefix(:=<http://example.org/a18#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a18/subrole_genuine_clash>
  Declaration(Class(:C3))
  Declaration(Class(:C4))
  Declaration(Class(:C5))
  Declaration(ObjectProperty(:s2))
  Declaration(ObjectProperty(:s0))
  Declaration(ObjectProperty(:t0))
  SubObjectPropertyOf(:s2 :s0)
  SubObjectPropertyOf(:s0 :t0)
  SubClassOf(:C3 ObjectMinCardinality(2 :s2 :C4))
  SubClassOf(:C3 ObjectExactCardinality(1 :s0 :C4))
  SubClassOf(:C3 ObjectAllValuesFrom(:t0 :C5))
)
"#;
    check_inline("subrole_genuine_clash", ofn, &["C3"], &[]);
}

#[test]
fn a14_d2_control_disjoint_sibling_fillers_clash() {
    let ofn = r#"Prefix(:=<http://example.org/a18#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a18/sibling_disjoint_fillers_clash>
  Declaration(Class(:A))
  Declaration(Class(:B))
  Declaration(Class(:C3))
  Declaration(Class(:C4))
  Declaration(ObjectProperty(:s0))
  Declaration(ObjectProperty(:s1))
  Declaration(ObjectProperty(:t0))
  SubObjectPropertyOf(:s0 :t0)
  SubObjectPropertyOf(:s1 :t0)
  DisjointClasses(:A :B)
  SubClassOf(:C3 ObjectSomeValuesFrom(:s0 :C4))
  SubClassOf(:C3 ObjectSomeValuesFrom(:s1 :C4))
  SubClassOf(:C3 ObjectAllValuesFrom(:s0 :A))
  SubClassOf(:C3 ObjectAllValuesFrom(:s1 :B))
  SubClassOf(:C3 ObjectMaxCardinality(1 :t0 :C4))
)
"#;
    check_inline("sibling_disjoint_fillers_clash", ofn, &["C3"], &[]);
}

#[test]
fn a14_d2_control_non_disjoint_siblings_and_multilevel_forall_sat() {
    let ofn = r#"Prefix(:=<http://example.org/a18#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a18/multilevel_forall_sat>
  Declaration(Class(:A))
  Declaration(Class(:B))
  Declaration(Class(:C3))
  Declaration(Class(:C4))
  Declaration(ObjectProperty(:s0))
  Declaration(ObjectProperty(:t0))
  SubObjectPropertyOf(:s0 :t0)
  SubClassOf(:C3 ObjectMinCardinality(2 :t0 :C4))
  SubClassOf(:C3 ObjectExactCardinality(1 :s0 :C4))
  SubClassOf(:C3 ObjectAllValuesFrom(:s0 :A))
  SubClassOf(:C3 ObjectAllValuesFrom(:t0 :B))
)
"#;
    check_inline("multilevel_forall_sat", ofn, &[], &[]);
}

// ---- Defect 3: KM_BRIDGE_DUMP_CLASH=1 must not panic on rolled-back clashes ----

#[test]
fn a14_d3_ddb_dump_clash_panic_reg() {
    let expected_unsat = &["Bad"];
    let expected_subs = &[
        ("A1", "B1"),
        ("A2", "B2"),
        ("Probe1", "A2"),
        ("Probe1", "B2"),
        ("Probe1", "Base"),
        ("Probe2", "A1"),
        ("Probe2", "B1"),
        ("Probe2", "Base"),
    ];
    let path = fixture_path("a14_d3_ddb_dump_clash_panic_reg.ofn");
    check_exact_all_routes(
        "a14_d3_ddb_dump_clash_panic_reg.ofn",
        &path,
        expected_unsat,
        expected_subs,
    );
    let want = want_answer(expected_unsat, expected_subs);
    for (label, env) in [
        (
            "ht_bridge+dump_clash",
            &[
                ("KM_ROUTE", "ht_bridge"),
                ("KM_BRIDGE_DUMP_CLASH", "1"),
            ][..],
        ),
        (
            "ht_bridge+dump_clash+dep_chain",
            &[
                ("KM_ROUTE", "ht_bridge"),
                ("KM_BRIDGE_DUMP_CLASH", "1"),
                ("KM_BRIDGE_DUMP_DEP_CHAIN", "1"),
            ][..],
        ),
        (
            "ht_bridge+no_sat+dump_clash",
            &[
                ("KM_ROUTE", "ht_bridge"),
                ("KM_HT_NO_SATURATION", "1"),
                ("KM_BRIDGE_DUMP_CLASH", "1"),
            ][..],
        ),
    ] {
        let got = classify_path(&format!("a14_d3_{label}"), &path, env);
        assert_eq!(got, want, "a14_d3 [{label}] mismatch");
    }
}
