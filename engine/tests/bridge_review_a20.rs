//! Regression tests for all minimal soundness and completeness witnesses from
//! adversarial review a20 (`engine/tests/fixtures/review_a20/*.ofn`).
//!
//! Every fixture is verified for exact consistency, unsatisfiable class set,
//! and transitive subsumption closure matching HermiT 1.4.5.519 across the
//! default `auto` route and the Konclude-HT bridge routes (including
//! lookahead/choice/saturation toggles).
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

fn run_km_classify(path: &Path, env: &[(&str, &str)]) -> std::process::Output {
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
    cmd.args(["classify", "--lenient", "--unknown-datatypes=free"])
        .arg(path)
        .output()
        .expect("run km classify")
}

fn classify_path(name: &str, path: &Path, env: &[(&str, &str)]) -> Answer {
    let output = run_km_classify(path, env);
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

fn fixture_path(file: &str) -> std::path::PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/review_a20")
        .join(file)
}

fn check_exact_all_routes(
    file: &str,
    expected_unsat: &[&str],
    expected_subs: &[(&str, &str)],
) {
    let path = fixture_path(file);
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
        let got = classify_path(&format!("{file}_{label}"), &path, env);
        assert_eq!(got, want, "{file} [{label}] mismatch");
    }
}

// ---- Defect 1A: stale PRF_SATURATIONSUCCESSORCREATIONBLOCKINGCACHED on reuse ----

#[test]
fn a20_d1a_stale_succ_block_11cls_alchiq() {
    check_exact_all_routes(
        "a20_d1a_stale_succ_block_11cls_alchiq.ofn",
        &["Root"],
        &[
            ("D2a", "A1"),
            ("D2b", "A1"),
            ("Or3", "Bad"),
            ("Or4", "Bad"),
        ],
    );
}

#[test]
fn a20_d1a_stale_succ_block_atleast2() {
    check_exact_all_routes(
        "a20_d1a_stale_succ_block_atleast2.ofn",
        &["Root"],
        &[
            ("D2a", "A1"),
            ("D2b", "A1"),
            ("Or1", "U1"),
            ("Or2", "U2"),
            ("Or3", "Bad"),
            ("Or3", "T3"),
            ("Or3", "W"),
            ("Or4", "Bad"),
            ("Or4", "T4"),
            ("Or4", "W"),
            ("W", "Bad"),
        ],
    );
}

#[test]
fn a20_d1a_stale_succ_block_auto_alchiq() {
    check_exact_all_routes(
        "a20_d1a_stale_succ_block_auto_alchiq.ofn",
        &["Root"],
        &[
            ("D2a", "A1"),
            ("D2b", "A1"),
            ("Or1a", "U1"),
            ("Or1b", "U1"),
            ("Or2a", "U2"),
            ("Or2b", "U2"),
            ("Or3", "Bad"),
            ("Or3", "T3"),
            ("Or3", "W"),
            ("Or4", "Bad"),
            ("Or4", "T4"),
            ("Or4", "W"),
            ("W", "Bad"),
        ],
    );
}

#[test]
fn a20_d1a_stale_succ_block_auto_datatype() {
    let file = "a20_d1a_stale_succ_block_auto_datatype.ofn";
    let path = fixture_path(file);
    let want = want_answer(
        &["Root"],
        &[
            ("D2a", "A1"),
            ("D2b", "A1"),
            ("Or3", "Bad"),
            ("Or4", "Bad"),
        ],
    );
    let configs: &[(&str, &[(&str, &str)])] = &[
        ("auto", &[]),
        (
            "auto+no_or_lookahead",
            &[("KM_BRIDGE_SAT_NO_OR_LOOKAHEAD", "1")],
        ),
        ("auto+no_or_choice", &[("KM_BRIDGE_NO_OR_CHOICE", "1")]),
        ("auto+no_saturation", &[("KM_HT_NO_SATURATION", "1")]),
    ];
    for (label, env) in configs {
        let got = classify_path(&format!("{file}_{label}"), &path, env);
        assert_eq!(got, want, "{file} [{label}] mismatch");
    }
    // Under explicit `KM_ROUTE=ht_bridge`, datatype ABox assertions may decline
    // with exit code 3; if it returns 0, the answer must still match HermiT.
    let ht_out = run_km_classify(&path, &[("KM_ROUTE", "ht_bridge")]);
    if ht_out.status.success() {
        let parsed: serde_json::Value = serde_json::from_slice(&ht_out.stdout).unwrap();
        assert_eq!(normalise(&parsed), want, "{file} [ht_bridge] mismatch");
    } else {
        assert_eq!(
            ht_out.status.code(),
            Some(3),
            "{file} [ht_bridge] unexpected status {:?}: {}",
            ht_out.status,
            String::from_utf8_lossy(&ht_out.stderr)
        );
    }
}

#[test]
fn a20_d1a_stale_succ_block_qualified_q() {
    check_exact_all_routes(
        "a20_d1a_stale_succ_block_qualified_q.ofn",
        &["Root"],
        &[
            ("D2a", "A1"),
            ("D2b", "A1"),
            ("Or1", "U1"),
            ("Or2", "U2"),
            ("Or3", "T3"),
            ("Or4", "T4"),
            ("W", "Bad"),
            ("W", "Q"),
        ],
    );
}

#[test]
fn a20_d1a_stale_succ_block_subsumption() {
    check_exact_all_routes(
        "a20_d1a_stale_succ_block_subsumption.ofn",
        &["Trigger"],
        &[
            ("D2a", "A1"),
            ("D2b", "A1"),
            ("Or3", "Bad"),
            ("Or4", "Bad"),
            ("Root", "Target"),
        ],
    );
}

// ---- Defect 1B: eager unblocking on forward-only functional successors ----

#[test]
fn a20_d1b_a15_regression_15cls_alchiq() {
    check_exact_all_routes(
        "a20_d1b_a15_regression_15cls_alchiq.ofn",
        &["Root"],
        &[
            ("D2a", "A1"),
            ("D2a", "A2"),
            ("D2b", "A1"),
            ("D2b", "A2"),
            ("Par", "NotBad"),
        ],
    );
}

#[test]
fn a20_d1b_a15_regression_subsumption() {
    check_exact_all_routes(
        "a20_d1b_a15_regression_subsumption.ofn",
        &["Trigger"],
        &[
            ("D2a", "A1"),
            ("D2a", "A2"),
            ("D2b", "A1"),
            ("D2b", "A2"),
            ("Par", "NotBad"),
            ("Root", "Target"),
        ],
    );
}
