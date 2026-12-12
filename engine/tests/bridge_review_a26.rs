//! Regression tests for all witnesses from adversarial review a26
//! (`engine/tests/fixtures/review_a26/*.ofn`) plus generalized sibling
//! witnesses for saturation substitution and functional ancestor-successor
//! merges.
//!
//! Every fixture is verified for exact consistency, unsatisfiable class set,
//! and transitive subsumption closure matching HermiT 1.4.5.519 across the
//! default `auto` route and the Konclude-HT bridge routes (including
//! lookahead, choice, saturation, and cached-absorption toggles).
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

type Answer = (bool, BTreeSet<(String, String)>, BTreeSet<String>);

static TMP_SEQ: AtomicUsize = AtomicUsize::new(0);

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

fn run_km_classify_timed(
    name: &str,
    path: &Path,
    env: &[(&str, &str)],
    timeout: Duration,
) -> (Answer, Duration) {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp_dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"));
    let _ = std::fs::create_dir_all(&tmp_dir);
    let stdout_path = tmp_dir.join(format!("a26-{}-{seq}.out", std::process::id()));
    let stderr_path = tmp_dir.join(format!("a26-{}-{seq}.err", std::process::id()));
    let stdout_file = std::fs::File::create(&stdout_path).expect("create stdout capture");
    let stderr_file = std::fs::File::create(&stderr_path).expect("create stderr capture");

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
        .stdout(Stdio::from(stdout_file))
        .stderr(Stdio::from(stderr_file));

    let started = Instant::now();
    let mut child = cmd.spawn().expect("spawn km classify");
    let status = loop {
        if let Some(status) = child.try_wait().expect("poll km classify") {
            break status;
        }
        if started.elapsed() >= timeout {
            let _ = child.kill();
            let _ = child.wait();
            let stderr = std::fs::read_to_string(&stderr_path).unwrap_or_default();
            let _ = std::fs::remove_file(&stdout_path);
            let _ = std::fs::remove_file(&stderr_path);
            panic!(
                "{name} ({env:?}) exceeded timeout {:?}; stderr:\n{stderr}",
                timeout
            );
        }
        std::thread::sleep(Duration::from_millis(10));
    };
    let elapsed = started.elapsed();
    let stdout = std::fs::read(&stdout_path).unwrap_or_default();
    let stderr = std::fs::read_to_string(&stderr_path).unwrap_or_default();
    let _ = std::fs::remove_file(&stdout_path);
    let _ = std::fs::remove_file(&stderr_path);
    assert!(
        status.success(),
        "{name} ({env:?}) failed (status {status:?}): {stderr}"
    );
    let parsed: serde_json::Value = serde_json::from_slice(&stdout).unwrap();
    (normalise(&parsed), elapsed)
}

fn want_answer(expected_unsat: &[&str], expected_subs: &[(&str, &str)]) -> Answer {
    let want_unsat: BTreeSet<String> = expected_unsat.iter().map(|s| s.to_string()).collect();
    let want_subs: BTreeSet<(String, String)> = expected_subs
        .iter()
        .map(|(a, b)| (a.to_string(), b.to_string()))
        .collect();
    (true, want_subs, want_unsat)
}

fn fixture_path(file: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/review_a26")
        .join(file)
}

fn check_exact_all_routes(
    file: &str,
    expected_unsat: &[&str],
    expected_subs: &[(&str, &str)],
    timeout: Duration,
    extra_configs: &[(&str, &[(&str, &str)])],
) {
    let path = fixture_path(file);
    let base_configs: &[(&str, &[(&str, &str)])] = &[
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
    for &(label, env) in base_configs.iter().chain(extra_configs.iter()) {
        let (got, _elapsed) = run_km_classify_timed(&format!("{file}_{label}"), &path, env, timeout);
        assert_eq!(got, want, "{file} [{label}] mismatch");
    }
}

fn check_inline_all_routes(
    name: &str,
    ofn: &str,
    expected_unsat: &[&str],
    expected_subs: &[(&str, &str)],
) {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp_dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"));
    let _ = std::fs::create_dir_all(&tmp_dir);
    let path = tmp_dir.join(format!("a26-inline-{name}-{}-{seq}.ofn", std::process::id()));
    std::fs::write(&path, ofn).expect("write inline fixture");
    let configs: &[(&str, &[(&str, &str)])] = &[
        ("auto", &[]),
        ("ht_bridge", &[("KM_ROUTE", "ht_bridge")]),
        (
            "ht_bridge+no_or_lookahead+no_or_choice",
            &[
                ("KM_ROUTE", "ht_bridge"),
                ("KM_BRIDGE_SAT_NO_OR_LOOKAHEAD", "1"),
                ("KM_BRIDGE_NO_OR_CHOICE", "1"),
            ],
        ),
        (
            "ht_bridge+no_saturation",
            &[("KM_ROUTE", "ht_bridge"), ("KM_HT_NO_SATURATION", "1")],
        ),
    ];
    let want = want_answer(expected_unsat, expected_subs);
    for &(label, env) in configs {
        let (got, _) = run_km_classify_timed(
            &format!("{name}_{label}"),
            &path,
            env,
            Duration::from_secs(10),
        );
        assert_eq!(got, want, "{name} [{label}] mismatch");
    }
    let _ = std::fs::remove_file(&path);
}

// ---- Defect 1: non-termination on satexp + atmost merge ----

const NONTERM_EXTRA_CONFIGS: &[(&str, &[(&str, &str)])] = &[
    (
        "ht_bridge+no_sat_cached_succ_absorp",
        &[
            ("KM_ROUTE", "ht_bridge"),
            ("KM_HT_NO_SAT_CACHED_SUCC_ABSORP", "1"),
        ],
    ),
    (
        "ht_bridge+no_sat+no_sat_cached_succ_absorp",
        &[
            ("KM_ROUTE", "ht_bridge"),
            ("KM_HT_NO_SATURATION", "1"),
            ("KM_HT_NO_SAT_CACHED_SUCC_ABSORP", "1"),
        ],
    ),
];

#[test]
fn a26_d1_nonterm_4ax_alcq_nosat() {
    check_exact_all_routes(
        "a26_d1_nonterm_4ax_alcq_nosat.ofn",
        &[],
        &[("C0", "C2"), ("C0", "C4")],
        Duration::from_secs(10),
        NONTERM_EXTRA_CONFIGS,
    );
}

#[test]
fn a26_d1_nonterm_5ax_alchoq() {
    check_exact_all_routes(
        "a26_d1_nonterm_5ax_alchoq.ofn",
        &[],
        &[("C0", "C2"), ("C0", "C4")],
        Duration::from_secs(10),
        NONTERM_EXTRA_CONFIGS,
    );
}

#[test]
fn a26_d1_nonterm_6ax_alchoq_root() {
    check_exact_all_routes(
        "a26_d1_nonterm_6ax_alchoq_root.ofn",
        &[],
        &[("S4", "S6")],
        Duration::from_secs(10),
        NONTERM_EXTRA_CONFIGS,
    );
}

#[test]
fn a26_d1_nonterm_full_r3f1_0315() {
    check_exact_all_routes(
        "a26_d1_nonterm_full_r3f1_0315.ofn",
        &[],
        &[
            ("C0", "C2"),
            ("C0", "C4"),
            ("C1", "C0"),
            ("C1", "C2"),
            ("C1", "C3"),
            ("C1", "C4"),
            ("C1", "C5"),
            ("C3", "C0"),
            ("C3", "C2"),
            ("C3", "C4"),
            ("C3", "C5"),
            ("C4", "C2"),
            ("C7", "C0"),
            ("C7", "C2"),
            ("C7", "C4"),
            ("C7", "C5"),
            ("C7", "C6"),
        ],
        Duration::from_secs(10),
        NONTERM_EXTRA_CONFIGS,
    );
}

// ---- Defect 2A: saturation substitute node contradicted by opposite polarity ----

#[test]
fn a26_d2a_preexist_sat_or_lookahead_4ax() {
    check_exact_all_routes(
        "a26_d2a_preexist_sat_or_lookahead_4ax.ofn",
        &["S5", "S9"],
        &[],
        Duration::from_secs(10),
        &[],
    );
}

#[test]
fn a26_d2a_preexist_sat_or_lookahead_auto() {
    check_exact_all_routes(
        "a26_d2a_preexist_sat_or_lookahead_auto.ofn",
        &["S5", "S8", "S9"],
        &[("S1", "S7"), ("S6", "S7")],
        Duration::from_secs(10),
        &[],
    );
}

#[test]
fn a27_d2a_deterministic_backprop_substitute_contradiction() {
    check_inline_all_routes(
        "d2a_det_backprop",
        "Prefix(:=<http://example.org/a27#>)
Ontology(<http://example.org/a27#d2a_det_backprop>
  Declaration(Class(:S3))
  Declaration(Class(:S5))
  Declaration(Class(:T))
  Declaration(ObjectProperty(:r))
  SubClassOf(:S5 :S3)
  SubClassOf(:S3 ObjectSomeValuesFrom(:r :T))
  SubClassOf(:T ObjectAllValuesFrom(ObjectInverseOf(:r) ObjectComplementOf(:S5)))
)",
        &["S5"],
        &[],
    );
}

// ---- Defect 2B: deterministic ALCHIQ functional ancestor-successor merges ----

#[test]
fn a26_d2b_preexist_sat_det_alchiq_6ax() {
    check_exact_all_routes(
        "a26_d2b_preexist_sat_det_alchiq_6ax.ofn",
        &["K1"],
        &[],
        Duration::from_secs(10),
        &[],
    );
}

#[test]
fn a26_d2b_preexist_sat_det_alchiq_7ax_sub() {
    check_exact_all_routes(
        "a26_d2b_preexist_sat_det_alchiq_7ax_sub.ofn",
        &["Or1"],
        &[],
        Duration::from_secs(10),
        &[],
    );
}

#[test]
fn a26_d2b_preexist_sat_det_alchiq_auto() {
    check_exact_all_routes(
        "a26_d2b_preexist_sat_det_alchiq_auto.ofn",
        &["K0", "K1", "K2", "K3", "K5"],
        &[],
        Duration::from_secs(10),
        &[],
    );
}

#[test]
fn a26_d2b_preexist_sat_det_alchiq_auto_sub() {
    check_exact_all_routes(
        "a26_d2b_preexist_sat_det_alchiq_auto_sub.ofn",
        &["Child", "Grand", "Or1", "Par", "Root"],
        &[("A1", "Bad"), ("Trig", "Or2")],
        Duration::from_secs(10),
        &[],
    );
}

#[test]
fn a27_d2b_same_node_func_merge_cardinality() {
    // Generalized Defect 2B: `succ_sat_node == anc_sat_node` (both `:K1`).
    // Konclude 1138 also fails this case because both `s06` and `s08` skipped
    // forwarding `creation_role_linker` when `succ == anc`.
    check_inline_all_routes(
        "d2b_same_node_card",
        "Prefix(:=<http://example.org/a27#>)
Ontology(<http://example.org/a27#d2b_same_node_card>
  Declaration(Class(:K1))
  Declaration(ObjectProperty(:f))
  Declaration(ObjectProperty(:q))
  Declaration(ObjectProperty(:r1))
  Declaration(ObjectProperty(:r2))
  FunctionalObjectProperty(:f)
  FunctionalObjectProperty(:q)
  SubObjectPropertyOf(:r1 :f)
  SubObjectPropertyOf(:r2 :f)
  SubObjectPropertyOf(:r2 ObjectInverseOf(:q))
  SubClassOf(:K1 ObjectMinCardinality(2 ObjectInverseOf(:r1) :K1))
  SubClassOf(:K1 ObjectSomeValuesFrom(:r2 :K1))
)",
        &["K1"],
        &[],
    );
}

#[test]
fn a27_d2b_same_node_func_merge_backprop_forall() {
    // Generalized Defect 2B: `succ_sat_node == anc_sat_node` with ∀r2⁻.¬K1.
    check_inline_all_routes(
        "d2b_same_node_forall",
        "Prefix(:=<http://example.org/a27#>)
Ontology(<http://example.org/a27#d2b_same_node_forall>
  Declaration(Class(:K1))
  Declaration(ObjectProperty(:f))
  Declaration(ObjectProperty(:r1))
  Declaration(ObjectProperty(:r2))
  FunctionalObjectProperty(:f)
  SubObjectPropertyOf(:r1 :f)
  SubObjectPropertyOf(:r2 :f)
  SubClassOf(:K1 ObjectSomeValuesFrom(ObjectInverseOf(:r1) :K1))
  SubClassOf(:K1 ObjectSomeValuesFrom(:r2 :K1))
  SubClassOf(:K1 ObjectAllValuesFrom(ObjectInverseOf(:r2) ObjectComplementOf(:K1)))
)",
        &["K1"],
        &[],
    );
}

#[test]
fn a27_d2b_late_cardinality_bump_func_merge() {
    // Generalized Defect 2B: `A` gets `∃r1⁻.B` (count 1) and inherits `≥2 r1⁻.B`
    // via `C`, testing late cardinality bump `1 -> 2` through predecessor merge.
    check_inline_all_routes(
        "d2b_late_card_bump",
        "Prefix(:=<http://example.org/a27#>)
Ontology(<http://example.org/a27#d2b_late_card_bump>
  Declaration(Class(:A))
  Declaration(Class(:B))
  Declaration(Class(:C))
  Declaration(Class(:X))
  Declaration(ObjectProperty(:f))
  Declaration(ObjectProperty(:q))
  Declaration(ObjectProperty(:r1))
  Declaration(ObjectProperty(:r2))
  FunctionalObjectProperty(:f)
  FunctionalObjectProperty(:q)
  SubObjectPropertyOf(:r1 :f)
  SubObjectPropertyOf(:r2 :f)
  SubObjectPropertyOf(:r2 ObjectInverseOf(:q))
  SubClassOf(:A ObjectSomeValuesFrom(ObjectInverseOf(:r1) :B))
  SubClassOf(:A :C)
  SubClassOf(:C ObjectMinCardinality(2 ObjectInverseOf(:r1) :B))
  SubClassOf(:B ObjectSomeValuesFrom(:r2 :X))
)",
        &["A", "C"],
        &[],
    );
}
