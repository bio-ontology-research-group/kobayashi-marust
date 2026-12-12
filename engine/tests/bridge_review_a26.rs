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
            ("KM_HT_NO_SAT_CACHED_SUCCESSOR_ABSORPTION", "1"),
        ],
    ),
    (
        "ht_bridge+no_sat+no_sat_cached_succ_absorp",
        &[
            ("KM_ROUTE", "ht_bridge"),
            ("KM_HT_NO_SATURATION", "1"),
            ("KM_HT_NO_SAT_CACHED_SUCCESSOR_ABSORPTION", "1"),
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

#[test]
fn a27_d2b_forall_resolution_no_pingpong() {
    // Regression for s08/s06 ping-pong when `update_role_all_concepts_extensions`
    // resolves a forwarded functional successor to a richer node and deactivates
    // the original entry while `anc` holds ∀inv(r2).C.
    check_inline_all_routes(
        "d2b_forall_no_pingpong",
        "Prefix(:=<http://example.org/a27rand#>)
Ontology(<http://example.org/a27rand#a27_f3_0764>
  Declaration(Class(:K0))
  Declaration(Class(:K1))
  Declaration(Class(:K2))
  Declaration(Class(:K3))
  Declaration(Class(:K4))
  Declaration(ObjectProperty(:f))
  Declaration(ObjectProperty(:q))
  Declaration(ObjectProperty(:r1))
  Declaration(ObjectProperty(:r2))
  Declaration(ObjectProperty(:s))
  FunctionalObjectProperty(:f)
  FunctionalObjectProperty(:q)
  SubObjectPropertyOf(:r1 :f)
  SubObjectPropertyOf(:r2 :f)
  SubObjectPropertyOf(:r2 :s)
  SubObjectPropertyOf(:s ObjectInverseOf(:q))
  SubObjectPropertyOf(:r1 :s)
  SubClassOf(:K1 ObjectSomeValuesFrom(ObjectInverseOf(:f) :K1))
  SubClassOf(:K1 ObjectSomeValuesFrom(:r2 :K1))
  SubClassOf(:K1 ObjectAllValuesFrom(ObjectInverseOf(:r2) ObjectComplementOf(:K1)))
  SubClassOf(:K4 ObjectSomeValuesFrom(ObjectInverseOf(:s) ObjectMinCardinality(2 ObjectInverseOf(:r2) :K4)))
  SubClassOf(:K1 ObjectIntersectionOf(ObjectAllValuesFrom(ObjectInverseOf(:f) :K4) ObjectAllValuesFrom(:q :K4)))
)",
        &["K1", "K4"],
        &[],
    );
}

#[test]
fn a27_value_singleton_opt_b4_blocking() {
    // Regression for `a14_r1/l_0167`: a `DataHasValue` value-singleton carrier
    // merged to depth <= pred.depth must qualify as a nominal successor in
    // OPT B4 so A-blocking still terminates.
    check_inline_all_routes(
        "value_singleton_opt_b4",
        "Prefix(:=<http://example.org/a14r1#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a14r1/l_0167>
  Declaration(Class(:C0))
  Declaration(Class(:C1))
  Declaration(Class(:C2))
  Declaration(Class(:C3))
  Declaration(Class(:C4))
  Declaration(Class(:C5))
  Declaration(Class(:C6))
  Declaration(Class(:C7))
  Declaration(Class(:C8))
  Declaration(Class(:C9))
  Declaration(ObjectProperty(:h0))
  Declaration(ObjectProperty(:r0))
  Declaration(ObjectProperty(:r1))
  Declaration(DataProperty(:d0))
  DisjointClasses(:C1 :C4)
  DisjointClasses(:C6 :C3)
  DisjointClasses(:C0 :C8)
  EquivalentClasses(:C0 ObjectMinCardinality(2 :r1 :C3))
  EquivalentClasses(:C1 DataMaxCardinality(1 :d0 xsd:integer))
  SubClassOf(:C2 ObjectComplementOf(:C0))
  SubClassOf(:C2 ObjectUnionOf(:C5 :C8))
  SubClassOf(:C2 ObjectExactCardinality(2 :r0 :C3))
  SubClassOf(:C7 ObjectAllValuesFrom(ObjectInverseOf(:h0) :C7))
  SubClassOf(:C1 ObjectComplementOf(ObjectMinCardinality(1 :h0 :C2)))
  SubClassOf(:C1 ObjectExactCardinality(1 :h0))
  SubClassOf(:C8 DataHasValue(:d0 \"a\"^^xsd:string))
  SubClassOf(:C8 ObjectAllValuesFrom(:h0 ObjectUnionOf(:C1 :C5)))
  SubClassOf(:C2 ObjectMaxCardinality(1 ObjectInverseOf(:r0) :C3))
  SubClassOf(:C1 ObjectComplementOf(ObjectMaxCardinality(1 ObjectInverseOf(:r0) :C2)))
  SubClassOf(:C8 DataMaxCardinality(1 :d0 xsd:string))
  SubClassOf(:C5 DataAllValuesFrom(:d0 xsd:integer))
  SubClassOf(:C7 DataMaxCardinality(1 :d0 xsd:integer))
  SubClassOf(:C4 ObjectIntersectionOf(:C7 :C8))
  SubClassOf(:C3 ObjectComplementOf(ObjectMinCardinality(2 ObjectInverseOf(:r0) :C7)))
)",
        &["C4"],
        &[("C7", "C1")],
    );
}

#[test]
fn a27_d2b_clashed_extension_no_copy_chain() {
    // Regression for `a20_r1/fa_0017` and `rand_a27/a27_f3_0056`: extending an
    // already directly clashed saturation node with an opposite-polarity
    // universal filler must short-circuit instead of spawning an unbounded
    // chain of identical clashed copies.
    check_inline_all_routes(
        "d2b_clashed_no_copy_chain_fa0017",
        "Prefix(:=<http://example.org/a20r1#>)
Ontology(<http://example.org/a20r1/fa_0017>
  Declaration(Class(:C0))
  Declaration(Class(:C1))
  Declaration(Class(:C2))
  Declaration(Class(:C3))
  Declaration(Class(:C4))
  Declaration(Class(:C5))
  Declaration(ObjectProperty(:p0))
  Declaration(ObjectProperty(:r0))
  Declaration(ObjectProperty(:r1))
  Declaration(ObjectProperty(:s0))
  SubObjectPropertyOf(:r0 :s0)
  SubObjectPropertyOf(:r1 :s0)
  FunctionalObjectProperty(:s0)
  DisjointClasses(:C0 :C2)
  SubClassOf(:C0 ObjectSomeValuesFrom(:r0 :C1))
  SubClassOf(:C0 ObjectMinCardinality(2 :r1 :C4))
  SubClassOf(:C0 ObjectUnionOf(:C0 :C2))
  SubClassOf(:C1 ObjectAllValuesFrom(:r0 :C3))
  SubClassOf(:C4 ObjectUnionOf(:C0 :C3))
  EquivalentClasses(:C5 ObjectSomeValuesFrom(:s0 :C4))
  SubClassOf(:C2 ObjectMaxCardinality(2 :r0 :C3))
  SubClassOf(:C0 ObjectUnionOf(:C3 :C2))
  EquivalentClasses(:C4 ObjectSomeValuesFrom(:r1 :C4))
  SubClassOf(:C0 ObjectMinCardinality(2 ObjectInverseOf(:r0) :C5))
  SubClassOf(:C2 ObjectMaxCardinality(1 :s0 :C3))
  SubClassOf(:C2 ObjectAllValuesFrom(ObjectInverseOf(:r0) :C2))
  SubClassOf(:C3 ObjectAllValuesFrom(ObjectInverseOf(:s0) ObjectIntersectionOf(:C0 :C5)))
)",
        &["C0", "C4", "C5"],
        &[],
    );
    check_inline_all_routes(
        "d2b_clashed_no_copy_chain_f3_0056",
        "Prefix(:=<http://example.org/a27rand#>)
Ontology(<http://example.org/a27rand#a27_f3_0056>
  Declaration(Class(:K0))
  Declaration(Class(:K1))
  Declaration(Class(:K2))
  Declaration(Class(:K3))
  Declaration(Class(:K4))
  Declaration(Class(:K5))
  Declaration(Class(:K6))
  Declaration(Class(:K7))
  Declaration(Class(:K8))
  Declaration(ObjectProperty(:f))
  Declaration(ObjectProperty(:q))
  Declaration(ObjectProperty(:r1))
  Declaration(ObjectProperty(:r2))
  Declaration(ObjectProperty(:s))
  FunctionalObjectProperty(:f)
  FunctionalObjectProperty(:q)
  SubObjectPropertyOf(:r1 :f)
  SubObjectPropertyOf(:r2 :f)
  SubObjectPropertyOf(:r2 ObjectInverseOf(:q))
  SubObjectPropertyOf(:r1 :s)
  SubClassOf(:K0 ObjectMinCardinality(2 ObjectInverseOf(:r1) :K1))
  SubClassOf(:K1 ObjectSomeValuesFrom(:r2 :K2))
  SubClassOf(:K0 ObjectMinCardinality(3 :r1 ObjectAllValuesFrom(ObjectInverseOf(:r2) ObjectComplementOf(:K1))))
  SubClassOf(:K1 ObjectIntersectionOf(ObjectIntersectionOf(:K3 ObjectComplementOf(:K6)) ObjectComplementOf(:K4)))
  SubClassOf(:K8 ObjectMaxCardinality(2 ObjectInverseOf(:r1) ObjectAllValuesFrom(ObjectInverseOf(:r2) ObjectComplementOf(:K1))))
  SubClassOf(:K2 ObjectUnionOf(ObjectMinCardinality(2 ObjectInverseOf(:s) :K0) ObjectMaxCardinality(0 ObjectInverseOf(:r2) :K1)))
  SubClassOf(:K6 ObjectAllValuesFrom(ObjectInverseOf(:q) ObjectIntersectionOf(ObjectComplementOf(:K2) :K8)))
  SubClassOf(:K7 ObjectUnionOf(ObjectUnionOf(:K1 :K1) ObjectMinCardinality(3 ObjectInverseOf(:f) :K7)))
)",
        &["K0", "K1"],
        &[],
    );
}

#[test]
fn a27_opt_b3_polarity_s_0102() {
    // Regression for `a14_r2/s_0102`: OPT B3 (`u19.rs`) previously called the
    // polarity-blind `contains_individual_node_concepts` overload, miscounting
    // blocker role-successors explicitly qualified with `¬C` as satisfying `C`
    // and preventing pairwise/A-blocking from terminating.
    check_inline_all_routes(
        "opt_b3_polarity_s_0102",
        "Prefix(:=<http://example.org/a14r2#>)
Ontology(<http://example.org/a14r2/s_0102>
  Declaration(Class(:C0))
  Declaration(Class(:C1))
  Declaration(Class(:C2))
  Declaration(Class(:C3))
  Declaration(Class(:C4))
  Declaration(Class(:C5))
  Declaration(Class(:C6))
  Declaration(Class(:C7))
  Declaration(Class(:C8))
  Declaration(ObjectProperty(:q0))
  Declaration(ObjectProperty(:s0))
  Declaration(ObjectProperty(:s1))
  Declaration(ObjectProperty(:t0))
  SubObjectPropertyOf(:s0 :t0)
  SubObjectPropertyOf(:s1 :t0)
  DisjointClasses(:C5 :C6)
  DisjointClasses(:C7 :C1)
  SubClassOf(:C8 ObjectUnionOf(:C5 :C6))
  SubClassOf(:C6 ObjectUnionOf(:C1 :C7))
  SubClassOf(:C0 ObjectComplementOf(ObjectMinCardinality(2 ObjectInverseOf(:t0) :C2)))
  SubClassOf(:C5 ObjectComplementOf(ObjectMaxCardinality(2 ObjectInverseOf(:s1) :C0)))
  SubClassOf(:C7 ObjectAllValuesFrom(:t0 ObjectUnionOf(:C6 :C7)))
  SubClassOf(:C5 ObjectExactCardinality(1 ObjectInverseOf(:t0) :C3))
  SubClassOf(:C5 ObjectAllValuesFrom(:s1 ObjectUnionOf(:C5 :C6)))
  SubClassOf(:C3 ObjectExactCardinality(1 ObjectInverseOf(:s0) :C3))
  SubClassOf(:C8 ObjectComplementOf(ObjectMaxCardinality(2 :s1 :C2)))
  SubClassOf(:C4 ObjectSomeValuesFrom(ObjectInverseOf(:q0) :C7))
  SubClassOf(:C2 ObjectSomeValuesFrom(ObjectInverseOf(:t0) :C5))
  SubClassOf(:C7 ObjectSomeValuesFrom(ObjectInverseOf(:t0) :C8))
  SubClassOf(:C2 ObjectSomeValuesFrom(ObjectInverseOf(:s0) :C4))
  SubClassOf(:C3 ObjectSomeValuesFrom(:s1 :C4))
  SubClassOf(:C7 ObjectAllValuesFrom(ObjectInverseOf(:s0) ObjectUnionOf(:C3 :C2)))
  SubClassOf(:C8 :C6)
  SubClassOf(:C3 ObjectAllValuesFrom(:t0 ObjectUnionOf(:C8 :C3)))
)",
        &[],
        &[("C5", "C3"), ("C8", "C6")],
    );
}

#[test]
fn a27_r3f3_0073_nominal_cache_loss_rearms_blocking() {
    // Regression for `a26_r3/a26_r3f3_0073`: when a saturation-cached node
    // skips blocker search (`u19.rs`, clearing `PRF_BLOCKINGRETESTDUEDIRECTMODIFIED`)
    // and a value-shortcut rule then adds a nominal connection whose ancestor
    // invalidation (`u16.rs`) strips `PRF_SATURATIONBLOCKINGCACHED`, blocking
    // retest must be re-armed so subsequent generating rules cannot expand an
    // unblocked chain forever.
    check_inline_all_routes(
        "r3f3_0073_nominal_cache_loss",
        "Prefix(:=<http://example.org/a26r3#>)
Ontology(<http://example.org/a26r3#a26_r3f3_0073>
  Declaration(Class(:C0))
  Declaration(Class(:C1))
  Declaration(Class(:C2))
  Declaration(Class(:C3))
  Declaration(Class(:C4))
  Declaration(Class(:C5))
  Declaration(Class(:C6))
  Declaration(Class(:C7))
  Declaration(ObjectProperty(:p))
  Declaration(ObjectProperty(:q))
  Declaration(ObjectProperty(:r))
  Declaration(ObjectProperty(:s))
  Declaration(NamedIndividual(:a0))
  Declaration(NamedIndividual(:a1))
  DisjointClasses(:C0 :C1)
  DifferentIndividuals(:a0 :a1)
  SubObjectPropertyOf(:s ObjectInverseOf(:r))
  SubObjectPropertyOf(:s :p)
  ObjectPropertyAssertion(:r :a0 :a1)
  SubClassOf(:C7 ObjectUnionOf(:C3 :C7))
  SubClassOf(:C1 ObjectMinCardinality(2 :q :C0))
  SubClassOf(:C5 ObjectSomeValuesFrom(:r :C5))
  SubClassOf(:C6 ObjectSomeValuesFrom(ObjectInverseOf(:s) ObjectOneOf(:a1)))
  SubClassOf(:C1 ObjectUnionOf(:C5 :C4))
  SubClassOf(:C5 ObjectSomeValuesFrom(:s :C5))
  SubClassOf(:C1 :C1)
  SubClassOf(:C6 ObjectSomeValuesFrom(:s :C7))
  SubClassOf(:C6 ObjectMinCardinality(2 :s :C6))
  SubClassOf(:C0 ObjectMinCardinality(2 :p :C6))
  SubClassOf(:C3 ObjectMaxCardinality(2 ObjectInverseOf(:p)))
  SubClassOf(:C1 ObjectAllValuesFrom(:p :C4))
  SubClassOf(:C2 ObjectSomeValuesFrom(ObjectInverseOf(:r) ObjectOneOf(:a0)))
)",
        &[],
        &[],
    );
}

fn run_km_classify_full_iri(
    name: &str,
    ofn_text: &str,
    extra_args: &[&str],
    env: &[(&str, &str)],
    timeout: Duration,
) -> Answer {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp_dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"));
    let _ = std::fs::create_dir_all(&tmp_dir);
    let ofn_path = tmp_dir.join(format!("a27-d10-{name}-{}-{seq}.ofn", std::process::id()));
    std::fs::write(&ofn_path, ofn_text).expect("write inline d10 fixture");
    let stdout_path = tmp_dir.join(format!("a27-d10-{name}-{}-{seq}.out", std::process::id()));
    let stderr_path = tmp_dir.join(format!("a27-d10-{name}-{}-{seq}.err", std::process::id()));
    let stdout_file = std::fs::File::create(&stdout_path).expect("create stdout capture");
    let stderr_file = std::fs::File::create(&stderr_path).expect("create stderr capture");

    let mut cmd = Command::new(env!("CARGO_BIN_EXE_km"));
    for (k, _) in std::env::vars() {
        if k.starts_with("KM_") {
            cmd.env_remove(k);
        }
    }
    cmd.env("KM_THREADS", "1");
    for (k, v) in env {
        cmd.env(k, v);
    }
    cmd.args(["classify", "--iris", "full"])
        .args(extra_args)
        .arg(&ofn_path)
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
            let _ = std::fs::remove_file(&ofn_path);
            let _ = std::fs::remove_file(&stdout_path);
            let _ = std::fs::remove_file(&stderr_path);
            panic!("{name} ({extra_args:?}, {env:?}) timed out; stderr:\n{stderr}");
        }
        std::thread::sleep(Duration::from_millis(10));
    };
    let stdout = std::fs::read(&stdout_path).unwrap_or_default();
    let stderr = std::fs::read_to_string(&stderr_path).unwrap_or_default();
    let _ = std::fs::remove_file(&ofn_path);
    let _ = std::fs::remove_file(&stdout_path);
    let _ = std::fs::remove_file(&stderr_path);
    assert!(
        status.success(),
        "{name} ({extra_args:?}, {env:?}) failed (status {status:?}): {stderr}"
    );
    let parsed: serde_json::Value = serde_json::from_slice(&stdout).unwrap();
    let consistent = parsed["consistent"].as_bool().unwrap();
    if !consistent {
        return (false, BTreeSet::new(), BTreeSet::new());
    }
    let top = "http://www.w3.org/2002/07/owl#Thing";
    let bot = "http://www.w3.org/2002/07/owl#Nothing";
    let unsat: BTreeSet<String> = parsed["unsatisfiable"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap().to_string())
        .filter(|s| s != top && s != bot)
        .collect();
    let edges: Vec<(String, String)> = parsed["subsumptions"]
        .as_array()
        .unwrap()
        .iter()
        .map(|pair| {
            let arr = pair.as_array().unwrap();
            (
                arr[0].as_str().unwrap().to_string(),
                arr[1].as_str().unwrap().to_string(),
            )
        })
        .filter(|(a, b)| a != top && b != top && a != bot && b != bot)
        .collect();
    let subs = transitive_closure(&edges, &unsat);
    (true, subs, unsat)
}

#[test]
fn a27_d10a_ht_bridge_plain_and_extended_modes() {
    // Regression for review-a28 witness `d10a_ht_bridge_incompleteness_plain.ofn`
    // (commit 73f6c72e8): `tag:_u1 ⊑ b:a.b` and `b:a.b ⊑ café ⊔ ¬tag:_u1` with
    // `EquivalentClasses(b:a.b x:y)` and native ABox assertions. Previously
    // regressed on plain `classify` by `8ea05dabd` (enabling per-node `or_choice`
    // on native-ABox ontologies), exposing the `SATURATION_SUBSTITUTE_MODE`
    // opposite-polarity bug fixed by `9b205790e`.
    let ofn = r#"Prefix(:=<http://ex.org/f1v2_524/>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Prefix(a:=<http://ex.org/f1v2_524/nest/>)
Prefix(b:=<http://ex.org/f1v2_524/nest/x_>)
Prefix(tag:=<http://ex.org/f1v2_524/t#>)
Ontology(<http://ex.org/f1v2_524>
  Declaration(Class(:A))
  Declaration(Class(tag:_u1))
  Declaration(Class(b:a.b))
  Declaration(Class(<http://ex.org/f1v2_524/café>))
  Declaration(Class(<http://ex.org/f1v2_524/x:y>))
  Declaration(ObjectProperty(:r0))
  Declaration(ObjectProperty(:r1))
  Declaration(ObjectProperty(a:x_r2))
  Declaration(DataProperty(:d0))
  Declaration(NamedIndividual(:i0))
  Declaration(NamedIndividual(:i1))
  Declaration(NamedIndividual(:i2))
  SubClassOf(<http://ex.org/f1v2_524/café> ObjectAllValuesFrom(:r1 <http://ex.org/f1v2_524/x:y>))
  DisjointClasses(:A <http://ex.org/f1v2_524/café>)
  SubClassOf(<http://ex.org/f1v2_524/café> ObjectSomeValuesFrom(:r1 <http://ex.org/f1v2_524/x:y>))
  SubClassOf(tag:_u1 b:a.b)
  SubClassOf(b:a.b ObjectSomeValuesFrom(a:x_r2 :A))
  SubClassOf(b:a.b ObjectUnionOf(<http://ex.org/f1v2_524/café> ObjectComplementOf(tag:_u1)))
  SubClassOf(<http://ex.org/f1v2_524/x:y> ObjectSomeValuesFrom(:r1 :A))
  EquivalentClasses(b:a.b <http://ex.org/f1v2_524/x:y>)
  SubObjectPropertyOf(b:r2 :r0)
  SubObjectPropertyOf(:r1 a:x_r2)
  SameIndividual(:i1 :i2)
  ObjectPropertyAssertion(a:x_r2 :i0 :i1)
  FunctionalObjectProperty(:r0)
  FunctionalObjectProperty(:r1)
  ObjectPropertyAssertion(:r0 :i2 :i2)
)
"#;
    let want_subs: BTreeSet<(String, String)> = [
        (
            "http://ex.org/f1v2_524/nest/x_a.b",
            "http://ex.org/f1v2_524/x:y",
        ),
        (
            "http://ex.org/f1v2_524/t#_u1",
            "http://ex.org/f1v2_524/café",
        ),
        (
            "http://ex.org/f1v2_524/t#_u1",
            "http://ex.org/f1v2_524/nest/x_a.b",
        ),
        (
            "http://ex.org/f1v2_524/t#_u1",
            "http://ex.org/f1v2_524/x:y",
        ),
        (
            "http://ex.org/f1v2_524/x:y",
            "http://ex.org/f1v2_524/nest/x_a.b",
        ),
    ]
    .into_iter()
    .map(|(a, b)| (a.to_string(), b.to_string()))
    .collect();
    let want: Answer = (true, want_subs, BTreeSet::new());

    let modes: &[(&str, &[&str], &[(&str, &str)])] = &[
        ("auto", &[], &[]),
        ("ht_bridge", &[], &[("KM_ROUTE", "ht_bridge")]),
        (
            "ht_bridge_nosat",
            &[],
            &[("KM_ROUTE", "ht_bridge"), ("KM_HT_NO_SATURATION", "1")],
        ),
        ("data_properties", &["--data-properties"], &[]),
        ("realize_values", &["--realize", "--values"], &[]),
    ];
    for &(label, args, env) in modes {
        let got = run_km_classify_full_iri(
            &format!("d10a_{label}"),
            ofn,
            args,
            env,
            Duration::from_secs(15),
        );
        assert_eq!(got, want, "d10a mismatch in mode {label}");
    }
}

#[test]
fn a27_d10b_ht_bridge_domain_negated_disjunct_all_modes() {
    // Regression for review-a28 witness `d10b_ht_bridge_incompleteness_extended.ofn`
    // (commit 73f6c72e8): `Z ⊑ U ⊑ ∃r0.V`, `Domain(r0, X)`, `X ⊑ Y ⊔ ¬Z` must
    // derive `Z ⊑ Y` across plain `auto`, `ht_bridge`, `ht_bridge + nosat`,
    // `--data-properties`, and `--realize --values`.
    let clean_ofn = r#"Prefix(:=<http://ex.org/d10b/>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://ex.org/d10b>
  Declaration(Class(:Z))
  Declaration(Class(:U))
  Declaration(Class(:V))
  Declaration(Class(:X))
  Declaration(Class(:Y))
  Declaration(ObjectProperty(:r0))
  Declaration(DataProperty(:d0))
  Declaration(NamedIndividual(:i0))
  SubClassOf(:X ObjectUnionOf(:Y ObjectComplementOf(:Z)))
  SubClassOf(:Z :U)
  SubClassOf(:U ObjectSomeValuesFrom(:r0 :V))
  ObjectPropertyDomain(:r0 :X)
)
"#;
    let want_clean_subs: BTreeSet<(String, String)> = [
        ("http://ex.org/d10b/U", "http://ex.org/d10b/X"),
        ("http://ex.org/d10b/Z", "http://ex.org/d10b/U"),
        ("http://ex.org/d10b/Z", "http://ex.org/d10b/X"),
        ("http://ex.org/d10b/Z", "http://ex.org/d10b/Y"),
    ]
    .into_iter()
    .map(|(a, b)| (a.to_string(), b.to_string()))
    .collect();
    let want_clean: Answer = (true, want_clean_subs, BTreeSet::new());

    let literal_d10b = r#"Prefix(:=<http://ex.org/f1v2_889/>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Prefix(a:=<http://ex.org/f1v2_889/nest/>)
Prefix(b:=<http://ex.org/f1v2_889/nest/x_>)
Prefix(tag:=<http://ex.org/f1v2_889/t#>)
Ontology(<http://ex.org/f1v2_889>
  Declaration(Class(<http://ex.org/f1v2_889/a.b>))
  Declaration(Class(:café))
  Declaration(Class(tag:_u1))
  Declaration(Class(a:x_A))
  Declaration(Class(<http://ex.org/f1v2_889/x:y>))
  Declaration(Class(<tag:A>))
  Declaration(Class(tag:A))
  Declaration(Class(<owl:Thing>))
  Declaration(ObjectProperty(:r0))
  Declaration(ObjectProperty(:r1))
  Declaration(ObjectProperty(a:x_r2))
  Declaration(ObjectProperty(:café))
  Declaration(DataProperty(:d0))
  Declaration(NamedIndividual(:i0))
  Declaration(NamedIndividual(:i1))
  Declaration(NamedIndividual(:i2))
  Declaration(NamedIndividual(<http://ex.org/f1v2_889/a.b>))
  SubClassOf(a:x_A ObjectUnionOf(<http://ex.org/f1v2_889/x:y> ObjectComplementOf(<tag:A>)))
  SubClassOf(<tag:A> tag:_u1)
  SubClassOf(tag:_u1 ObjectSomeValuesFrom(:r0 <http://ex.org/f1v2_889/a.b>))
  ObjectPropertyDomain(:r0 a:x_A)
)
"#;

    let modes: &[(&str, &[&str], &[(&str, &str)])] = &[
        ("auto", &[], &[]),
        ("ht_bridge", &[], &[("KM_ROUTE", "ht_bridge")]),
        (
            "ht_bridge_nosat",
            &[],
            &[("KM_ROUTE", "ht_bridge"), ("KM_HT_NO_SATURATION", "1")],
        ),
        ("data_properties", &["--data-properties"], &[]),
        ("realize_values", &["--realize", "--values"], &[]),
    ];
    for &(label, args, env) in modes {
        let got_clean = run_km_classify_full_iri(
            &format!("d10b_clean_{label}"),
            clean_ofn,
            args,
            env,
            Duration::from_secs(15),
        );
        assert_eq!(got_clean, want_clean, "d10b clean shape mismatch in {label}");

        let (cons, subs, unsat) = run_km_classify_full_iri(
            &format!("d10b_lit_{label}"),
            literal_d10b,
            args,
            env,
            Duration::from_secs(15),
        );
        assert!(cons && unsat.is_empty(), "d10b literal consistency/unsat in {label}");
        // Accept either post-635253125 `<tag:A>` -> `"tag:A"` or pre-635253125
        // expansion `"http://ex.org/f1v2_889/t#A"` so this engine regression
        // holds cleanly both before and after merging the parallel frontend branch.
        let has_entailed = subs.contains(&(
            "tag:A".to_string(),
            "http://ex.org/f1v2_889/x:y".to_string(),
        )) || subs.contains(&(
            "http://ex.org/f1v2_889/t#A".to_string(),
            "http://ex.org/f1v2_889/x:y".to_string(),
        ));
        assert!(
            has_entailed,
            "d10b literal missed `<tag:A> ⊑ x:y` in {label}: got {subs:?}"
        );
        assert_eq!(
            subs.len(),
            4,
            "d10b literal expected 4 subsumptions in {label}: got {subs:?}"
        );
    }
}
