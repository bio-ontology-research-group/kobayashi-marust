//! End-to-end regression tests for all 20 adversarial review-a21 witnesses
//! (A21-1/1e, A21-2, A21-3, A21-4a/4b, A21-5) plus unified IRI resolution,
//! whitespace-tolerant keyword checks, and incremental-session mode/Skolem isolation.

use std::collections::BTreeSet;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

fn witness(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../tests/review-a21")
        .join(name)
}

fn clean_km_cmd() -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_km"));
    for key in [
        "KM_ROUTE",
        "KM_SOURCE_SESSION",
        "KM_IRIS",
        "KM_NO_IDLE_OBJECT_PROPERTIES",
        "KM_NO_IDLE_DATA_PROPERTIES",
        "KM_NO_IDLE_RULES",
        "KM_NO_CLOSED_ENUMERATIONS",
        "KM_NO_HT_RULES",
        "KM_NO_RULE_CHAINS",
        "KM_NO_DATA_RULE_TABLES",
        "KM_NO_RULE_DATA_ATOMS",
        "KM_NO_RULE_COMPONENTS",
        "KM_NO_UNIVERSAL_ROLE_HUB",
        "KM_JSON_GRAPH_EDGES",
        "KM_LENIENT",
        "KM_UNKNOWN_DATATYPES",
        "KM_NO_INPROC_OFN",
        "KM_SYNTHETIC_ENTITIES_FILE",
        "KM_GROUND_RULE_COMPILED",
        "KM_QUERY_EXCLUDE_FILE",
    ] {
        cmd.env_remove(key);
    }
    cmd
}

fn run_classify(
    path: &Path,
    extra_args: &[&str],
    extra_env: &[(&str, &str)],
) -> std::process::Output {
    let mut cmd = clean_km_cmd();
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

fn classify_ok(
    label: &str,
    path: &Path,
    extra_args: &[&str],
    extra_env: &[(&str, &str)],
) -> serde_json::Value {
    let out = run_classify(path, extra_args, extra_env);
    assert!(
        out.status.success(),
        "{label} ({extra_args:?}) failed with {:?}: {}",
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
    val
}

fn subs_set(val: &serde_json::Value) -> BTreeSet<(String, String)> {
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

fn str_set(val: &serde_json::Value, key: &str) -> BTreeSet<String> {
    val[key]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap().to_string())
        .collect()
}

fn pair_set(val: &serde_json::Value, key: &str) -> BTreeSet<(String, String)> {
    val[key]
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

fn triple_set(val: &serde_json::Value, key: &str) -> BTreeSet<(String, String, String)> {
    val[key]
        .as_array()
        .unwrap()
        .iter()
        .map(|row| {
            let arr = row.as_array().unwrap();
            (
                arr[0].as_str().unwrap().to_string(),
                arr[1].as_str().unwrap().to_string(),
                arr[2].as_str().unwrap().to_string(),
            )
        })
        .collect()
}

fn run_session(jsonl: &str, extra_env: &[(&str, &str)]) -> Vec<serde_json::Value> {
    let mut cmd = clean_km_cmd();
    for (k, v) in extra_env {
        cmd.env(k, v);
    }
    cmd.arg("incremental-source")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let mut child = cmd.spawn().expect("spawn km incremental-source");
    child
        .stdin
        .as_mut()
        .unwrap()
        .write_all(jsonl.as_bytes())
        .expect("write session jsonl");
    let out = child.wait_with_output().expect("wait km incremental-source");
    assert!(
        out.status.success(),
        "incremental-source ({extra_env:?}) failed with {:?}: {}",
        out.status.code(),
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout)
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).unwrap_or_else(|e| panic!("invalid JSONL ({e}): {l}")))
        .collect()
}

fn write_temp_ofn(tag: &str, body: &str) -> PathBuf {
    let stamp = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let path = std::env::temp_dir().join(format!(
        "km-review-a21-{tag}-{}-{stamp}.ofn",
        std::process::id()
    ));
    std::fs::write(&path, body).expect("write temp ofn");
    path
}

#[test]
fn a21_d1_closed_enum_prefix_collisions_are_sound() {
    // A21-1a: <owl:Thing> with zero custom prefixes -> no subsumptions.
    for args in [
        &["--lenient"][..],
        &["--lenient", "--unknown-datatypes=free"][..],
        &["--lenient", "--iris", "full"][..],
        &["--lenient", "--unknown-datatypes=free", "--iris", "full"][..],
    ] {
        let v = classify_ok("d1a", &witness("a21_d1a_closed_enum_owl_thing.ofn"), args, &[]);
        assert_eq!(v["consistent"], true, "d1a {args:?}: {v}");
        assert!(subs_set(&v).is_empty(), "d1a {args:?}: {v}");
        assert!(str_set(&v, "unsatisfiable").is_empty(), "d1a {args:?}: {v}");
    }

    // A21-1b and A21-1e (idle_object_properties chain): exact subs only
    // (:X <= :P and <tag:P> <= :Other; NEVER :X <= :Other or :X <= <tag:P>).
    let expected_src: BTreeSet<_> = [
        (":X".to_string(), ":P".to_string()),
        ("tag:P".to_string(), ":Other".to_string()),
    ]
    .into_iter()
    .collect();
    let expected_full: BTreeSet<_> = [
        ("http://ex.org/w1#X".to_string(), "http://ex.org/w1#P".to_string()),
        ("tag:P".to_string(), "http://ex.org/w1#Other".to_string()),
    ]
    .into_iter()
    .collect();
    for name in [
        "a21_d1b_closed_enum_prefix_trans.ofn",
        "a21_d1e_closed_enum_iop_chain.ofn",
    ] {
        for args in [
            &["--lenient"][..],
            &["--lenient", "--unknown-datatypes=free"][..],
        ] {
            let v = classify_ok(name, &witness(name), args, &[]);
            assert_eq!(v["consistent"], true, "{name} {args:?}: {v}");
            assert_eq!(subs_set(&v), expected_src, "{name} {args:?}: {v}");
            assert!(str_set(&v, "unsatisfiable").is_empty(), "{name} {args:?}: {v}");
        }
        let vf = classify_ok(name, &witness(name), &["--lenient", "--iris", "full"], &[]);
        assert_eq!(vf["consistent"], true, "{name} full: {vf}");
        assert_eq!(subs_set(&vf), expected_full, "{name} full: {vf}");
        assert!(str_set(&vf, "unsatisfiable").is_empty(), "{name} full: {vf}");
    }

    // A21-1c: <tag:X> self-edge collision -> no subsumptions.
    for args in [&["--lenient"][..], &["--lenient", "--iris", "full"][..]] {
        let v = classify_ok("d1c", &witness("a21_d1c_closed_enum_self_edge.ofn"), args, &[]);
        assert_eq!(v["consistent"], true, "d1c {args:?}: {v}");
        assert!(subs_set(&v).is_empty(), "d1c {args:?}: {v}");
        assert!(str_set(&v, "unsatisfiable").is_empty(), "d1c {args:?}: {v}");
    }

    // A21-1d: <tag:P> told-super collision -> only :X <= :P.
    let v_src = classify_ok(
        "d1d-src",
        &witness("a21_d1d_closed_enum_told_super.ofn"),
        &["--lenient"],
        &[],
    );
    assert_eq!(
        subs_set(&v_src),
        [(":X".to_string(), ":P".to_string())].into_iter().collect(),
        "d1d-src: {v_src}"
    );
    let v_full = classify_ok(
        "d1d-full",
        &witness("a21_d1d_closed_enum_told_super.ofn"),
        &["--lenient", "--iris", "full"],
        &[],
    );
    assert_eq!(
        subs_set(&v_full),
        [("http://ex.org/w1#X".to_string(), "http://ex.org/w1#P".to_string())]
            .into_iter()
            .collect(),
        "d1d-full: {v_full}"
    );
}

#[test]
fn a21_d2_incremental_session_tracks_skolem_individuals() {
    // Standalone ontologies first.
    let cyc = classify_ok("d2-cyc", &witness("a21_d2_cyclic_bnode.ofn"), &["--lenient"], &[]);
    assert_eq!(cyc["consistent"], true, "{cyc}");
    assert_eq!(str_set(&cyc, "unsatisfiable"), [":Bad".to_string()].into_iter().collect());

    for name in [
        "a21_d2_user_skolem_exact.ofn",
        "a21_d2_user_skolem_nodecl.ofn",
    ] {
        let v = classify_ok(name, &witness(name), &["--lenient"], &[]);
        assert_eq!(v["consistent"], false, "{name}: {v}");
    }

    // All four incremental sessions must match truth in both default and legacy modes.
    let cases = [
        ("a21_d2a_exact_fwd.jsonl", [true, false]),
        ("a21_d2b_exact_rev.jsonl", [false, true]),
        ("a21_d2c_commonmod.jsonl", [true, false]),
        ("a21_d2d_incons_witness.jsonl", [false, true]),
    ];
    for (name, expected_cons) in cases {
        let jsonl = std::fs::read_to_string(witness(name)).expect("read jsonl");
        for env in [&[][..], &[("KM_SOURCE_SESSION", "legacy")][..]] {
            let rows = run_session(&jsonl, env);
            assert_eq!(rows.len(), 2, "{name} {env:?}: {rows:?}");
            for (idx, &exp) in expected_cons.iter().enumerate() {
                assert_eq!(rows[idx]["status"], "ok", "{name} rev{} {env:?}: {}", idx + 1, rows[idx]);
                assert_eq!(
                    rows[idx]["result"]["consistent"], exp,
                    "{name} rev{} {env:?}: {}",
                    idx + 1,
                    rows[idx]
                );
                if exp {
                    let unsat = str_set(&rows[idx]["result"], "unsatisfiable");
                    assert_eq!(unsat, [":Bad".to_string()].into_iter().collect());
                } else {
                    assert!(
                        rows[idx]["result"].get("lenient").is_none(),
                        "{name} rev{} {env:?} leaked lenient notes: {}",
                        idx + 1,
                        rows[idx]
                    );
                }
            }
        }
    }
}

#[test]
fn a21_d3_incremental_session_respects_unknown_datatypes_and_lenient() {
    // Standalone ontologies.
    let free = classify_ok(
        "d3a-free",
        &witness("a21_d3a_unk_dt_subsumption.ofn"),
        &["--unknown-datatypes=free"],
        &[],
    );
    assert_eq!(free["consistent"], true);
    assert_eq!(
        subs_set(&free),
        [(":A".to_string(), ":B".to_string())].into_iter().collect()
    );
    let strict_a = run_classify(
        &witness("a21_d3a_unk_dt_subsumption.ofn"),
        &["--unknown-datatypes=strict"],
        &[],
    );
    assert_eq!(strict_a.status.code(), Some(2));

    let len_b = classify_ok(
        "d3b-lenient",
        &witness("a21_d3b_rdfs_literal_strict.ofn"),
        &["--lenient"],
        &[],
    );
    assert_eq!(len_b["consistent"], true);
    let strict_b = run_classify(&witness("a21_d3b_rdfs_literal_strict.ofn"), &[], &[]);
    assert_eq!(strict_b.status.code(), Some(2));

    // Sessions: rev 1 succeeds, rev 2 in strict mode MUST return status "error".
    for name in [
        "a21_d3a_nolen_free_then_strict.jsonl",
        "a21_d3b_len_then_strict_rdfslit.jsonl",
    ] {
        let jsonl = std::fs::read_to_string(witness(name)).expect("read jsonl");
        for env in [&[][..], &[("KM_SOURCE_SESSION", "legacy")][..]] {
            let rows = run_session(&jsonl, env);
            assert_eq!(rows.len(), 2, "{name} {env:?}: {rows:?}");
            assert_eq!(rows[0]["status"], "ok", "{name} rev1 {env:?}: {}", rows[0]);
            assert_eq!(rows[1]["status"], "error", "{name} rev2 {env:?}: {}", rows[1]);
        }
    }

    // Extra check: switching from lenient:true to lenient:false + unknown_datatypes:free
    // on an unknown-datatype assertion must not leak stale lenient notes onto the
    // non-lenient revision.
    let ofn_note = "\
Prefix(:=<http://ex.org/w3note#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://ex.org/w3note>
  Declaration(DataProperty(:dp))
  Declaration(NamedIndividual(:a))
  Declaration(Datatype(:mytype))
  DataPropertyAssertion(:dp :a \"v\"^^:mytype)
)
";
    let jsonl = format!(
        "{}\n{}\n",
        serde_json::json!({"op": "init", "functional_syntax": ofn_note, "lenient": true}),
        serde_json::json!({"op": "replace", "functional_syntax": ofn_note, "lenient": false, "unknown_datatypes": "free"}),
    );
    let rows = run_session(&jsonl, &[]);
    assert_eq!(rows[0]["status"], "ok", "rev1: {}", rows[0]);
    assert!(rows[0]["result"]["lenient"].is_array(), "rev1: {}", rows[0]);
    assert_eq!(rows[1]["status"], "ok", "rev2: {}", rows[1]);
    assert!(
        rows[1]["result"].get("lenient").is_none(),
        "stale lenient note leaked across mode change: {}",
        rows[1]
    );
}

#[test]
fn a21_d4_whitespace_before_paren_in_keywords() {
    // A21-4a: DLSafeRule ( with space before `(` under --data-properties -> inconsistent.
    let v4a = classify_ok(
        "d4a",
        &witness("a21_d4a_dlsafe_space_dp_incons.ofn"),
        &["--data-properties"],
        &[],
    );
    assert_eq!(v4a["consistent"], false, "d4a: {v4a}");

    // A21-4b: SameIndividual ( with space before `(` under --values / --different.
    let expected_vals: BTreeSet<_> = [
        (":r".to_string(), ":a".to_string(), ":b".to_string()),
        (":r".to_string(), ":c".to_string(), ":b".to_string()),
    ]
    .into_iter()
    .collect();
    let expected_diff: BTreeSet<_> = [
        (":a".to_string(), ":d".to_string()),
        (":c".to_string(), ":d".to_string()),
    ]
    .into_iter()
    .collect();

    let v4b_both = classify_ok(
        "d4b-both",
        &witness("a21_d4b_sameind_space_el_values.ofn"),
        &["--values", "--different"],
        &[],
    );
    assert_eq!(v4b_both["consistent"], true);
    assert_eq!(triple_set(&v4b_both, "values"), expected_vals, "{v4b_both}");
    assert_eq!(pair_set(&v4b_both, "different"), expected_diff, "{v4b_both}");

    let v4b_val = classify_ok(
        "d4b-val",
        &witness("a21_d4b_sameind_space_el_values.ofn"),
        &["--values"],
        &[],
    );
    assert_eq!(triple_set(&v4b_val, "values"), expected_vals, "{v4b_val}");

    let v4b_diff = classify_ok(
        "d4b-diff",
        &witness("a21_d4b_sameind_space_el_values.ofn"),
        &["--different"],
        &[],
    );
    assert_eq!(pair_set(&v4b_diff, "different"), expected_diff, "{v4b_diff}");

    // Extra audit check: spaced ObjectHasValue ( under --values must not skip verification.
    let spaced_hv = write_temp_ofn(
        "spaced-hv",
        "\
Prefix(:=<http://ex.org/w4c#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://ex.org/w4c>
  Declaration(Class(:A))
  Declaration(ObjectProperty(:r))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  SubClassOf(:A ObjectHasValue ( :r :b ))
  ClassAssertion(:A :a)
)
",
    );
    let v_hv = classify_ok("spaced-hv", &spaced_hv, &["--values"], &[]);
    let _ = std::fs::remove_file(&spaced_hv);
    assert_eq!(
        triple_set(&v_hv, "values"),
        [(":r".to_string(), ":a".to_string(), ":b".to_string())]
            .into_iter()
            .collect(),
        "spaced ObjectHasValue: {v_hv}"
    );
}

#[test]
fn a21_d5_full_iris_preserves_verbatim_full_iris() {
    // A21-5a: only <tag:P> is unsatisfiable, NOT :P (http://ex.org/w5#P).
    let v5a_src = classify_ok(
        "d5a-src",
        &witness("a21_d5a_full_iris_unsat_collision.ofn"),
        &["--iris", "source"],
        &[],
    );
    assert_eq!(
        str_set(&v5a_src, "unsatisfiable"),
        ["tag:P".to_string()].into_iter().collect(),
        "d5a-src: {v5a_src}"
    );
    let v5a_full = classify_ok(
        "d5a-full",
        &witness("a21_d5a_full_iris_unsat_collision.ofn"),
        &["--iris", "full"],
        &[],
    );
    assert_eq!(
        str_set(&v5a_full, "unsatisfiable"),
        ["tag:P".to_string()].into_iter().collect(),
        "d5a-full: {v5a_full}"
    );

    // A21-5b: :X <= :P and <tag:P> <= :Other; NEVER :P <= :Other.
    let v5b_src = classify_ok(
        "d5b-src",
        &witness("a21_d5b_full_iris_sub_collision.ofn"),
        &["--iris", "source"],
        &[],
    );
    assert_eq!(
        subs_set(&v5b_src),
        [
            (":X".to_string(), ":P".to_string()),
            ("tag:P".to_string(), ":Other".to_string()),
        ]
        .into_iter()
        .collect(),
        "d5b-src: {v5b_src}"
    );
    let v5b_full = classify_ok(
        "d5b-full",
        &witness("a21_d5b_full_iris_sub_collision.ofn"),
        &["--iris", "full"],
        &[],
    );
    assert_eq!(
        subs_set(&v5b_full),
        [
            ("http://ex.org/w5#X".to_string(), "http://ex.org/w5#P".to_string()),
            ("tag:P".to_string(), "http://ex.org/w5#Other".to_string()),
        ]
        .into_iter()
        .collect(),
        "d5b-full: {v5b_full}"
    );

    // Extra audit check: dual-prefix canonicalization to <urn:x_B> when `urn:` is
    // also a declared prefix (and `urn:x_B` is a distinct abbreviated class) must
    // neither merge the two classes nor double-expand <urn:x_B> under --iris full.
    let dual_urn = write_temp_ofn(
        "dual-urn",
        "\
Prefix(a:=<urn:x_>)
Prefix(b:=<urn:x_>)
Prefix(urn:=<http://evil.org/>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://ex.org/dual-urn>
  Declaration(Class(a:B))
  Declaration(Class(urn:x_B))
  SubClassOf(b:B owl:Nothing)
)
",
    );
    let v_dual = classify_ok("dual-urn", &dual_urn, &["--iris", "full"], &[]);
    let _ = std::fs::remove_file(&dual_urn);
    assert_eq!(
        str_set(&v_dual, "unsatisfiable"),
        ["urn:x_B".to_string()].into_iter().collect(),
        "dual-urn: {v_dual}"
    );
}
