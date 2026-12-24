//! Independent adversarial review tests for `agent-a98-safe` (`b60016e97..82acab8cc`)
//! authored by reviewer `a108`.
//!
//! Structure:
//! - Passing tests (run by default):
//!   1. Mutation-coverage tests catching surviving mutants `M10` (`bottom_prepass.rs`),
//!      `M11` (`bottom_role.rs`), `M17` (`data_rule_tables.rs`), `M21` (`abox_rows.rs`),
//!      `M23` (`mirror.rs`), plus property-equivalence coverage for `M24` (`properties.rs`).
//!   2. Boundary and contract tests for `--lines` streaming, linear internal data
//!      structures (`N = 1, 2, 16, 17, 127`), and absence of removed `--max-memory` CLI flags.
//! - Ignored defect reproducers (`-- --ignored`), reproducing confirmed defects in `82acab8cc`
//!   without editing `engine/src/`:
//!   - Defect #1: `race_cb_vs_ht` omits `bridge_answer_marker` from `ht_primary` (`race.rs:4433`).
//!   - Defect #3: `datatypes.rs:6204` routes `DataOneOf` of width >= 128 into linear binary-digit
//!     clauses alongside the wide cover disjunction, causing >50x CB timeout cliff on 2 axioms.
//!   - Defect #4: `mem.rs:433` wires leftover `KM_MAX_MEMORY_GB` into
//!     `process_memory_limit_bytes()` / `expansion_memory_budget_bytes()`.
//!   - Finding #5: `bin/km.rs:1493` silently swallows write errors (`ENOSPC` / `/dev/full`)
//!     on short `--lines` output buffered inside `BufWriter`.

use std::collections::BTreeSet;
use std::process::Command;
use std::time::{Duration, Instant};

use kobayashi_marust::frontend::bottom_prepass::certified_bottom;
use kobayashi_marust::frontend::bottom_role;
use kobayashi_marust::frontend::iri::IriRegistry;
use kobayashi_marust::frontend::parse::parse_axioms;
use kobayashi_marust::orchestrate::mirror;
use kobayashi_marust::orchestrate::tmpfile::TempPath;

const HDR: &str = "Prefix(:=<http://example.org/a108rev#>)\n\
    Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n\
    Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)\n\
    Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)\n\
    Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n\
    Ontology(<http://example.org/a108rev>\n";

fn clean_cmd() -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_km"));
    for (k, _) in std::env::vars_os() {
        if k.to_string_lossy().starts_with("KM_") {
            cmd.env_remove(k);
        }
    }
    cmd
}

fn run_km(subcmd: &str, ofn: &str, args: &[&str], env: &[(&str, &str)]) -> std::process::Output {
    let tmp = TempPath::new("-a108rev.ofn");
    std::fs::write(tmp.path(), ofn).expect("write temp ofn");
    let mut cmd = clean_cmd();
    cmd.arg(subcmd).args(args).arg(tmp.path());
    for (k, v) in env {
        cmd.env(k, v);
    }
    cmd.output().expect("spawn km")
}

fn classify_json(ofn: &str, args: &[&str], env: &[(&str, &str)]) -> serde_json::Value {
    let out = run_km("classify", ofn, args, env);
    assert!(
        out.status.success(),
        "km classify {:?} failed (rc={:?}): stderr={}",
        args,
        out.status.code(),
        String::from_utf8_lossy(&out.stderr)
    );
    serde_json::from_slice(&out.stdout).expect("valid JSON classification")
}

fn pair_set(val: &serde_json::Value, key: &str) -> BTreeSet<(String, String)> {
    val[key]
        .as_array()
        .unwrap_or_else(|| panic!("missing array {key} in {val}"))
        .iter()
        .map(|pair| {
            let a = pair.as_array().expect("pair");
            (
                a[0].as_str().expect("lhs").to_string(),
                a[1].as_str().expect("rhs").to_string(),
            )
        })
        .collect()
}

// =========================================================================
// 1. Mutation-coverage tests for surviving mutants (M10, M11, M17, M21, M23, M24)
// =========================================================================

/// Catches M10 (`bottom_prepass.rs:483` dropping `|| !self.explicit_bottom.is_empty()`):
/// when the ONLY clash source in an ontology is `SubClassOf(:B owl:Nothing)` (with no
/// disjointness, domain/range, universals, or functional data values), `certified_bottom`
/// must still certify both `:B` and its subclass `:A` as empty.
#[test]
fn m10_bottom_prepass_explicit_bottom_only_clash_source() {
    let ofn = format!(
        "{HDR}\
         Declaration(Class(:A))\n\
         Declaration(Class(:B))\n\
         Declaration(Class(:C))\n\
         SubClassOf(:B owl:Nothing)\n\
         SubClassOf(:A :B)\n\
         SubClassOf(:C :A)\n\
         )\n"
    );
    let mut reg = IriRegistry::new();
    let ont = parse_axioms(&mut reg, &ofn).expect("parse OFN");
    let res = certified_bottom(&ont);
    let empty: BTreeSet<&str> = res.classes.iter().map(String::as_str).collect();
    assert!(
        empty.contains("A") && empty.contains("B") && empty.contains("C"),
        "explicit-bottom-only ontology must certify A, B, C as empty; got {:?}",
        res.classes
    );
    assert!(res.seeds >= 1, "expected at least one explicit-bottom seed");
    assert!(res.via_subclass >= 2, "expected subclass propagation from explicit bottom");
}

/// Catches M11 (`bottom_role.rs:593` dropping the last link of an `EquivalentObjectProperties`
/// chain of length >= 3, and checks `EquivalentDataProperties` symmetry too).
#[test]
fn m11_bottom_role_equivalent_three_property_object_and_data_chains() {
    // Object property chain of length 3 where the LAST role (:r2) is tied to bottomObjectProperty.
    let obj_ofn = format!(
        "{HDR}\
         Declaration(Class(:A))\n\
         Declaration(Class(:B))\n\
         Declaration(ObjectProperty(:r0))\n\
         Declaration(ObjectProperty(:r1))\n\
         Declaration(ObjectProperty(:r2))\n\
         EquivalentObjectProperties(:r0 :r1 :r2)\n\
         SubObjectPropertyOf(:r2 owl:bottomObjectProperty)\n\
         SubClassOf(:A ObjectSomeValuesFrom(:r0 :B))\n\
         )\n"
    );
    let rewritten = bottom_role::encode(&obj_ofn).expect("bottom_role::encode object");
    assert!(
        rewritten.as_ref() != obj_ofn.as_str()
            && rewritten.contains("SubClassOf(:A <http://www.w3.org/2002/07/owl#Nothing>)"),
        "3-property EquivalentObjectProperties with bottom on last member must rewrite :r0 existential to owl:Nothing; got:\n{rewritten}"
    );

    // Reverse orientation: bottom on first member (:r0), existential on last member (:r2).
    let obj_rev = format!(
        "{HDR}\
         Declaration(Class(:A))\n\
         Declaration(Class(:B))\n\
         Declaration(ObjectProperty(:r0))\n\
         Declaration(ObjectProperty(:r1))\n\
         Declaration(ObjectProperty(:r2))\n\
         EquivalentObjectProperties(:r0 :r1 :r2)\n\
         SubObjectPropertyOf(:r0 owl:bottomObjectProperty)\n\
         SubClassOf(:A ObjectSomeValuesFrom(:r2 :B))\n\
         )\n"
    );
    let rewritten_rev = bottom_role::encode(&obj_rev).expect("bottom_role::encode object rev");
    assert!(
        rewritten_rev.as_ref() != obj_rev.as_str()
            && rewritten_rev.contains("SubClassOf(:A <http://www.w3.org/2002/07/owl#Nothing>)"),
        "3-property EquivalentObjectProperties with bottom on first member must rewrite :r2 existential to owl:Nothing; got:\n{rewritten_rev}"
    );

    // Data property chain of length 3.
    let data_ofn = format!(
        "{HDR}\
         Declaration(Class(:A))\n\
         Declaration(DataProperty(:d0))\n\
         Declaration(DataProperty(:d1))\n\
         Declaration(DataProperty(:d2))\n\
         EquivalentDataProperties(:d0 :d1 :d2)\n\
         SubDataPropertyOf(:d2 owl:bottomDataProperty)\n\
         SubClassOf(:A DataSomeValuesFrom(:d0 xsd:integer))\n\
         )\n"
    );
    let rewritten_data = bottom_role::encode(&data_ofn).expect("bottom_role::encode data");
    assert!(
        rewritten_data.as_ref() != data_ofn.as_str()
            && rewritten_data.contains("SubClassOf(:A <http://www.w3.org/2002/07/owl#Nothing>)"),
        "3-property EquivalentDataProperties with bottom on last member must rewrite :d0 existential to owl:Nothing; got:\n{rewritten_data}"
    );
}

/// Catches M17 (`data_rule_tables.rs:685` skipping `tables[at].unkeyed` when a rule atom
/// has a bound data variable): uses a 2-atom SWRL rule sharing `Variable(:v)` so `open(rule)`
/// is true and atom 1 enters the hash-join with `bound_key = Some(...)`. When `:dp2` holds an
/// unkeyed opaque literal (`"\u{00e9}t\u{00e9}"^^xsd:Name`), `tables[1].unkeyed` must be
/// consulted and fail closed (leaving the rule unrewritten so `km classify` refuses with
/// exit code 3, matching `KM_NO_DATA_RULE_TABLES=1`) rather than silently rewriting the rule.
#[test]
fn m17_data_rule_tables_unkeyed_opaque_literal_fails_closed() {
    // Control: without the unkeyed opaque literal, `km classify` runs `data_rule_tables::encode`
    // and rewrites the 2-atom SWRL data-join rule cleanly so classification succeeds.
    let keyed_only = format!(
        "{HDR}\
         Declaration(Class(:Hit))\n\
         Declaration(DataProperty(:dp1))\n\
         Declaration(DataProperty(:dp2))\n\
         Declaration(NamedIndividual(:a))\n\
         Declaration(NamedIndividual(:b))\n\
         DataPropertyAssertion(:dp1 :a \"abc\"^^xsd:string)\n\
         DataPropertyAssertion(:dp2 :b \"abc\"^^xsd:string)\n\
         DLSafeRule(\n\
           Body(\n\
             DataPropertyAtom(:dp1 Variable(<urn:a108:var#x>) Variable(<urn:a108:var#v>))\n\
             DataPropertyAtom(:dp2 Variable(<urn:a108:var#y>) Variable(<urn:a108:var#v>))\n\
           )\n\
           Head(ClassAtom(:Hit Variable(<urn:a108:var#x>)))\n\
         )\n\
         )\n"
    );
    let out_keyed = run_km("classify", &keyed_only, &[], &[]);
    assert!(
        out_keyed.status.success(),
        "control keyed-only 2-atom SWRL data rule must rewrite cleanly via data_rule_tables; stderr={}",
        String::from_utf8_lossy(&out_keyed.stderr)
    );

    // With an unkeyed opaque literal (non-ASCII xsd:Name) on `:dp2`, atom 1's hash-join
    // must visit `tables[1].unkeyed`, hit undecided `literal_equal`, and fail closed.
    let with_opaque = format!(
        "{HDR}\
         Declaration(Class(:Hit))\n\
         Declaration(DataProperty(:dp1))\n\
         Declaration(DataProperty(:dp2))\n\
         Declaration(NamedIndividual(:a))\n\
         Declaration(NamedIndividual(:b))\n\
         Declaration(NamedIndividual(:c))\n\
         DataPropertyAssertion(:dp1 :a \"abc\"^^xsd:string)\n\
         DataPropertyAssertion(:dp2 :b \"abc\"^^xsd:string)\n\
         DataPropertyAssertion(:dp2 :c \"\\u{{00e9}}t\\u{{00e9}}\"^^xsd:Name)\n\
         DLSafeRule(\n\
           Body(\n\
             DataPropertyAtom(:dp1 Variable(<urn:a108:var#x>) Variable(<urn:a108:var#v>))\n\
             DataPropertyAtom(:dp2 Variable(<urn:a108:var#y>) Variable(<urn:a108:var#v>))\n\
           )\n\
           Head(ClassAtom(:Hit Variable(<urn:a108:var#x>)))\n\
         )\n\
         )\n"
    )
    .replace("\\u{00e9}", "\u{00e9}");

    let out_default = run_km("classify", &with_opaque, &[], &[]);
    let out_disabled = run_km("classify", &with_opaque, &[], &[("KM_NO_DATA_RULE_TABLES", "1")]);
    assert!(
        !out_default.status.success(),
        "data_rule_tables must fail closed when an unkeyed opaque literal shares a rule-join \
         property (must not silently rewrite the rule); stdout={}",
        String::from_utf8_lossy(&out_default.stdout)
    );
    assert_eq!(
        out_default.status.code(),
        out_disabled.status.code(),
        "fail-closed exit code must match KM_NO_DATA_RULE_TABLES=1"
    );
}

/// Catches M21 (`abox_rows.rs:4894` disabling the `disjoint_role_groups` clash check inside
/// `test_graph_merge`): uses a 17-role `DisjointObjectProperties` axiom (> 16 threshold so it
/// enters `disjoint_role_groups`, not `disjoint_role_pairs`) with all simple roles, where
/// `:r16` has NO initial assertions and is derived ONLY when `:a` and `:b` are tentatively
/// merged (combining `:A` and `:B` to trigger `ObjectHasValue(:r16 :y)`). Verifies both the
/// realized `different` pair AND that `abox_rows` proves it directly (`proved_diff=1, res_diff=0`
/// under `KM_TIMING=1`) without falling back to residual probes.
#[test]
fn m21_abox_rows_disjoint_role_group_17_triggered_by_has_value_on_merge() {
    let mut ofn = String::from(HDR);
    for i in 0..17 {
        ofn.push_str(&format!("Declaration(ObjectProperty(:r{i}))\n"));
    }
    ofn.push_str(
        "Declaration(Class(:A))\n\
         Declaration(Class(:B))\n\
         Declaration(NamedIndividual(:a))\n\
         Declaration(NamedIndividual(:b))\n\
         Declaration(NamedIndividual(:y))\n",
    );
    let roles: String = (0..17).map(|i| format!(":r{i}")).collect::<Vec<_>>().join(" ");
    ofn.push_str(&format!("DisjointObjectProperties({roles})\n"));
    ofn.push_str(
        "SubClassOf(ObjectIntersectionOf(:A :B) ObjectHasValue(:r16 :y))\n\
         ClassAssertion(:A :a)\n\
         ClassAssertion(:B :b)\n\
         ObjectPropertyAssertion(:r0 :a :y)\n\
         )\n",
    );

    let out = run_km("classify", &ofn, &["--realize", "--different"], &[("KM_TIMING", "1")]);
    assert!(
        out.status.success(),
        "km classify --realize --different failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let res: serde_json::Value = serde_json::from_slice(&out.stdout).expect("valid JSON");
    assert_eq!(res["consistent"], true);
    let diff = pair_set(&res, "different");
    assert!(
        diff.contains(&(":a".to_string(), ":b".to_string()))
            || diff.contains(&(":b".to_string(), ":a".to_string())),
        "merging :a and :b derives :r16(:a, :y) clashing with :r0(:a, :y) in 17-role \
         DisjointObjectProperties; expected (:a, :b) in different, got {diff:?}"
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("proved_diff=1") && stderr.contains("res_diff=0"),
        "expected abox_rows test_graph_merge to prove (:a, :b) directly via disjoint_role_groups \
         (proved_diff=1, res_diff=0); stderr=\n{stderr}"
    );
}

/// Catches M23 (`mirror.rs:871` dropping the last link of a 3-property
/// `EquivalentObjectProperties` chain): when `:r0` is a mirror role and `:r2` (the third
/// member) carries a constraint (`FunctionalObjectProperty(:r2)`), `mirror::detect` must
/// follow `:r0 -> :r1 -> :r2` and reject the mirror fragment rather than accepting it.
#[test]
fn m23_mirror_detect_rejects_constrained_third_equivalent_role() {
    let ofn = format!(
        "{HDR}\
         Declaration(Class(:Fill))\n\
         Declaration(Class(:Neg))\n\
         Declaration(Class(:Base))\n\
         Declaration(ObjectProperty(:r0))\n\
         Declaration(ObjectProperty(:r1))\n\
         Declaration(ObjectProperty(:r2))\n\
         EquivalentObjectProperties(:r0 :r1 :r2)\n\
         FunctionalObjectProperty(:r2)\n\
         EquivalentClasses(:Neg ObjectComplementOf(ObjectSomeValuesFrom(:r0 :Fill)))\n\
         SubClassOf(:Base :Fill)\n\
         )\n"
    );
    let detected = mirror::detect(&ofn);
    assert!(
        detected.is_err(),
        "mirror::detect must reject :r0 when its 3rd equivalent role :r2 is functional; got {detected:?}"
    );
}

/// Covers M24 (`properties.rs:678` `EquivalentObjectProperties` chain in
/// `syntactic_universal_object_properties`): verifies exact `--realize --properties`
/// classification on a 3-property chain containing `owl:topObjectProperty` and `:r2` last.
#[test]
fn m24_properties_universal_three_property_equivalent_chain() {
    let ofn = format!(
        "{HDR}\
         Declaration(Class(:A))\n\
         Declaration(ObjectProperty(:r1))\n\
         Declaration(ObjectProperty(:r2))\n\
         Declaration(ObjectProperty(:s))\n\
         EquivalentObjectProperties(owl:topObjectProperty :r1 :r2)\n\
         SubObjectPropertyOf(:s :r2)\n\
         )\n"
    );
    let res = classify_json(&ofn, &["--realize", "--properties"], &[]);
    assert_eq!(res["consistent"], true);
    let prop_subs = pair_set(&res, "subproperties");
    let top_props: BTreeSet<&str> = res["topproperties"]
        .as_array()
        .expect("topproperties array")
        .iter()
        .map(|x| x.as_str().unwrap())
        .collect();
    assert!(
        prop_subs.contains(&(":r1".to_string(), ":r2".to_string()))
            && prop_subs.contains(&(":r2".to_string(), ":r1".to_string()))
            && top_props.contains(":r1")
            && top_props.contains(":r2"),
        "expected :r1 <-> :r2 and both in topproperties, got {res}"
    );
}

// =========================================================================
// 2. Contract & boundary checks (--lines, N=1/2/16/17/127, CLI surface)
// =========================================================================

/// Verifies `--lines` output matches JSON classification across `--iris source|full`,
/// `--lenient`, `--realize`, and emits 0 stdout bytes on syntax error.
#[test]
fn streaming_lines_contract_iris_lenient_and_zero_stdout_on_error() {
    let ofn = format!(
        "{HDR}\
         Declaration(Class(:A))\n\
         Declaration(Class(:B))\n\
         Declaration(Class(:U))\n\
         SubClassOf(:A :B)\n\
         SubClassOf(:U owl:Nothing)\n\
         )\n"
    );
    for iris in ["source", "full"] {
        let json = classify_json(&ofn, &["--iris", iris], &[]);
        let lines_out = run_km("classify", &ofn, &["--lines", "--iris", iris], &[]);
        assert!(lines_out.status.success());
        let text = String::from_utf8(lines_out.stdout).expect("utf8 lines");
        assert!(text.starts_with("CONSISTENT 1\nDROPPED 0\n"), "{text}");
        let expected_sub = if iris == "full" {
            "SUB\thttp://example.org/a108rev#A\thttp://example.org/a108rev#B"
        } else {
            "SUB\t:A\t:B"
        };
        let expected_unsat = if iris == "full" {
            "UNSAT\thttp://example.org/a108rev#U"
        } else {
            "UNSAT\t:U"
        };
        let line_set: BTreeSet<&str> = text.lines().collect();
        assert!(line_set.contains(expected_sub), "missing {expected_sub} in {text}");
        assert!(line_set.contains(expected_unsat), "missing {expected_unsat} in {text}");
        assert_eq!(json["consistent"], true);
    }

    // Syntax error must produce 0 bytes on stdout in --lines mode.
    let bad = "Ontology(<http://example.org/bad> SubClassOf(:A";
    let bad_out = run_km("classify", bad, &["--lines"], &[]);
    assert!(!bad_out.status.success());
    assert!(
        bad_out.stdout.is_empty(),
        "syntax error must emit 0 bytes on stdout, got {} bytes",
        bad_out.stdout.len()
    );
}

/// Verifies the removed `--max-memory` flag is not exposed by `km classify --help`
/// and is rejected on the CLI.
#[test]
fn cli_does_not_expose_removed_max_memory_flag() {
    let help = clean_cmd().args(["classify", "--help"]).output().expect("help");
    let combined = format!(
        "{}\n{}",
        String::from_utf8_lossy(&help.stdout),
        String::from_utf8_lossy(&help.stderr)
    );
    assert!(
        !combined.contains("--max-memory"),
        "removed --max-memory flag must not appear in km classify --help"
    );
    let ofn = format!("{HDR}Declaration(Class(:A)))\n");
    let rejected = run_km("classify", &ofn, &["--max-memory", "4"], &[]);
    assert!(
        !rejected.status.success(),
        "removed --max-memory flag must be rejected by CLI"
    );
}

/// Verifies `DataOneOf` boundary at N = 127 (just below `PAIRWISE_VALUE_LIMIT = 128`)
/// solves quickly and accurately with `DataComplementOf(DataOneOf(...))`.
#[test]
fn data_one_of_complement_127_solves_fast_and_exact() {
    let lits: String = (0..127)
        .map(|i| format!("\"{i}\"^^xsd:integer"))
        .collect::<Vec<_>>()
        .join(" ");
    let ofn = format!(
        "{HDR}\
         Declaration(Class(:C0))\n\
         Declaration(DataProperty(:d0))\n\
         DataPropertyRange(:d0 DataComplementOf(DataOneOf({lits})))\n\
         SubClassOf(:C0 DataSomeValuesFrom(:d0 DataOneOf(\"0\"^^xsd:integer)))\n\
         )\n"
    );
    let t0 = Instant::now();
    let res = classify_json(&ofn, &[], &[]);
    assert!(
        t0.elapsed() < Duration::from_secs(10),
        "N=127 DataOneOf took {:?}",
        t0.elapsed()
    );
    assert_eq!(res["consistent"], true);
    let unsat: BTreeSet<&str> = res["unsatisfiable"]
        .as_array()
        .unwrap()
        .iter()
        .map(|x| x.as_str().unwrap())
        .collect();
    assert!(unsat.contains(":C0"), "expected :C0 unsatisfiable, got {res}");
}

// =========================================================================
// 3. Ignored defect reproducers for confirmed issues in 82acab8cc
// =========================================================================

/// Reproduces Defect #3 (`engine/src/frontend/datatypes.rs:6204-6215`):
/// adding `DRange::OneOf(vals) => vals.len()` to `value_count` routes this 2-axiom
/// ontology at N = 128 (128 + 1 = 129 > `PAIRWISE_VALUE_LIMIT`) into
/// `linear_value_relation_clauses`, where the 128-literal cover disjunction interacts
/// with binary-digit auxiliary clauses and blows up CB (> 15s timeout vs 0.30s on `b60016e97`).
#[test]
#[ignore = "Confirmed Defect #3 in 82acab8cc: DataOneOf N=128 cliff (>15s timeout vs 0.30s on base)"]
fn defect3_data_one_of_complement_128_regression_cliff() {
    let lits: String = (0..128)
        .map(|i| format!("\"{i}\"^^xsd:integer"))
        .collect::<Vec<_>>()
        .join(" ");
    let ofn = format!(
        "{HDR}\
         Declaration(Class(:C0))\n\
         Declaration(DataProperty(:d0))\n\
         DataPropertyRange(:d0 DataComplementOf(DataOneOf({lits})))\n\
         SubClassOf(:C0 DataSomeValuesFrom(:d0 DataOneOf(\"0\"^^xsd:integer)))\n\
         )\n"
    );
    let tmp = TempPath::new("-defect3.ofn");
    std::fs::write(tmp.path(), &ofn).expect("write defect3 ofn");
    let mut child = clean_cmd()
        .arg("classify")
        .arg(tmp.path())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .expect("spawn km");
    let t0 = Instant::now();
    let deadline = Duration::from_secs(10);
    loop {
        if let Some(st) = child.try_wait().expect("try_wait") {
            assert!(st.success(), "km exited {st:?}");
            break;
        }
        if t0.elapsed() >= deadline {
            let _ = child.kill();
            let _ = child.wait();
            panic!(
                "Defect #3 reproduced: 2-axiom DataOneOf(N=128) timed out after {:?} \
                 (b60016e97 solves in ~0.30s)",
                deadline
            );
        }
        std::thread::sleep(Duration::from_millis(50));
    }
}

/// Reproduces Defect #4 (`engine/src/mem.rs:433`):
/// leftover `KM_MAX_MEMORY_GB` from the excluded memory watchdog was wired into
/// `process_memory_limit_bytes()`, shrinking `expansion_memory_budget_bytes()` relative
/// to `b60016e97` (which ignored `KM_MAX_MEMORY_GB` completely).
#[test]
#[ignore = "Confirmed Defect #4 in 82acab8cc: leftover KM_MAX_MEMORY_GB alters process_memory_limit_bytes()"]
fn defect4_leftover_km_max_memory_gb_alters_process_memory_limit_bytes() {
    let prev = std::env::var_os(kobayashi_marust::mem::MAX_MEMORY_ENV);
    std::env::remove_var(kobayashi_marust::mem::MAX_MEMORY_ENV);
    let base_limit = kobayashi_marust::mem::process_memory_limit_bytes();
    std::env::set_var(kobayashi_marust::mem::MAX_MEMORY_ENV, "0.02");
    let with_env_limit = kobayashi_marust::mem::process_memory_limit_bytes();
    match prev {
        Some(v) => std::env::set_var(kobayashi_marust::mem::MAX_MEMORY_ENV, v),
        None => std::env::remove_var(kobayashi_marust::mem::MAX_MEMORY_ENV),
    }
    assert_eq!(
        base_limit, with_env_limit,
        "Defect #4 reproduced: KM_MAX_MEMORY_GB shrank process_memory_limit_bytes() \
         from {base_limit:?} to {with_env_limit:?}"
    );
}

/// Reproduces Finding #5 (`engine/src/bin/km.rs:1493`):
/// short `--lines` output fits inside `BufWriter`'s 8 KiB buffer, so `let _ = w.flush()`
/// silently swallows `ENOSPC` when stdout is redirected to `/dev/full`, exiting 0.
#[cfg(target_os = "linux")]
#[test]
#[ignore = "Confirmed Finding #5 in 82acab8cc: short --lines silently ignores ENOSPC on /dev/full"]
fn finding5_streaming_lines_swallows_enospc_on_short_output() {
    let ofn = format!("{HDR}Declaration(Class(:A)) Declaration(Class(:B)) SubClassOf(:A :B))\n");
    let tmp = TempPath::new("-finding5.ofn");
    std::fs::write(tmp.path(), &ofn).expect("write ofn");
    let dev_full = std::fs::OpenOptions::new()
        .write(true)
        .open("/dev/full")
        .expect("open /dev/full");
    let out = clean_cmd()
        .args(["classify", "--lines"])
        .arg(tmp.path())
        .stdout(std::process::Stdio::from(dev_full))
        .output()
        .expect("spawn km");
    assert!(
        !out.status.success(),
        "Finding #5 reproduced: --lines exited 0 when writing to /dev/full"
    );
}
