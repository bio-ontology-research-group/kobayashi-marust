//! Regression, boundary, and cost-budget tests for clean refusal and compact
//! handling on huge cardinalities (a89 / F20 rework).
//!
//! Guards and verifies:
//! 1. Clausal frontend real-cost pre-allocation budget in `frontend/normalise.rs`
//!    (`check_cardinality_budget`, distinguishing single-clause positive `AtMost`
//!    from `O(n^2)`-clause `AtLeast`, `O(n log n)` role-color mode, standalone
//!    `ofn` vs classifier memory, symbolic `u32::MAX` bounds, and `> i64::MAX`
//!    parse bounds).
//! 2. Exact model-preserving frontend simplification (`simplify_global_cardinality_bounds`)
//!    for globally functional roles and finite `DataPropertyRange` intersections
//!    (`F02_0012`, `a83_M_F13_06_over`, `f6_surg_51`).
//! 3. `konclude_ht` completion distinct-successor default compact groups
//!    (`DistinctGroup`), lazy clash materialization (`A12`), O(1) functional-role
//!    fast clash, cost-based pre-allocation budget (`A9` role hierarchy, `A11`
//!    depth-2 nesting, huge `n`, explicit-edge fallback), and cross-thread
//!    refusal message propagation across parallel rayon subject workers.

use std::collections::BTreeSet;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

use kobayashi_marust::frontend::normalise::{
    check_cardinality_budget, estimate_clausal_cardinality_cost,
};
use kobayashi_marust::frontend::syntax::{Axiom, Concept, Ontology, Role};
use kobayashi_marust::konclude_ht::completion::u08::{
    estimate_branch_epoch_bytes, estimate_completion_distinct_successor_cost,
};

static COUNTER: AtomicU64 = AtomicU64::new(0);

fn run_km(source: &str, args: &[&str], extra_env: &[(&str, &str)]) -> Output {
    let seq = COUNTER.fetch_add(1, Ordering::Relaxed);
    let stamp = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let input = std::env::temp_dir().join(format!(
        "km-rel211-a89-{}-{stamp}-{seq}.ofn",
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

fn classify(source: &str, route: &str, extra_args: &[&str], extra_env: &[(&str, &str)]) -> Output {
    let mut args = vec!["classify", "--iris", "full", "--route", route];
    args.extend_from_slice(extra_args);
    run_km(source, &args, extra_env)
}

#[cfg(target_os = "linux")]
fn classify_with_peak_rss_kib(
    source: &str,
    route: &str,
    extra_args: &[&str],
    extra_env: &[(&str, &str)],
) -> (Output, u64) {
    use std::io::Read;
    use std::os::unix::process::ExitStatusExt;
    use std::process::Stdio;

    let seq = COUNTER.fetch_add(1, Ordering::Relaxed);
    let stamp = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let input = std::env::temp_dir().join(format!(
        "km-rel211-a89-rss-{}-{stamp}-{seq}.ofn",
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
    let mut args = vec!["classify", "--iris", "full", "--route", route];
    args.extend_from_slice(extra_args);
    command
        .args(&args)
        .arg(&input)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let mut child = command.spawn().unwrap();
    let pid = child.id() as libc::pid_t;
    let mut out_pipe = child.stdout.take().unwrap();
    let mut err_pipe = child.stderr.take().unwrap();
    let (stdout, stderr) = std::thread::scope(|s| {
        let t_out = s.spawn(move || {
            let mut buf = Vec::new();
            let _ = out_pipe.read_to_end(&mut buf);
            buf
        });
        let t_err = s.spawn(move || {
            let mut buf = Vec::new();
            let _ = err_pipe.read_to_end(&mut buf);
            buf
        });
        (t_out.join().unwrap(), t_err.join().unwrap())
    });
    let mut status: libc::c_int = 0;
    let mut ru: libc::rusage = unsafe { std::mem::zeroed() };
    let wrc = unsafe { libc::wait4(pid, &mut status, 0, &mut ru) };
    assert_eq!(wrc, pid, "wait4 failed for child {pid}");
    let _ = std::fs::remove_file(input);
    (
        Output {
            status: std::process::ExitStatus::from_raw(status),
            stdout,
            stderr,
        },
        ru.ru_maxrss.max(0) as u64,
    )
}

fn parse_json(output: &Output) -> serde_json::Value {
    serde_json::from_slice(&output.stdout).unwrap_or_else(|err| {
        panic!(
            "invalid JSON ({err}): rc={:?} stdout={} stderr={}",
            output.status.code(),
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr),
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

fn has_subsumption(v: &serde_json::Value, sub_suffix: &str, sup_suffix: &str) -> bool {
    v["subsumptions"].as_array().unwrap().iter().any(|pair| {
        let a = pair[0].as_str().unwrap_or("");
        let b = pair[1].as_str().unwrap_or("");
        a.ends_with(sub_suffix) && b.ends_with(sup_suffix)
    })
}

fn assert_clean_refusal(
    output: &Output,
    label: &str,
    expected_construct: &str,
    expected_size: &str,
    expected_budget: &str,
) {
    assert_eq!(
        output.status.code(),
        Some(3),
        "{label}: expected exit code 3, got {:?}; stdout={} stderr={}",
        output.status.code(),
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    );
    assert!(
        output.stdout.is_empty(),
        "{label}: refusal must print nothing to stdout, got {} bytes",
        output.stdout.len(),
    );
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains(expected_construct),
        "{label}: refusal stderr must name construct {expected_construct:?}, got: {stderr}"
    );
    assert!(
        stderr.contains(expected_size),
        "{label}: refusal stderr must name size {expected_size:?}, got: {stderr}"
    );
    assert!(
        stderr.contains(expected_budget),
        "{label}: refusal stderr must name budget {expected_budget:?}, got: {stderr}"
    );
}

/// Finite-range witnesses (`a83_M_F13_06_over`, `f6_surg_51`, `F02_0012`) are
/// solved EXACTLY in milliseconds via provably sound finite-range bounds, while
/// genuine infinite-range huge cardinalities refuse cleanly before allocating.
#[test]
fn finite_range_witnesses_solved_exact_and_infinite_huge_refuses_cleanly() {
    // 1. Primary witness `a83_M_F13_06_over`: Range(:p1) ∩ Range(:p2) = [100, 10000]
    //    (9,901 values <= 20,000), so DataMaxCardinality(20000 :p1) ≡ owl:Thing,
    //    hence :C ⊑ :B holds in every model.
    let a83_f13_06 = r#"Prefix(:=<http://example.org/a83_f13_06#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
    Declaration(Class(:B)) Declaration(Class(:C))
    Declaration(DataProperty(:p1))
    Declaration(DataProperty(:p2))
    SubDataPropertyOf(:p1 :p2)
    DataPropertyRange(:p1 DatatypeRestriction(xsd:integer xsd:minInclusive "100"^^xsd:integer))
    DataPropertyRange(:p2 DatatypeRestriction(xsd:integer xsd:maxInclusive "10000"^^xsd:integer))
    SubClassOf(DataMaxCardinality(20000 :p1) :B)
)"#;
    for (label, route, extra_args) in [
        ("auto_strict", "auto", &[][..]),
        (
            "auto_lenient",
            "auto",
            &["--lenient", "--unknown-datatypes=free"][..],
        ),
        ("cb_plain1", "cb_plain1", &[][..]),
        ("ht_bridge", "ht_bridge", &[][..]),
        ("manual", "manual", &[][..]),
    ] {
        let out = classify(a83_f13_06, route, extra_args, &[]);
        assert!(
            out.status.success(),
            "{label}: a83_M_F13_06_over failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let v = parse_json(&out);
        assert_eq!(v["consistent"], true, "{label}");
        assert!(unsat_set(&v).is_empty(), "{label}");
        assert!(has_subsumption(&v, "#C", "#B"), "{label}: expected :C <= :B, got {v}");
    }

    // 2. Witness `f6_surg_51`: Range(:p) = [1, 5000] (5,000 values <= 5,000), so
    //    DataMaxCardinality(5000 :p) ≡ owl:Thing; ObjectMax(1 :op ⊤) ⊓ ObjectMin(2 :op ⊤) => :A unsat.
    let f6_surg_51 = r#"Prefix(:=<http://example.org/f6_51#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
  Declaration(Class(:A))
  Declaration(ObjectProperty(:op))
  Declaration(DataProperty(:p))
  DataPropertyRange(:p DatatypeRestriction(xsd:integer xsd:minInclusive "1"^^xsd:integer xsd:maxInclusive "5000"^^xsd:integer))
  SubClassOf(:A ObjectMaxCardinality(1 :op DataMaxCardinality(5000 :p)))
  SubClassOf(:A ObjectMinCardinality(2 :op owl:Thing))
)"#;
    for (label, env) in [
        ("auto", &[][..]),
        ("nosym", &[("KM_NO_SYMBOLIC_SOURCE_BRIDGE", "1")][..]),
    ] {
        let out = classify(f6_surg_51, "auto", &[], env);
        assert!(out.status.success(), "{label}: {}", String::from_utf8_lossy(&out.stderr));
        let v = parse_json(&out);
        assert_eq!(v["consistent"], true);
        assert!(unsat_set(&v).iter().any(|c| c.ends_with("#A")), "{label}: {v}");
    }

    // 3. Witness `F02_0012`: DataPropertyRange(:p xsd:byte) (256 values < 512) +
    //    unqualified DataExactCardinality(512 :p) => :A provably unsat (no pigeonhole crash).
    let f02_0012 = r#"Prefix(:=<http://example.org/f02_12#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
  Declaration(Class(:A)) Declaration(Class(:E))
  Declaration(DataProperty(:p))
  DataPropertyRange(:p xsd:byte)
  SubClassOf(:E DataHasValue(:p "1"^^xsd:byte))
  SubClassOf(:A DataExactCardinality(512 :p))
)"#;
    for (label, route, env) in [
        ("auto", "auto", &[][..]),
        ("nosym", "auto", &[("KM_NO_SYMBOLIC_SOURCE_BRIDGE", "1")][..]),
        ("cb_plain1", "cb_plain1", &[][..]),
    ] {
        let out = classify(f02_0012, route, &[], env);
        assert!(out.status.success(), "{label}: {}", String::from_utf8_lossy(&out.stderr));
        let v = parse_json(&out);
        assert_eq!(v["consistent"], true);
        assert!(unsat_set(&v).iter().any(|c| c.ends_with("#A")), "{label}: {v}");
        assert!(!unsat_set(&v).iter().any(|c| c.ends_with("#E")), "{label}: {v}");
    }

    // 4. Infinite-range huge cardinality (`xsd:integer`): cannot simplify; must
    //    refuse cleanly (`rc=3`, empty stdout, naming construct, size, and budget).
    let inf_huge = r#"Prefix(:=<http://example.org/inf_huge#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
  Declaration(Class(:B)) Declaration(Class(:C))
  Declaration(DataProperty(:p))
  DataPropertyRange(:p xsd:integer)
  SubClassOf(:C DataHasValue(:p "1"^^xsd:integer))
  SubClassOf(DataMaxCardinality(20000 :p xsd:integer) :B)
)"#;
    for (label, route, extra_args) in [
        ("auto_strict", "auto", &[][..]),
        (
            "auto_lenient",
            "auto",
            &["--lenient", "--unknown-datatypes=free"][..],
        ),
        ("cb_plain1", "cb_plain1", &[][..]),
        ("ht_bridge", "ht_bridge", &[][..]),
        ("manual", "manual", &[][..]),
    ] {
        let out = classify(inf_huge, route, extra_args, &[]);
        assert_clean_refusal(&out, label, "max cardinality", "20000", "memory budget");
    }
    let ofn_out = run_km(inf_huge, &["ofn"], &[]);
    assert_clean_refusal(
        &ofn_out,
        "standalone_ofn",
        "max cardinality",
        "20000",
        "memory budget",
    );
}

/// Exact cost-budget boundary around a 1 MiB budget (`KM_EXPANSION_BUDGET_MB=1`)
/// for all six OWL 2 cardinality constructors (object and data; min, max, exact;
/// qualified and unqualified) when the clausal frontend runs.
/// Confirms `below budget` is answered exactly and `above budget` refuses cleanly,
/// and confirms positive `AtMost` (1 clause) is NOT charged like quadratic `AtLeast`.
#[test]
fn clausal_cost_budget_neighbours_all_six_constructs_qualified_and_unqualified() {
    // At 1 MiB (1,048,576 bytes) with classify weights (1,450 B/ineq, 620 B/head_eq):
    // - Positive AtLeast(37): 666*1450 + 74*1000 = 1,039,700 B <= 1 MiB (OK)
    // - Positive AtLeast(39): 741*1450 + 78*1000 = 1,152,450 B > 1 MiB (REFUSE)
    // - Positive AtMost(57): 1653*620 + 1000 = 1,025,860 B <= 1 MiB (OK — much larger than AtLeast!)
    // - Positive AtMost(59): 1770*620 + 1000 = 1,098,400 B > 1 MiB (REFUSE)
    // - Negative AtMost(30): 465*(1450+620) + 63*1000 = 1,025,550 B <= 1 MiB (OK)
    // - Negative AtMost(32): 528*(1450+620) + 67*1000 = 1,159,960 B > 1 MiB (REFUSE)
    // - Positive Exact(30): AtLeast(30) + AtMost(30) = 435*1450 + 465*620 + 61*1000 = 980,050 B <= 1 MiB (OK)
    // - Positive Exact(32): 496*1450 + 528*620 + 65*1000 = 1,111,560 B > 1 MiB (REFUSE)
    let env = &[
        ("KM_NO_SYMBOLIC_SOURCE_BRIDGE", "1"),
        ("KM_EXPANSION_BUDGET_MB", "1"),
    ][..];

    let wrap_obj = |axioms: &str| {
        format!(
            "Prefix(:=<http://example.org/lim#>)\n\
             Ontology(\n\
               Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:Clash))\n\
               Declaration(ObjectProperty(:r))\n\
               {axioms}\n)\n"
        )
    };
    let wrap_data = |axioms: &str| {
        format!(
            "Prefix(:=<http://example.org/lim#>)\n\
             Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n\
             Ontology(\n\
               Declaration(Class(:A)) Declaration(Class(:C)) Declaration(Class(:Clash))\n\
               Declaration(DataProperty(:p))\n\
               DataPropertyRange(:p xsd:short)\n\
               SubClassOf(:C DataHasValue(:p \"1\"^^xsd:short))\n\
               {axioms}\n)\n"
        )
    };

    for (qual_tag, filler) in [("qual", " :B"), ("unqual", "")] {
        let ok_min = classify(
            &wrap_obj(&format!("SubClassOf(:A ObjectMinCardinality(37 :r{filler}))")),
            "auto",
            &[],
            env,
        );
        assert!(ok_min.status.success(), "ObjMin({qual_tag}, 37): {}", String::from_utf8_lossy(&ok_min.stderr));
        let over_min = classify(
            &wrap_obj(&format!("SubClassOf(:A ObjectMinCardinality(39 :r{filler}))")),
            "auto",
            &[],
            env,
        );
        assert_clean_refusal(&over_min, &format!("ObjMin({qual_tag}, 39)"), "min cardinality", "39", "1 MiB");

        // Positive AtMost(57) fits because positive AtMost emits 1 clause, not O(n^2) clauses.
        let ok_max_pos = classify(
            &wrap_obj(&format!("SubClassOf(:A ObjectMaxCardinality(57 :r{filler}))")),
            "auto",
            &[],
            env,
        );
        assert!(ok_max_pos.status.success(), "ObjMaxPos({qual_tag}, 57): {}", String::from_utf8_lossy(&ok_max_pos.stderr));
        let over_max_pos = classify(
            &wrap_obj(&format!("SubClassOf(:A ObjectMaxCardinality(59 :r{filler}))")),
            "auto",
            &[],
            env,
        );
        assert_clean_refusal(&over_max_pos, &format!("ObjMaxPos({qual_tag}, 59)"), "max cardinality", "59", "1 MiB");

        let ok_max_neg = classify(
            &wrap_obj(&format!("SubClassOf(ObjectMaxCardinality(30 :r{filler}) :A)")),
            "auto",
            &[],
            env,
        );
        assert!(ok_max_neg.status.success(), "ObjMaxNeg({qual_tag}, 30): {}", String::from_utf8_lossy(&ok_max_neg.stderr));
        let over_max_neg = classify(
            &wrap_obj(&format!("SubClassOf(ObjectMaxCardinality(32 :r{filler}) :A)")),
            "auto",
            &[],
            env,
        );
        assert_clean_refusal(&over_max_neg, &format!("ObjMaxNeg({qual_tag}, 32)"), "max cardinality", "32", "1 MiB");

        let ok_exact = classify(
            &wrap_obj(&format!("SubClassOf(:A ObjectExactCardinality(30 :r{filler}))")),
            "auto",
            &[],
            env,
        );
        assert!(ok_exact.status.success(), "ObjExact({qual_tag}, 30): {}", String::from_utf8_lossy(&ok_exact.stderr));
        let over_exact = classify(
            &wrap_obj(&format!("SubClassOf(:A ObjectExactCardinality(32 :r{filler}))")),
            "auto",
            &[],
            env,
        );
        assert_clean_refusal(&over_exact, &format!("ObjExact({qual_tag}, 32)"), "cardinality", "32", "1 MiB");
    }

    for (qual_tag, filler) in [("qual", " xsd:short"), ("unqual", "")] {
        let ok_min = classify(
            &wrap_data(&format!("SubClassOf(:A DataMinCardinality(37 :p{filler}))")),
            "auto",
            &[],
            env,
        );
        assert!(ok_min.status.success(), "DataMin({qual_tag}, 37): {}", String::from_utf8_lossy(&ok_min.stderr));
        let over_min = classify(
            &wrap_data(&format!("SubClassOf(:A DataMinCardinality(39 :p{filler}))")),
            "auto",
            &[],
            env,
        );
        assert_clean_refusal(&over_min, &format!("DataMin({qual_tag}, 39)"), "min cardinality", "39", "1 MiB");

        let ok_max_pos = classify(
            &wrap_data(&format!("SubClassOf(:A DataMaxCardinality(57 :p{filler}))")),
            "auto",
            &[],
            env,
        );
        assert!(ok_max_pos.status.success(), "DataMaxPos({qual_tag}, 57): {}", String::from_utf8_lossy(&ok_max_pos.stderr));
        let over_max_pos = classify(
            &wrap_data(&format!("SubClassOf(:A DataMaxCardinality(59 :p{filler}))")),
            "auto",
            &[],
            env,
        );
        assert_clean_refusal(&over_max_pos, &format!("DataMaxPos({qual_tag}, 59)"), "max cardinality", "59", "1 MiB");

        let ok_max_neg = classify(
            &wrap_data(&format!("SubClassOf(DataMaxCardinality(30 :p{filler}) :A)")),
            "auto",
            &[],
            env,
        );
        assert!(ok_max_neg.status.success(), "DataMaxNeg({qual_tag}, 30): {}", String::from_utf8_lossy(&ok_max_neg.stderr));
        let over_max_neg = classify(
            &wrap_data(&format!("SubClassOf(DataMaxCardinality(32 :p{filler}) :A)")),
            "auto",
            &[],
            env,
        );
        assert_clean_refusal(&over_max_neg, &format!("DataMaxNeg({qual_tag}, 32)"), "max cardinality", "32", "1 MiB");

        let ok_exact = classify(
            &wrap_data(&format!("SubClassOf(:A DataExactCardinality(30 :p{filler}))")),
            "auto",
            &[],
            env,
        );
        assert!(ok_exact.status.success(), "DataExact({qual_tag}, 30): {}", String::from_utf8_lossy(&ok_exact.stderr));
        let over_exact = classify(
            &wrap_data(&format!("SubClassOf(:A DataExactCardinality(32 :p{filler}))")),
            "auto",
            &[],
            env,
        );
        assert_clean_refusal(&over_exact, &format!("DataExact({qual_tag}, 32)"), "cardinality", "32", "1 MiB");
    }
}

/// Nested cardinality occurrences across existential, universal, complement,
/// domain/range, ABox ClassAssertion, DisjointClasses, HasKey, and SWRL
/// `DLSafeRule` must all refuse cleanly before allocating.
#[test]
fn nested_and_rule_and_abox_high_cardinalities_refuse_cleanly() {
    let no_sym = &[("KM_NO_SYMBOLIC_SOURCE_BRIDGE", "1")][..];
    let header = r#"Prefix(:=<http://example.org/nest#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C))
  Declaration(ObjectProperty(:op)) Declaration(ObjectProperty(:r))
  Declaration(DataProperty(:p))
  Declaration(NamedIndividual(:a))
"#;

    let cases: [(&str, &str, &str); 9] = [
        (
            "nested_exists",
            "SubClassOf(:A ObjectSomeValuesFrom(:op ObjectMinCardinality(20001 :r :B)))",
            "20001",
        ),
        (
            "nested_forall",
            "SubClassOf(:A ObjectAllValuesFrom(:op ObjectMaxCardinality(20001 :r :B)))",
            "20001",
        ),
        (
            "negated_max_huge",
            "SubClassOf(:A ObjectComplementOf(ObjectMaxCardinality(20000 :r :B)))",
            "20000",
        ),
        (
            "negated_min_huge",
            "SubClassOf(:A ObjectComplementOf(ObjectMinCardinality(20001 :r :B)))",
            "20001",
        ),
        (
            "obj_prop_domain",
            "ObjectPropertyDomain(:op ObjectMinCardinality(20001 :r :B))",
            "20001",
        ),
        (
            "obj_prop_range",
            "ObjectPropertyRange(:op ObjectExactCardinality(20001 :r :B))",
            "20001",
        ),
        (
            "abox_class_assertion",
            "ClassAssertion(ObjectMinCardinality(20001 :r :B) :a)",
            "20001",
        ),
        (
            "disjoint_classes_nested",
            "DisjointClasses(:A ObjectIntersectionOf(:B ObjectMinCardinality(20001 :r :C)))",
            "20001",
        ),
        (
            "dlsafe_rule_class_atom",
            "DLSafeRule(Body(ClassAtom(ObjectMinCardinality(20001 :r :B) Variable(:x))) Head(ClassAtom(:C Variable(:x))))",
            "20001",
        ),
    ];

    for (label, axiom, expected_card) in cases {
        let src = format!("{header}  {axiom}\n)");
        let out = classify(&src, "auto", &[], no_sym);
        assert_clean_refusal(&out, label, "cardinality", expected_card, "memory budget");
    }
}

/// Extreme cardinalities (`u32::MAX`, `2^32`, `2^32 + 1`, `i64::MAX`, and
/// integers exceeding `i64::MAX`) must refuse cleanly with exit code 3 without
/// truncation, overflow panic, or allocation.
#[test]
fn extreme_and_overflow_cardinalities_refuse_cleanly() {
    let header = r#"Prefix(:=<http://example.org/ext#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
  Declaration(Class(:A)) Declaration(Class(:B))
  Declaration(ObjectProperty(:r)) Declaration(DataProperty(:p))
  DataPropertyRange(:p xsd:integer)
"#;

    let cases = [
        (
            "u32_max_neg_max",
            "SubClassOf(ObjectMaxCardinality(4294967295 :r :B) :A)",
            "4294967295",
        ),
        (
            "two_pow_32_data_min_minus_zero",
            "SubClassOf(:A DataMinCardinality(4294967296 :p))\n  SubClassOf(:A ObjectComplementOf(DataHasValue(:p \"0\"^^xsd:integer)))",
            "4294967296",
        ),
        (
            "over_u32_data_min",
            "DataPropertyRange(:p xsd:integer)\n  SubClassOf(:A DataMinCardinality(4294967297 :p))\n  SubClassOf(:A ObjectComplementOf(DataHasValue(:p \"0\"^^xsd:integer)))",
            "4294967297",
        ),
        (
            "i64_max_obj_max",
            "SubClassOf(:A ObjectMaxCardinality(9223372036854775807 :r :B))",
            "9223372036854775807",
        ),
        (
            "i64_max_neg_obj_max",
            "SubClassOf(:A ObjectComplementOf(ObjectMaxCardinality(9223372036854775807 :r :B)))",
            "9223372036854775807",
        ),
        (
            "over_i64_max_obj_min",
            "SubClassOf(:A ObjectMinCardinality(99999999999999999999999999 :r :B))",
            "99999999999999999999999999",
        ),
        (
            "over_i64_max_data_min",
            "SubClassOf(:A DataMinCardinality(99999999999999999999999999 :p))",
            "99999999999999999999999999",
        ),
    ];

    for (label, axiom, expected_card) in cases {
        let src = format!("{header}  {axiom}\n)");
        let out = classify(&src, "auto", &[], &[]);
        assert_clean_refusal(&out, label, "cardinality", expected_card, "memory budget");
    }
}

/// Symbolic-source ontologies (`xsd:float` exact 4,278,190,083; 1,000,000 object
/// clash; `TAON` 2022 probe; `F11_0259` 4096 exact + nominal; `6,000` nominal
/// min) all solve cleanly in default `auto` mode (with default compact distinct
/// groups), while forced clausal routes cleanly refuse huge bounds.
#[test]
fn symbolic_source_and_default_compact_distinct_groups_preserve_high_cardinalities() {
    let float_exact = r#"Prefix(:=<http://example.org/sym#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
  Declaration(Class(:A))
  Declaration(DataProperty(:p))
  DataPropertyRange(:p xsd:float)
  SubClassOf(:A DataMinCardinality(4278190083 :p))
)"#;
    let out_auto = classify(float_exact, "auto", &[], &[]);
    assert!(out_auto.status.success(), "{}", String::from_utf8_lossy(&out_auto.stderr));
    let v = parse_json(&out_auto);
    assert_eq!(v["consistent"], true);
    assert!(unsat_set(&v).is_empty());

    let out_cb = classify(float_exact, "cb_plain1", &[], &[]);
    assert_clean_refusal(&out_cb, "float_exact_cb_plain1", "min cardinality", "4278190083", "memory budget");

    let million_clash = r#"Prefix(:=<http://example.org/sym2#>)
Ontology(
  Declaration(Class(:A)) Declaration(Class(:B))
  Declaration(ObjectProperty(:r))
  SubClassOf(:A ObjectMinCardinality(1000000 :r :B))
  SubClassOf(:A ObjectMaxCardinality(999999 :r :B))
)"#;
    let out_m = classify(million_clash, "auto", &[], &[]);
    assert!(out_m.status.success(), "{}", String::from_utf8_lossy(&out_m.stderr));
    let vm = parse_json(&out_m);
    assert_eq!(vm["consistent"], true);
    assert!(unsat_set(&vm).iter().any(|c| c.ends_with("#A")));

    let out_m_manual = classify(million_clash, "manual", &[], &[]);
    assert_clean_refusal(&out_m_manual, "million_clash_manual", "min cardinality", "1000000", "memory budget");

    // Default compact distinct groups solves F11_0259 (4096) and 6000 nominal fast with zero env vars.
    let f11_0259 = r#"Prefix(:=<http://example.org/f11#>)
Ontology(
  Declaration(Class(:A)) Declaration(Class(:B))
  Declaration(ObjectProperty(:r))
  Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
  SubClassOf(:A ObjectExactCardinality(4096 :r :B))
  SubClassOf(:A ObjectOneOf(:a :b))
)"#;
    let out_f11 = classify(f11_0259, "auto", &[], &[]);
    assert!(out_f11.status.success(), "F11_0259 default: {}", String::from_utf8_lossy(&out_f11.stderr));
    assert_eq!(parse_json(&out_f11)["consistent"], true);

    let nom_10000 = r#"Prefix(:=<http://example.org/nom10k#>)
Ontology(
  Declaration(Class(:A)) Declaration(Class(:B))
  Declaration(ObjectProperty(:r))
  Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
  SubClassOf(:A ObjectMinCardinality(10000 :r :B))
  SubClassOf(:A ObjectOneOf(:a :b))
)"#;
    let out_10k = classify(nom_10000, "auto", &[], &[]);
    assert!(out_10k.status.success(), "nom_10000 default: {}", String::from_utf8_lossy(&out_10k.stderr));
    assert_eq!(parse_json(&out_10k)["consistent"], true);

    // Global finite-range simplification solves huge DataMinCardinality on xsd:boolean even in clausal mode.
    let bool_huge = r#"Prefix(:=<http://example.org/boolhuge#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
  Declaration(Class(:A))
  Declaration(DataProperty(:p))
  DataPropertyRange(:p xsd:boolean)
  SubClassOf(:A DataMinCardinality(100000 :p))
)"#;
    let out_bh = classify(bool_huge, "auto", &[], &[("KM_NO_SYMBOLIC_SOURCE_BRIDGE", "1")]);
    assert!(out_bh.status.success(), "bool_huge clausal: {}", String::from_utf8_lossy(&out_bh.stderr));
    let vbh = parse_json(&out_bh);
    assert_eq!(vbh["consistent"], true);
    assert!(unsat_set(&vbh).iter().any(|c| c.ends_with("#A")), "{vbh}");

    // TAON probe shape (2022) stays solved.
    let taon_probe = r#"Prefix(:=<http://example.org/taonprobe#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
  Declaration(Class(:Drug)) Declaration(Class(:Puyouheng)) Declaration(Class(:X)) Declaration(Class(:Y))
  Declaration(ObjectProperty(:has_ind))
  Declaration(DataProperty(:approved_date))
  DataPropertyRange(:approved_date xsd:dateTime)
  SubClassOf(:Puyouheng :Drug)
  SubClassOf(:Puyouheng ObjectIntersectionOf(
    ObjectSomeValuesFrom(:has_ind ObjectUnionOf(:X :Y))
    DataExactCardinality(2022 :approved_date xsd:dateTime)))
  SubClassOf(:X ObjectComplementOf(:Y))
)"#;
    let out_taon = classify(taon_probe, "auto", &["--lenient", "--unknown-datatypes=free"], &[]);
    assert!(out_taon.status.success(), "{}", String::from_utf8_lossy(&out_taon.stderr));
    assert_eq!(parse_json(&out_taon)["consistent"], true);
}

fn at_most_on_the_left(n: usize) -> String {
    format!(
        "Prefix(:=<http://example.org/lhs#>)\nOntology(\n\
         Declaration(Class(:A)) Declaration(Class(:B)) Declaration(ObjectProperty(:r))\n\
         Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))\n\
         SubClassOf(ObjectMaxCardinality({n} :r) :A)\n)"
    )
}

/// The branch guard stops on the real memory of the search, not on its
/// estimate (6 GiB for 8,000 successors, of which 1.8 GiB are used).
/// 2,000 successors are estimated at 401 MiB and take about 90: a budget of
/// 256 MiB must not cost the answer. 8,000 successors pass 512 MiB for real
/// and stop soon after. Both ontologies are consistent: the only axiom is met
/// by an `:A` that holds everything.
#[cfg(target_os = "linux")]
#[test]
fn branch_guard_stops_on_real_memory() {
    let run = |n: usize, mb: &str| {
        classify_with_peak_rss_kib(
            &at_most_on_the_left(n),
            "auto",
            &[],
            &[("KM_SYMBOLIC_SOURCE_BRIDGE", "1"), ("KM_EXPANSION_BUDGET_MB", mb)],
        )
    };
    let (within, _) = run(2000, "256");
    assert!(within.status.success(), "{}", String::from_utf8_lossy(&within.stderr));
    assert_eq!(parse_json(&within)["consistent"], true);
    let (beyond, peak_kib) = run(8000, "512");
    assert_clean_refusal(&beyond, "lhs_max_8000", "cardinality branching", "8001", "512 MiB");
    assert!(peak_kib < 900 * 1024, "peak {peak_kib} KiB under a budget of 512 MiB");
}

/// The default budget stops 20,000 successors before 8 GiB.
#[cfg(target_os = "linux")]
#[ignore = "takes almost 8 GiB of memory"]
#[test]
fn branch_guard_stops_20000_successors_before_8_gib() {
    let (out, peak_kib) = classify_with_peak_rss_kib(
        &at_most_on_the_left(20_000),
        "auto",
        &[],
        &[("KM_SYMBOLIC_SOURCE_BRIDGE", "1")],
    );
    assert_clean_refusal(&out, "lhs_max_20000", "cardinality branching", "20001", "6656 MiB");
    assert!(peak_kib < 8 * 1024 * 1024, "peak {peak_kib} KiB");
}

/// Completion cost-based guards (`u08.rs`):
/// - `A9` role-hierarchy multiplier (`1,000` super-roles x `4,096`) refuses cleanly before allocating.
/// - `A11` depth-2 nesting (`512 -> 512` under tight budget) stops cleanly via live distinct-node tracking.
/// - `A12` clique clash (`AtLeast(4000 :r :B) ⊓ AtMost(3999 :r :C)`, `B ⊑ C`) solves quickly via lazy materialization.
/// - `func_obj_min_nom` (`FunctionalObjectProperty(:r)` + `ObjectMinCardinality(1000000 :r :B)`) clashes in O(1).
/// - Huge `n = 500,000` in completion refuses cleanly (`rc=3`) in both `auto` and `KM_SYMBOLIC_SOURCE_BRIDGE=1`.
#[test]
fn completion_cost_guards_cover_role_hierarchy_depth2_clique_clash_and_functional_roles() {
    // 1. A9: 1000-deep role hierarchy x ObjectMinCardinality(4096) + ObjectOneOf
    let mut a9 = String::from(
        "Prefix(:=<http://example.org/a9#>)\nOntology(\n\
         Declaration(Class(:A)) Declaration(Class(:B))\n\
         Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))\n",
    );
    for i in 0..1000 {
        a9.push_str(&format!("Declaration(ObjectProperty(:r{i}))\n"));
    }
    for i in 0..999 {
        a9.push_str(&format!("SubObjectPropertyOf(:r{i} :r{})\n", i + 1));
    }
    a9.push_str("SubClassOf(:A ObjectMinCardinality(4096 :r0 :B))\nSubClassOf(:A ObjectOneOf(:a :b))\n)\n");
    let out_a9_sym = classify(&a9, "auto", &[], &[("KM_SYMBOLIC_SOURCE_BRIDGE", "1")]);
    assert_clean_refusal(&out_a9_sym, "A9_sym", "role links", "4096", "memory budget");
    let out_a9_auto = classify(&a9, "auto", &[], &[]);
    assert_clean_refusal(&out_a9_auto, "A9_auto", "cardinality", "4096", "memory budget");

    // 2. A11: depth-2 nesting (`512 -> 512`): solves cleanly with SatCache, and
    //    when SatCache is disabled (`KM_HT_NO_SATCACHE=1`) under a 32 MiB budget
    //    stops cleanly via live distinct-node tracking (never OOM/timeout).
    let a11 = r#"Prefix(:=<http://example.org/a11#>)
Ontology(
  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C))
  Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s))
  Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
  SubClassOf(:A ObjectMinCardinality(512 :r :B))
  SubClassOf(:B ObjectMinCardinality(512 :s :C))
  SubClassOf(:A ObjectOneOf(:a :b))
)"#;
    let out_a11_ok = classify(a11, "auto", &[], &[("KM_SYMBOLIC_SOURCE_BRIDGE", "1")]);
    assert!(out_a11_ok.status.success(), "A11 default satcache failed: {}", String::from_utf8_lossy(&out_a11_ok.stderr));
    assert_eq!(parse_json(&out_a11_ok)["consistent"], true);
    let out_a11 = classify(
        a11,
        "auto",
        &[],
        &[
            ("KM_SYMBOLIC_SOURCE_BRIDGE", "1"),
            ("KM_HT_NO_SATCACHE", "1"),
            ("KM_EXPANSION_BUDGET_MB", "12"),
        ],
    );
    assert_clean_refusal(&out_a11, "A11_depth2", "completion at-least", "512", "12 MiB");

    // 2b. COW branch-epoch guard: SubClassOf(ObjectMaxCardinality(2000 :r), :A)
    //     pushes a nested COW epoch per distinct successor (`O(n^2)` memory);
    //     under a 64 MiB budget the single AtLeast(2001) fits (~36 MiB) and
    //     `branch_epoch_within_budget` refuses cleanly before OOM, while a
    //     512 MiB budget allows it to solve cleanly (`rc=0`).
    let lhs_max_2000 = r#"Prefix(:=<http://example.org/lhs2k#>)
Ontology(
  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(ObjectProperty(:r))
  Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
  SubClassOf(ObjectMaxCardinality(2000 :r) :A)
)"#;
    let out_epoch = classify(
        lhs_max_2000,
        "auto",
        &[],
        &[
            ("KM_SYMBOLIC_SOURCE_BRIDGE", "1"),
            ("KM_EXPANSION_BUDGET_MB", "64"),
        ],
    );
    assert_clean_refusal(
        &out_epoch,
        "lhs_max_2000_epoch_guard",
        "cardinality branching",
        "2001",
        "64 MiB",
    );
    let out_epoch_ok = classify(
        lhs_max_2000,
        "auto",
        &[],
        &[
            ("KM_SYMBOLIC_SOURCE_BRIDGE", "1"),
            ("KM_EXPANSION_BUDGET_MB", "512"),
        ],
    );
    assert!(
        out_epoch_ok.status.success(),
        "lhs_max_2000 at 512 MiB failed: {}",
        String::from_utf8_lossy(&out_epoch_ok.stderr)
    );

    // 3. A12: AtLeast(4000 :r :B) ⊓ AtMost(3999 :r :C) with ∀r.C eagerly
    //    propagating :C onto all 4000 distinct successors directly triggers
    //    `ht_atmost_initialize_merging_nodes`'s clique-clash loop. With the
    //    lazy `seen_tps` guard, only one distinct edge is materialized (< 384
    //    MiB RSS); eager materialization creates 8M distinct edges (> 1.5 GiB).
    let a12 = r#"Prefix(:=<http://example.org/a12#>)
Ontology(
  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C))
  Declaration(ObjectProperty(:r))
  Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
  SubClassOf(:A ObjectAllValuesFrom(:r :C))
  SubClassOf(:A ObjectMinCardinality(4000 :r :B))
  SubClassOf(:A ObjectMaxCardinality(3999 :r :C))
  SubClassOf(:A ObjectOneOf(:a :b))
)"#;
    let t_a12 = std::time::Instant::now();
    #[cfg(target_os = "linux")]
    let (out_a12, a12_rss_kib) =
        classify_with_peak_rss_kib(a12, "auto", &[], &[("KM_SYMBOLIC_SOURCE_BRIDGE", "1")]);
    #[cfg(not(target_os = "linux"))]
    let out_a12 = classify(a12, "auto", &[], &[("KM_SYMBOLIC_SOURCE_BRIDGE", "1")]);
    let a12_elapsed = t_a12.elapsed();
    assert!(out_a12.status.success(), "A12 failed: {}", String::from_utf8_lossy(&out_a12.stderr));
    #[cfg(target_os = "linux")]
    assert!(
        a12_rss_kib < 384 * 1024,
        "A12 clique clash must avoid eager 8M-edge materialization (peak RSS {} MiB, took {a12_elapsed:?})",
        a12_rss_kib / 1024
    );
    assert!(
        a12_elapsed < std::time::Duration::from_secs(12),
        "A12 clique clash must avoid eager 8M-edge materialization (took {a12_elapsed:?})"
    );
    let v12 = parse_json(&out_a12);
    assert_eq!(v12["consistent"], true);
    assert!(unsat_set(&v12).iter().any(|c| c.ends_with("#A")), "{v12}");

    // 4. Functional role fast clash in O(1) for n = 1,000,000 in both auto and sym.
    let func_huge = r#"Prefix(:=<http://example.org/funchuge#>)
Ontology(
  Declaration(Class(:A)) Declaration(Class(:B))
  Declaration(ObjectProperty(:r))
  Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
  FunctionalObjectProperty(:r)
  SubClassOf(:A ObjectMinCardinality(1000000 :r :B))
  SubClassOf(:A ObjectOneOf(:a :b))
)"#;
    for (label, env) in [
        ("func_auto", &[][..]),
        ("func_sym", &[("KM_SYMBOLIC_SOURCE_BRIDGE", "1")][..]),
    ] {
        let out = classify(func_huge, "auto", &[], env);
        assert!(out.status.success(), "{label}: {}", String::from_utf8_lossy(&out.stderr));
        let vf = parse_json(&out);
        assert_eq!(vf["consistent"], true);
        assert!(unsat_set(&vf).iter().any(|c| c.ends_with("#A")), "{label}: {vf}");
    }

    // 5. Huge single expansion (500,000 > 6.5 GiB even with compact distinct groups).
    let huge_u08 = r#"Prefix(:=<http://example.org/hugeu08#>)
Ontology(
  Declaration(Class(:A)) Declaration(Class(:B))
  Declaration(ObjectProperty(:r))
  Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
  SubClassOf(:A ObjectMinCardinality(500000 :r :B))
  SubClassOf(:A ObjectOneOf(:a :b))
)"#;
    let out_sym = classify(huge_u08, "auto", &[], &[("KM_SYMBOLIC_SOURCE_BRIDGE", "1")]);
    assert_clean_refusal(&out_sym, "huge_u08_sym", "completion at-least", "500000", "memory budget");
    let out_auto = classify(huge_u08, "auto", &[], &[]);
    assert_clean_refusal(&out_auto, "huge_u08_auto", "min cardinality", "500000", "memory budget");
}

/// Parallel subject workers (`KM_BRIDGE_SUBJECT_WORKERS=4`) must preserve the
/// full refusal message (construct, size, and budget) from any rayon thread.
#[test]
fn parallel_subject_workers_preserve_cardinality_refusal_message() {
    let mut src = String::from(
        "Prefix(:=<http://example.org/par89#>)\nOntology(\n\
         Declaration(Class(:B)) Declaration(ObjectProperty(:r))\n\
         Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))\n",
    );
    for i in 0..8 {
        src.push_str(&format!(
            "Declaration(Class(:P{i}))\n\
             SubClassOf(:P{i} ObjectMinCardinality(500000 :r :B))\n\
             SubClassOf(:P{i} ObjectOneOf(:a :b))\n"
        ));
    }
    src.push(')');

    let out_w1 = classify(
        &src,
        "auto",
        &[],
        &[
            ("KM_SYMBOLIC_SOURCE_BRIDGE", "1"),
            ("KM_BRIDGE_SUBJECT_WORKERS", "1"),
        ],
    );
    assert_clean_refusal(&out_w1, "par_w1", "completion at-least", "500000", "memory budget");

    let out_w4 = classify(
        &src,
        "auto",
        &[],
        &[
            ("KM_SYMBOLIC_SOURCE_BRIDGE", "1"),
            ("KM_BRIDGE_SUBJECT_WORKERS", "4"),
            ("KM_BRIDGE_SUBJECT_WORKERS_OVERRIDE", "1"),
            ("KM_THREADS", "4"),
        ],
    );
    assert_clean_refusal(&out_w4, "par_w4", "completion at-least", "500000", "memory budget");
}

/// Cumulative clausal budget and role-color mode (`KM_CARDINALITY_COLORS=1`)
/// refuse before allocating when estimated bytes exceed the budget.
#[test]
fn cumulative_clausal_budget_and_color_mode_refuse_before_allocating() {
    let mut src = String::from("Prefix(:=<http://example.org/cum89#>)\nOntology(\nDeclaration(Class(:B))\n");
    for i in 0..20 {
        src.push_str(&format!(
            "Declaration(Class(:A{i})) Declaration(ObjectProperty(:r{i}))\n\
             SubClassOf(:A{i} ObjectMinCardinality(200 :r{i} :B))\n"
        ));
    }
    src.push(')');
    // Single AtLeast(200) is ~29 MiB; 20 of them are ~580 MiB > 100 MiB budget.
    let out = classify(
        &src,
        "auto",
        &[],
        &[
            ("KM_NO_SYMBOLIC_SOURCE_BRIDGE", "1"),
            ("KM_EXPANSION_BUDGET_MB", "100"),
        ],
    );
    assert_clean_refusal(&out, "cumulative_20x200", "cumulative clausal", "200", "100 MiB");

    // Role-color mode (`KM_CARDINALITY_COLORS=1`) solves n=500 in < 10 MiB,
    // but refuses n=500,000 (~10 GiB of linear/log clauses) before allocating.
    let color_huge = r#"Prefix(:=<http://example.org/col89#>)
Ontology(
  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(ObjectProperty(:r))
  SubClassOf(:A ObjectMinCardinality(500000 :r :B))
)"#;
    let out_col = classify(
        color_huge,
        "auto",
        &[],
        &[
            ("KM_NO_SYMBOLIC_SOURCE_BRIDGE", "1"),
            ("KM_CARDINALITY_COLORS", "1"),
        ],
    );
    assert_clean_refusal(&out_col, "color_500k", "min cardinality", "500000", "memory budget");
}

/// Direct unit checks of `check_cardinality_budget`, `estimate_clausal_cardinality_cost`,
/// and `estimate_completion_distinct_successor_cost`.
#[test]
fn check_cardinality_budget_direct_boundaries() {
    let r = Role::Name("r".into());
    let b = Box::new(Concept::Name("B".into()));
    let budget = kobayashi_marust::mem::DEFAULT_EXPANSION_MEMORY_BUDGET_BYTES;

    // Symbolic mode accepts `u32::MAX` on AtLeast and positive-only AtMost,
    // rejects `u32::MAX + 1` and negative-polarity `AtMost(u32::MAX)`.
    let mut ok_sym = Ontology::new();
    ok_sym.add(Axiom::SubClassOf(
        Concept::Name("A".into()),
        Concept::AtLeast(i64::from(u32::MAX), r.clone(), b.clone()),
    ));
    ok_sym.add(Axiom::SubClassOf(
        Concept::Name("A".into()),
        Concept::AtMost(i64::from(u32::MAX), r.clone(), b.clone()),
    ));
    assert!(check_cardinality_budget(&ok_sym, true, true, false, true, budget).is_ok());

    let mut neg_u32max_atmost = Ontology::new();
    neg_u32max_atmost.add(Axiom::SubClassOf(
        Concept::AtMost(i64::from(u32::MAX), r.clone(), b.clone()),
        Concept::Name("A".into()),
    ));
    assert!(check_cardinality_budget(&neg_u32max_atmost, true, true, false, true, budget).is_err());

    let mut i64max_atmost = Ontology::new();
    i64max_atmost.add(Axiom::SubClassOf(
        Concept::Name("A".into()),
        Concept::AtMost(i64::MAX, r.clone(), b.clone()),
    ));
    assert!(check_cardinality_budget(&i64max_atmost, true, true, false, true, budget).is_err());
    assert!(check_cardinality_budget(&i64max_atmost, false, true, false, true, budget).is_err());

    // `Not(AtLeast(0, r, huge))` simplifies to `Bottom` in NNF and never expands `huge`.
    let mut dead_filler = Ontology::new();
    dead_filler.add(Axiom::SubClassOf(
        Concept::Name("A".into()),
        Concept::Not(Box::new(Concept::AtLeast(
            0,
            r.clone(),
            Box::new(Concept::AtLeast(100_000, r, b)),
        ))),
    ));
    assert!(check_cardinality_budget(&dead_filler, false, true, false, true, budget).is_ok());

    // Positive AtMost emits 0 inequality clauses and costs strictly less than AtLeast.
    let (am_ineq, am_eq, _, am_bytes) =
        estimate_clausal_cardinality_cost(true, 1000, true, false, false, false, true);
    let (al_ineq, _, _, al_bytes) =
        estimate_clausal_cardinality_cost(false, 1000, true, false, false, false, true);
    assert_eq!(am_ineq, 0);
    assert_eq!(am_eq, 1001 * 1000 / 2);
    assert_eq!(al_ineq, 1000 * 999 / 2);
    assert!(am_bytes < al_bytes);

    // Compact completion cost is O(n), explicit completion cost is O(n^2), and
    // role hierarchy multiplies role links linearly.
    let (rl1, ex1, b_compact) = estimate_completion_distinct_successor_cost(4096, 1, true);
    let (rl1000, _, b_hier) = estimate_completion_distinct_successor_cost(4096, 1000, true);
    let (_, ex_expl, b_expl) = estimate_completion_distinct_successor_cost(4096, 1, false);
    assert_eq!(rl1, 4096);
    assert_eq!(rl1000, 4_096_000);
    assert_eq!(ex1, 0);
    assert_eq!(ex_expl, 4096 * 4095 / 2);
    assert!(b_compact < b_expl);
    assert!(b_hier > budget);
}

/// Open branches share the node vector: only the successor tables of counted
/// nodes are copied, so ordinary nodes must not be charged per open branch.
#[test]
fn branch_epoch_estimate_charges_counted_nodes_only() {
    let budget = kobayashi_marust::mem::DEFAULT_EXPANSION_MEMORY_BUDGET_BYTES;
    // Uberon, UBERON_0009548 and CL_0002312: a few counted pairs, 30,000
    // nodes, 2,500 open disjunctions; measured growth is far below 1 GiB.
    assert!(estimate_branch_epoch_bytes(2480, 1266, 29216) < budget / 10);
    assert!(estimate_branch_epoch_bytes(2439, 138, 29809) < budget / 10);
    // One hub with n distinct successors and n nested merges stays quadratic
    // (measured peak: 1.79 GiB for n = 8000).
    assert!(estimate_branch_epoch_bytes(8000, 8001, 8002) > 1_920_000_000);
    assert!(estimate_branch_epoch_bytes(20000, 20001, 20002) > budget);
    assert_eq!(estimate_branch_epoch_bytes(u64::MAX, u64::MAX, u64::MAX), u64::MAX);
}

/// Functional roles simplify `>= n` (n >= 2) to Bottom and `<= n` (n >= 1) to Top;
/// `<= n` on a functional role must NEVER clash in either default or symbolic mode.
#[test]
fn functional_role_atmost_is_satisfiable_and_atleast_clashes() {
    let ont = r#"Prefix(:=<http://example.org/fnok#>)
Ontology(
  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C)) Declaration(Class(:D))
  Declaration(ObjectProperty(:r))
  FunctionalObjectProperty(:r)
  SubClassOf(:A ObjectMaxCardinality(2 :r :B))
  SubClassOf(:C ObjectMaxCardinality(500 :r :B))
  SubClassOf(:D ObjectMinCardinality(2 :r :B))
)"#;
    for env in [&[][..], &[("KM_SYMBOLIC_SOURCE_BRIDGE", "1")][..]] {
        let out = classify(ont, "auto", &[], env);
        assert!(out.status.success(), "env={env:?} stderr={}", String::from_utf8_lossy(&out.stderr));
        let v = parse_json(&out);
        assert_eq!(v["consistent"], true);
        let u = unsat_set(&v);
        assert!(!u.iter().any(|c| c.ends_with("#A")), "A (<=2 func) must be sat: {u:?}");
        assert!(!u.iter().any(|c| c.ends_with("#C")), "C (<=500 func) must be sat: {u:?}");
        assert!(u.iter().any(|c| c.ends_with("#D")), "D (>=2 func) must be unsat: {u:?}");
    }
}
