//! Regression tests for release 2.1.1 completeness fixes (agent a77).
//!
//! 1. **Integral exclusive-bound tightening in `datatypes::range_subsumed` /
//!    `range_disjoint`**:
//!    - Witnesses `F2_01_decimal_overlaps_0468` and `w2_f2_int_excl_equiv_D`:
//!      `xsd:short (5, 16]` = `{6..16} ⊆ {6..17}` = `xsd:short [6, 17]`, so
//!      `:B ⊑ :D` is entailed.
//!    - Sibling cases: `minExclusive` / `maxExclusive` on both sides, all XSD
//!      integral subtypes (`long`, `int`, `short`, `byte`, `unsigned*`,
//!      `nonNegativeInteger`, `positiveInteger`, `nonPositiveInteger`,
//!      `negativeInteger`), disjoint exclusive integral ranges, fractional facet
//!      endpoints on integral bases, empty integral gaps, and dense-decimal
//!      soundness (dense `(5, 16]` must NOT tighten to `[6, 17]`, while dense
//!      `(5, 6)` IS disjoint from `xsd:integer`).
//!
//! 2. **Finite-range exhaustion by `DataOneOf` (and integral cells)**:
//!    - Witnesses `f2_surg_19` and `f2_surg_20`: `xsd:integer[1, 9]` exhausted
//!      by `DataOneOf("1".."9")` (or `DataMinCardinality(2)` + `DataMaxCardinality(0)`
//!      over `DataOneOf("1".."8")`) makes `:A` unsatisfiable.
//!    - Sibling cases: `DataOneOf` inside `DataComplementOf`, `DataUnionOf`,
//!      `DataIntersectionOf`; mixed `DataHasValue` + `DataOneOf`; cross-datatype
//!      lexical aliases inside `DataOneOf`; integral cells created by splitting
//!      larger/unbounded ranges (`[1, 100] \ [1, 90]`, `nonNegativeInteger \ [10, ∞)`);
//!      mixed `xsd:integer` + `xsd:decimal[1, 11]`; finite `xsd:string` patterns
//!      and finite `xsd:float` ULP intervals; fail-closed (`rc=3`) when a finite
//!      integral cell exceeds `MAX_COUNTED_COVER`.

use kobayashi_marust::frontend::clauses::Atom;
use kobayashi_marust::frontend::datatypes::{datatype_relation_clauses, datatype_relations_decidable};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::process::{Command, Output, Stdio};
use std::time::{Duration, Instant};

const OWL_THING_NAMES: &[&str] = &["http://www.w3.org/2002/07/owl#Thing", "owl:Thing"];
const OWL_NOTHING_NAMES: &[&str] = &["http://www.w3.org/2002/07/owl#Nothing", "owl:Nothing"];

const HDR: &str = "\
Prefix(:=<http://example.org/a77#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a77/test>
  Declaration(Class(:A))
  Declaration(Class(:B))
  Declaration(Class(:C))
  Declaration(Class(:D))
  Declaration(Class(:S))
  Declaration(DataProperty(:p))
  Declaration(DataProperty(:q))
  Declaration(DataProperty(:r))
  Declaration(DataProperty(:s))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
";

fn wrap(body: &str) -> String {
    format!("{HDR}{body}\n)\n")
}

fn is_top_or_bot(s: &str) -> bool {
    OWL_THING_NAMES.contains(&s) || OWL_NOTHING_NAMES.contains(&s)
}

fn km_binary() -> String {
    std::env::var("KM_TEST_BIN").unwrap_or_else(|_| env!("CARGO_BIN_EXE_km").to_string())
}

fn run_km(name: &str, ofn: &str, extra_args: &[&str], extra_env: &[(&str, &str)]) -> Output {
    let dir = std::env::temp_dir().join(format!("km-rel211-a77-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("create test temp dir");
    let path = dir.join(format!("{name}.ofn"));
    std::fs::write(&path, ofn).expect("write test ontology");

    let bin = km_binary();
    let mut cmd = Command::new(&bin);
    for (key, _) in std::env::vars() {
        if key.starts_with("KM_") {
            cmd.env_remove(&key);
        }
    }
    cmd.arg("classify")
        .args(extra_args)
        .arg(&path)
        .env("KM_THREADS", "1")
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    if !extra_args.contains(&"--realize") {
        cmd.env("KM_JSON_GRAPH_EDGES", "1");
    }
    for &(k, v) in extra_env {
        cmd.env(k, v);
    }

    let mut child = cmd.spawn().expect("spawn km classify");
    let deadline = Instant::now() + Duration::from_secs(30);
    loop {
        match child.try_wait().expect("poll km classify") {
            Some(_) => break,
            None if Instant::now() >= deadline => {
                let _ = child.kill();
                let _ = child.wait();
                panic!("km classify on `{name}` exceeded 30s");
            }
            None => std::thread::sleep(Duration::from_millis(20)),
        }
    }
    let out = child.wait_with_output().expect("collect km output");
    let _ = std::fs::remove_file(&path);
    out
}

fn parse_ans(out: &Output, name: &str) -> (bool, BTreeSet<String>, BTreeSet<(String, String)>) {
    assert!(
        out.status.success(),
        "{name} failed (status={:?}):\n{}",
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
    let v: serde_json::Value = serde_json::from_slice(&out.stdout).expect("parse JSON");
    assert_eq!(v["dropped"].as_u64().unwrap_or(0), 0, "{name} dropped axioms");
    let consistent = v["consistent"].as_bool().expect("consistent bool");
    if !consistent {
        return (false, BTreeSet::new(), BTreeSet::new());
    }
    let unsat: BTreeSet<String> = v["unsatisfiable"]
        .as_array()
        .expect("unsatisfiable array")
        .iter()
        .filter_map(|x| x.as_str())
        .filter(|&c| !is_top_or_bot(c))
        .map(String::from)
        .collect();
    let mut adj: HashMap<String, Vec<String>> = HashMap::new();
    let mut nodes: HashSet<String> = HashSet::new();
    for pair in v["subsumptions"].as_array().expect("subsumptions array") {
        let a = pair[0].as_str().expect("sub");
        let b = pair[1].as_str().expect("sup");
        if a == b || is_top_or_bot(a) || is_top_or_bot(b) || unsat.contains(a) || unsat.contains(b)
        {
            continue;
        }
        adj.entry(a.to_string()).or_default().push(b.to_string());
        nodes.insert(a.to_string());
        nodes.insert(b.to_string());
    }
    let mut closed = BTreeSet::new();
    for start in &nodes {
        let mut seen = HashSet::new();
        let mut stack = vec![start.as_str()];
        seen.insert(start.as_str());
        while let Some(cur) = stack.pop() {
            if let Some(nexts) = adj.get(cur) {
                for nxt in nexts {
                    if seen.insert(nxt.as_str()) {
                        stack.push(nxt.as_str());
                    }
                }
            }
        }
        seen.remove(start.as_str());
        for sup in seen {
            closed.insert((start.clone(), sup.to_string()));
        }
    }
    (true, unsat, closed)
}

fn check_routes_exact(
    tag: &str,
    ofn: &str,
    routes: &[&str],
    expect: impl Fn(&str, bool, &BTreeSet<String>, &BTreeSet<(String, String)>),
) {
    for &mode in &["strict", "lenient"] {
        let args: &[&str] = if mode == "strict" {
            &[]
        } else {
            &["--lenient", "--unknown-datatypes=free"]
        };
        for &route in routes {
            let label = format!("{tag}_{mode}_{route}");
            let out = run_km(&label, ofn, args, &[("KM_ROUTE", route)]);
            let (cons, unsat, subs) = parse_ans(&out, &label);
            expect(&label, cons, &unsat, &subs);
        }
    }
}

fn oneof_ints(lo: i64, hi: i64, dt: &str) -> String {
    let lits: Vec<String> = (lo..=hi).map(|i| format!("\"{i}\"^^{dt}")).collect();
    format!("DataOneOf({})", lits.join(" "))
}

// ---------------------------------------------------------------------------
// Defect 1: Exclusive bounds on integral datatypes in range_subsumed/disjoint
// ---------------------------------------------------------------------------

#[test]
fn defect1_witness_f2_01_decimal_overlaps_0468_and_w2_int_excl_equiv_d() {
    let w1 = wrap(
        r#"
  DataPropertyRange(:p xsd:nonNegativeInteger)
  SubClassOf(:A DataMinCardinality(1 :p DatatypeRestriction(xsd:short xsd:minInclusive "6"^^xsd:short xsd:maxInclusive "17"^^xsd:short)))
  SubClassOf(:B DataMinCardinality(1 :p DatatypeRestriction(xsd:short xsd:minExclusive "5"^^xsd:short xsd:maxInclusive "16"^^xsd:short)))
  SubClassOf(:C ObjectIntersectionOf(:A :B))
  EquivalentClasses(:D DataSomeValuesFrom(:p DatatypeRestriction(xsd:short xsd:minInclusive "6"^^xsd:short xsd:maxInclusive "17"^^xsd:short)))
"#,
    );
    let routes = &["auto", "ht_bridge", "cb_plain1", "nominals"];
    check_routes_exact("w1_0468", &w1, routes, |label, cons, unsat, subs| {
        assert!(cons && unsat.is_empty(), "{label}: cons={cons} unsat={unsat:?}");
        assert!(
            subs.contains(&(":B".to_string(), ":D".to_string())),
            "{label}: missing :B <= :D, subs={subs:?}"
        );
        assert!(
            subs.contains(&(":A".to_string(), ":D".to_string())),
            "{label}: missing :A <= :D, subs={subs:?}"
        );
        assert!(
            !subs.contains(&(":D".to_string(), ":B".to_string())),
            "{label}: unsound :D <= :B (17 witness)"
        );
    });

    let w2 = wrap(
        r#"
  DataPropertyRange(:p DatatypeRestriction(xsd:integer xsd:minInclusive "0"^^xsd:integer xsd:maxInclusive "30"^^xsd:integer))
  SubClassOf(:B DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minExclusive "5"^^xsd:integer xsd:maxInclusive "16"^^xsd:integer)))
  EquivalentClasses(:D DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive "6"^^xsd:integer xsd:maxInclusive "17"^^xsd:integer)))
"#,
    );
    check_routes_exact("w2_int_excl", &w2, routes, |label, cons, unsat, subs| {
        assert!(cons && unsat.is_empty(), "{label}: cons={cons} unsat={unsat:?}");
        assert!(
            subs.contains(&(":B".to_string(), ":D".to_string())),
            "{label}: missing :B <= :D, subs={subs:?}"
        );
    });
}

#[test]
fn defect1_siblings_all_integral_types_both_exclusive_bounds_and_named_targets() {
    // 1. Exclusive on BOTH sides: integer(5, 17) ≡ integer[6, 16] => :A ≡ :B.
    let both_excl = wrap(
        r#"
  EquivalentClasses(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minExclusive "5"^^xsd:integer xsd:maxExclusive "17"^^xsd:integer)))
  EquivalentClasses(:B DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive "6"^^xsd:integer xsd:maxInclusive "16"^^xsd:integer)))
"#,
    );
    check_routes_exact("int_both_excl", &both_excl, &["auto", "ht_bridge", "cb_plain1"], |label, cons, unsat, subs| {
        assert!(cons && unsat.is_empty(), "{label}");
        assert!(subs.contains(&(":A".to_string(), ":B".to_string())), "{label}: missing :A <= :B");
        assert!(subs.contains(&(":B".to_string(), ":A".to_string())), "{label}: missing :B <= :A");
    });

    // 2. Exclusive bounds matching every XSD named integral subtype boundary.
    let named_cases: &[(&str, &str, &str)] = &[
        ("nonneg", "xsd:nonNegativeInteger", r#"DatatypeRestriction(xsd:integer xsd:minExclusive "-1"^^xsd:integer)"#),
        ("pos", "xsd:positiveInteger", r#"DatatypeRestriction(xsd:integer xsd:minExclusive "0"^^xsd:integer)"#),
        ("nonpos", "xsd:nonPositiveInteger", r#"DatatypeRestriction(xsd:integer xsd:maxExclusive "1"^^xsd:integer)"#),
        ("neg", "xsd:negativeInteger", r#"DatatypeRestriction(xsd:integer xsd:maxExclusive "0"^^xsd:integer)"#),
        ("byte", "xsd:byte", r#"DatatypeRestriction(xsd:integer xsd:minExclusive "-129"^^xsd:integer xsd:maxExclusive "128"^^xsd:integer)"#),
        ("ubyte", "xsd:unsignedByte", r#"DatatypeRestriction(xsd:integer xsd:minExclusive "-1"^^xsd:integer xsd:maxExclusive "256"^^xsd:integer)"#),
        ("short", "xsd:short", r#"DatatypeRestriction(xsd:integer xsd:minExclusive "-32769"^^xsd:integer xsd:maxExclusive "32768"^^xsd:integer)"#),
        ("ushort", "xsd:unsignedShort", r#"DatatypeRestriction(xsd:integer xsd:minExclusive "-1"^^xsd:integer xsd:maxExclusive "65536"^^xsd:integer)"#),
        ("int", "xsd:int", r#"DatatypeRestriction(xsd:integer xsd:minExclusive "-2147483649"^^xsd:integer xsd:maxExclusive "2147483648"^^xsd:integer)"#),
        ("uint", "xsd:unsignedInt", r#"DatatypeRestriction(xsd:integer xsd:minExclusive "-1"^^xsd:integer xsd:maxExclusive "4294967296"^^xsd:integer)"#),
        ("long", "xsd:long", r#"DatatypeRestriction(xsd:integer xsd:minExclusive "-9223372036854775809"^^xsd:integer xsd:maxExclusive "9223372036854775808"^^xsd:integer)"#),
        ("ulong", "xsd:unsignedLong", r#"DatatypeRestriction(xsd:integer xsd:minExclusive "-1"^^xsd:integer xsd:maxExclusive "18446744073709551616"^^xsd:integer)"#),
    ];
    for &(tag, named_dt, excl_expr) in named_cases {
        let ofn = wrap(&format!(
            r#"
  DataPropertyRange(:p xsd:integer)
  EquivalentClasses(:A DataSomeValuesFrom(:p {excl_expr}))
  EquivalentClasses(:B DataSomeValuesFrom(:p {named_dt}))
"#
        ));
        check_routes_exact(&format!("named_{tag}"), &ofn, &["auto", "ht_bridge", "cb_plain1"], |label, cons, unsat, subs| {
            assert!(cons && unsat.is_empty(), "{label}");
            assert!(subs.contains(&(":A".to_string(), ":B".to_string())), "{label}: missing :A <= :B");
            assert!(subs.contains(&(":B".to_string(), ":A".to_string())), "{label}: missing :B <= :A");
        });
    }

    // 3. Fractional and decimal-typed bounds on integral types:
    //    (a) Valid OWL 2 DL: xsd:decimal value in integer value space (5.0, 17.0) on xsd:integer.
    let dec_int_valid = wrap(
        r#"
  EquivalentClasses(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minExclusive "5.0"^^xsd:decimal xsd:maxExclusive "17.0"^^xsd:decimal)))
  EquivalentClasses(:B DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive "6"^^xsd:integer xsd:maxInclusive "16"^^xsd:integer)))
"#,
    );
    check_routes_exact("dec_int_valid", &dec_int_valid, &["auto", "ht_bridge", "cb_plain1"], |label, cons, unsat, subs| {
        assert!(cons && unsat.is_empty(), "{label}");
        assert!(subs.contains(&(":A".to_string(), ":B".to_string())), "{label}");
        assert!(subs.contains(&(":B".to_string(), ":A".to_string())), "{label}");
    });

    //    (b) Valid OWL 2 DL: DataIntersectionOf(xsd:integer decimal[5.5, 16.5]) ≡ integer[6, 16].
    let frac_inter = wrap(
        r#"
  EquivalentClasses(:A DataSomeValuesFrom(:p DataIntersectionOf(xsd:integer DatatypeRestriction(xsd:decimal xsd:minInclusive "5.5"^^xsd:decimal xsd:maxInclusive "16.5"^^xsd:decimal))))
  EquivalentClasses(:B DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive "6"^^xsd:integer xsd:maxInclusive "16"^^xsd:integer)))
"#,
    );
    check_routes_exact("frac_inter", &frac_inter, &["auto", "cb_plain1"], |label, cons, unsat, subs| {
        assert!(cons && unsat.is_empty(), "{label}");
        assert!(subs.contains(&(":A".to_string(), ":B".to_string())), "{label}");
        assert!(subs.contains(&(":B".to_string(), ":A".to_string())), "{label}");
    });

    //    (c) Out-of-value-space fractional facet directly on xsd:integer: strict rejects (rc=2).
    let frac_int = wrap(
        r#"
  EquivalentClasses(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive "5.5"^^xsd:decimal xsd:maxInclusive "16.5"^^xsd:decimal)))
  EquivalentClasses(:B DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive "6"^^xsd:integer xsd:maxInclusive "16"^^xsd:integer)))
"#,
    );
    let strict_out = run_km("frac_int_strict", &frac_int, &[], &[("KM_ROUTE", "auto")]);
    assert_eq!(strict_out.status.code(), Some(2), "strict must reject 5.5 on xsd:integer");

    // 4. i32::MIN boundary precision: integer(-2147483650, 2147483648) = [-2147483649, 2147483647]
    //    strictly contains xsd:int = [-2147483648, 2147483647] via witness -2147483649.
    let int32_min_edge = wrap(
        r#"
  EquivalentClasses(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minExclusive "-2147483650"^^xsd:integer xsd:maxExclusive "2147483648"^^xsd:integer)))
  EquivalentClasses(:B DataSomeValuesFrom(:p xsd:int))
  SubClassOf(:C DataAllValuesFrom(:p DataComplementOf(xsd:int)))
  SubClassOf(:D ObjectIntersectionOf(:A :C))
"#,
    );
    check_routes_exact("int32_min_edge", &int32_min_edge, &["auto", "cb_plain1"], |label, cons, unsat, subs| {
        assert!(cons, "{label}");
        assert!(subs.contains(&(":B".to_string(), ":A".to_string())), "{label}: missing :B <= :A");
        assert!(!subs.contains(&(":A".to_string(), ":B".to_string())), "{label}: unsound :A <= :B (-2147483649 witness)");
        assert!(!unsat.contains(":D"), "{label}: unsound :D unsat (-2147483649 witness)");
    });
}

#[test]
fn defect1_siblings_disjoint_exclusive_integers_empty_gaps_and_dense_soundness() {
    // Disjoint exclusive integer ranges of size 20 (> 8, no enumerated cover):
    // (5, 26) = [6, 25] vs (25, 46) = [26, 45] => :A unsat!
    let disj_excl = wrap(
        r#"
  DataPropertyRange(:p DatatypeRestriction(xsd:integer xsd:minExclusive "25"^^xsd:integer xsd:maxExclusive "46"^^xsd:integer))
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minExclusive "5"^^xsd:integer xsd:maxExclusive "26"^^xsd:integer)))
"#,
    );
    check_routes_exact("disj_excl", &disj_excl, &["auto", "ht_bridge", "cb_plain1"], |label, cons, unsat, _| {
        assert!(cons && unsat.contains(":A"), "{label}: expected :A unsat, got {unsat:?}");
    });

    // Empty exclusive integer gap (5, 6) => :A unsat; empty short (32767, 40000] => :B unsat.
    let empty_gaps = wrap(
        r#"
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minExclusive "5"^^xsd:integer xsd:maxExclusive "6"^^xsd:integer)))
  SubClassOf(:B DataSomeValuesFrom(:p DatatypeRestriction(xsd:short xsd:minExclusive "32767"^^xsd:short)))
"#,
    );
    check_routes_exact("empty_gaps", &empty_gaps, &["auto", "cb_plain1"], |label, cons, unsat, _| {
        assert!(cons && unsat.contains(":A") && unsat.contains(":B"), "{label}: got {unsat:?}");
    });

    // Soundness guard: dense decimal(5, 16] is NOT subsumed by decimal[6, 17] (5.5 witness),
    // while dense decimal(5, 6) IS disjoint from xsd:integer (:C unsat).
    let dense = wrap(
        r#"
  SubClassOf(:B DataSomeValuesFrom(:p DatatypeRestriction(xsd:decimal xsd:minExclusive "5"^^xsd:decimal xsd:maxInclusive "16"^^xsd:decimal)))
  EquivalentClasses(:D DataSomeValuesFrom(:p DatatypeRestriction(xsd:decimal xsd:minInclusive "6"^^xsd:decimal xsd:maxInclusive "17"^^xsd:decimal)))
  DataPropertyRange(:q xsd:integer)
  SubClassOf(:C DataSomeValuesFrom(:q DatatypeRestriction(xsd:decimal xsd:minExclusive "5"^^xsd:decimal xsd:maxExclusive "6"^^xsd:decimal)))
"#,
    );
    check_routes_exact("dense_guard", &dense, &["auto", "cb_plain1"], |label, cons, unsat, subs| {
        assert!(cons, "{label}");
        assert!(!subs.contains(&(":B".to_string(), ":D".to_string())), "{label}: UNSOUND decimal tightening!");
        assert!(unsat.contains(":C"), "{label}: decimal(5,6) ∩ integer = ∅ must make :C unsat");
        assert!(!unsat.contains(":B") && !unsat.contains(":D"), "{label}");
    });
}

// ---------------------------------------------------------------------------
// Defect 2: exhaustible_ranges with DataOneOf, Boolean wrappers & integral cells
// ---------------------------------------------------------------------------

#[test]
fn defect2_witnesses_f2_surg_19_and_f2_surg_20() {
    let s19 = wrap(&format!(
        r#"
  DataPropertyRange(:p DatatypeRestriction(xsd:integer xsd:minInclusive "1"^^xsd:integer xsd:maxInclusive "9"^^xsd:integer))
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive "1"^^xsd:integer xsd:maxInclusive "9"^^xsd:integer)))
  SubClassOf(:A ObjectComplementOf(DataSomeValuesFrom(:p {})))
"#,
        oneof_ints(1, 9, "xsd:integer")
    ));
    let routes = &["auto", "ht_bridge", "cb_plain1", "nominals"];
    check_routes_exact("s19", &s19, routes, |label, cons, unsat, _| {
        assert!(cons && unsat.contains(":A"), "{label}: expected :A unsat, got {unsat:?}");
    });

    let s20 = wrap(&format!(
        r#"
  DataPropertyRange(:p DatatypeRestriction(xsd:integer xsd:minInclusive "1"^^xsd:integer xsd:maxInclusive "9"^^xsd:integer))
  SubClassOf(:A DataMinCardinality(2 :p DatatypeRestriction(xsd:integer xsd:minInclusive "1"^^xsd:integer xsd:maxInclusive "9"^^xsd:integer)))
  SubClassOf(:A DataMaxCardinality(0 :p {}))
"#,
        oneof_ints(1, 8, "xsd:integer")
    ));
    check_routes_exact("s20", &s20, routes, |label, cons, unsat, _| {
        assert!(cons && unsat.contains(":A"), "{label}: expected :A unsat, got {unsat:?}");
    });

    // Control: leaving 2 values ({8, 9}) with DataMinCardinality(2) must stay SATISFIABLE!
    let s20_sat = wrap(&format!(
        r#"
  DataPropertyRange(:p DatatypeRestriction(xsd:integer xsd:minInclusive "1"^^xsd:integer xsd:maxInclusive "9"^^xsd:integer))
  SubClassOf(:A DataMinCardinality(2 :p DatatypeRestriction(xsd:integer xsd:minInclusive "1"^^xsd:integer xsd:maxInclusive "9"^^xsd:integer)))
  SubClassOf(:A DataMaxCardinality(0 :p {}))
"#,
        oneof_ints(1, 7, "xsd:integer")
    ));
    check_routes_exact("s20_sat", &s20_sat, routes, |label, cons, unsat, _| {
        assert!(cons && !unsat.contains(":A"), "{label}: :A must stay satisfiable, got {unsat:?}");
    });
}

#[test]
fn defect2_siblings_oneof_in_boolean_wrappers_mixed_hasvalue_and_aliases() {
    // 1. DataAllValuesFrom(:p DataComplementOf(DataOneOf(1..10))) exhausting integer[1, 10].
    let comp = wrap(&format!(
        r#"
  DataPropertyRange(:p DatatypeRestriction(xsd:integer xsd:minInclusive "1"^^xsd:integer xsd:maxInclusive "10"^^xsd:integer))
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive "1"^^xsd:integer xsd:maxInclusive "10"^^xsd:integer)))
  SubClassOf(:A DataAllValuesFrom(:p DataComplementOf({})))
"#,
        oneof_ints(1, 10, "xsd:integer")
    ));
    check_routes_exact("oneof_comp", &comp, &["auto", "cb_plain1"], |label, cons, unsat, _| {
        assert!(cons && unsat.contains(":A"), "{label}: got {unsat:?}");
    });

    // 2. DataOneOf split across a DataUnionOf(DataOneOf(1..5), DataOneOf(6..9)) and two separate axioms.
    let union = wrap(&format!(
        r#"
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive "1"^^xsd:integer xsd:maxInclusive "9"^^xsd:integer)))
  SubClassOf(:A ObjectComplementOf(DataSomeValuesFrom(:p DataUnionOf({} {}))))
"#,
        oneof_ints(1, 5, "xsd:integer"),
        oneof_ints(6, 9, "xsd:integer")
    ));
    check_routes_exact("oneof_union", &union, &["auto", "cb_plain1"], |label, cons, unsat, _| {
        assert!(cons && unsat.contains(":A"), "{label}: got {unsat:?}");
    });

    let split_two = wrap(&format!(
        r#"
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive "1"^^xsd:integer xsd:maxInclusive "9"^^xsd:integer)))
  SubClassOf(:A ObjectComplementOf(DataSomeValuesFrom(:p {})))
  SubClassOf(:A ObjectComplementOf(DataSomeValuesFrom(:p {})))
"#,
        oneof_ints(1, 5, "xsd:integer"),
        oneof_ints(6, 9, "xsd:integer")
    ));
    check_routes_exact("oneof_split_two", &split_two, &["auto", "cb_plain1"], |label, cons, unsat, _| {
        assert!(cons && unsat.contains(":A"), "{label}: got {unsat:?}");
    });

    // 3. DataOneOf inside DataIntersectionOf(xsd:nonNegativeInteger DataOneOf(0..9)).
    let inter = wrap(&format!(
        r#"
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive "1"^^xsd:integer xsd:maxInclusive "9"^^xsd:integer)))
  SubClassOf(:A ObjectComplementOf(DataSomeValuesFrom(:p DataIntersectionOf(xsd:nonNegativeInteger {}))))
"#,
        oneof_ints(0, 9, "xsd:integer")
    ));
    check_routes_exact("oneof_inter", &inter, &["auto", "cb_plain1"], |label, cons, unsat, _| {
        assert!(cons && unsat.contains(":A"), "{label}: got {unsat:?}");
    });

    // 4. Mix of DataHasValue (1..3) + DataOneOf (4..9) + cross-datatype lexical aliases.
    let mixed = wrap(
        r#"
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:short xsd:minExclusive "0"^^xsd:short xsd:maxExclusive "10"^^xsd:short)))
  SubClassOf(:A ObjectComplementOf(DataHasValue(:p "1"^^xsd:byte)))
  SubClassOf(:A ObjectComplementOf(DataHasValue(:p "2.0"^^xsd:decimal)))
  SubClassOf(:A ObjectComplementOf(DataHasValue(:p "03"^^xsd:unsignedByte)))
  SubClassOf(:A ObjectComplementOf(DataSomeValuesFrom(:p DataOneOf("4"^^xsd:int "5"^^xsd:long "6"^^xsd:unsignedShort "7"^^xsd:unsignedInt "8"^^xsd:unsignedLong "9"^^xsd:positiveInteger))))
"#,
    );
    check_routes_exact("oneof_mixed_hv", &mixed, &["auto", "cb_plain1"], |label, cons, unsat, _| {
        assert!(cons && unsat.contains(":A"), "{label}: got {unsat:?}");
    });
}

#[test]
fn defect2_siblings_integral_cell_exhaustion_dense_cells_strings_floats_and_fail_closed() {
    // 1. Integral cell [91, 100] (size 10) from [1, 100] \ [1, 90] exhausted by DataOneOf(91..100).
    let cell_oneof = wrap(&format!(
        r#"
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive "1"^^xsd:integer xsd:maxInclusive "100"^^xsd:integer)))
  SubClassOf(:A ObjectComplementOf(DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive "1"^^xsd:integer xsd:maxInclusive "90"^^xsd:integer))))
  SubClassOf(:A ObjectComplementOf(DataSomeValuesFrom(:p {})))
"#,
        oneof_ints(91, 100, "xsd:integer")
    ));
    check_routes_exact("cell_oneof", &cell_oneof, &["auto", "cb_plain1"], |label, cons, unsat, _| {
        assert!(cons && unsat.contains(":A"), "{label}: got {unsat:?}");
    });

    // 2. Integral cell [91, 100] exhausted purely by 10 DataHasValue exclusions!
    let mut cell_hv_body = String::from(
        r#"
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive "1"^^xsd:integer xsd:maxInclusive "100"^^xsd:integer)))
  SubClassOf(:A ObjectComplementOf(DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive "1"^^xsd:integer xsd:maxInclusive "90"^^xsd:integer))))
"#,
    );
    for i in 91..=100 {
        cell_hv_body.push_str(&format!("  SubClassOf(:A ObjectComplementOf(DataHasValue(:p \"{i}\"^^xsd:integer)))\n"));
    }
    check_routes_exact("cell_hv", &wrap(&cell_hv_body), &["auto", "cb_plain1"], |label, cons, unsat, _| {
        assert!(cons && unsat.contains(":A"), "{label}: got {unsat:?}");
    });

    // 3. Unbounded source ranges (nonNegativeInteger \ [10, ∞)) producing finite cell [0, 9]
    //    exhausted by DataOneOf(0..9).
    let unb_cell = wrap(&format!(
        r#"
  SubClassOf(:A DataSomeValuesFrom(:p xsd:nonNegativeInteger))
  SubClassOf(:A ObjectComplementOf(DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive "10"^^xsd:integer))))
  SubClassOf(:A ObjectComplementOf(DataSomeValuesFrom(:p {})))
"#,
        oneof_ints(0, 9, "xsd:integer")
    ));
    check_routes_exact("unb_cell", &unb_cell, &["auto", "cb_plain1"], |label, cons, unsat, _| {
        assert!(cons && unsat.contains(":A"), "{label}: got {unsat:?}");
    });

    // 4. Mixed integer + decimal[1, 11] (decimal_cells creates integer cell [2, 10] of size 9)
    //    exhausted by DataOneOf(1..11).
    let mixed_dec = wrap(&format!(
        r#"
  DataPropertyRange(:p xsd:integer)
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:decimal xsd:minInclusive "1"^^xsd:decimal xsd:maxInclusive "11"^^xsd:decimal)))
  SubClassOf(:A ObjectComplementOf(DataSomeValuesFrom(:p {})))
"#,
        oneof_ints(1, 11, "xsd:integer")
    ));
    check_routes_exact("mixed_dec", &mixed_dec, &["auto", "cb_plain1"], |label, cons, unsat, _| {
        assert!(cons && unsat.contains(":A"), "{label}: got {unsat:?}");
    });

    // 5. Finite xsd:string pattern "[a-i]" (size 9) exhausted by DataOneOf("a".."i").
    let str_pat = wrap(
        r#"
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:string xsd:pattern "[a-i]")))
  SubClassOf(:A ObjectComplementOf(DataSomeValuesFrom(:p DataOneOf("a"^^xsd:string "b"^^xsd:string "c"^^xsd:string "d"^^xsd:string "e"^^xsd:string "f"^^xsd:string "g"^^xsd:string "h"^^xsd:string "i"^^xsd:string))))
"#,
    );
    check_routes_exact("str_pat9", &str_pat, &["auto", "cb_plain1"], |label, cons, unsat, _| {
        assert!(cons && unsat.contains(":A"), "{label}: got {unsat:?}");
    });

    // 6. Finite xsd:float 9-ULP interval [1.0f, next^8(1.0f)] exhausted by DataOneOf of all 9 values.
    let f_lits: Vec<String> = (0u32..9)
        .map(|k| format!("\"{:e}\"^^xsd:float", f32::from_bits(1.0f32.to_bits() + k)))
        .collect();
    let f_lo = &f_lits[0];
    let f_hi = &f_lits[8];
    let flt_oneof = wrap(&format!(
        r#"
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive {f_lo} xsd:maxInclusive {f_hi})))
  SubClassOf(:A ObjectComplementOf(DataSomeValuesFrom(:p DataOneOf({}))))
"#,
        f_lits.join(" ")
    ));
    check_routes_exact("flt_9ulp", &flt_oneof, &["auto", "cb_plain1"], |label, cons, unsat, _| {
        assert!(cons && unsat.contains(":A"), "{label}: got {unsat:?}");
    });

    // 7. Fail-closed check: overlapping integral ranges whose endpoints overflow exact i128
    //    cell arithmetic (10^39) MUST NOT return an incomplete rc=0; must decline (rc=3).
    let fail_closed_overflow = wrap(
        r#"
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive "1000000000000000000000000000000000000000"^^xsd:integer xsd:maxInclusive "1000000000000000000000000000000000000005"^^xsd:integer)))
  SubClassOf(:A ObjectComplementOf(DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive "1000000000000000000000000000000000000000"^^xsd:integer xsd:maxInclusive "1000000000000000000000000000000000000003"^^xsd:integer))))
  SubClassOf(:A ObjectComplementOf(DataSomeValuesFrom(:p DataOneOf("1000000000000000000000000000000000000004"^^xsd:integer "1000000000000000000000000000000000000005"^^xsd:integer))))
"#,
    );
    for &mode in &["strict", "lenient"] {
        let args: &[&str] = if mode == "strict" {
            &[]
        } else {
            &["--lenient", "--unknown-datatypes=free"]
        };
        let out = run_km(&format!("fail_closed_overflow_{mode}"), &fail_closed_overflow, args, &[("KM_ROUTE", "auto")]);
        assert_eq!(
            out.status.code(),
            Some(3),
            "i128-overflow overlapping integral cells ({mode}) must fail closed (rc=3), got {:?}\nstdout:\n{}\nstderr:\n{}",
            out.status,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }

    // 8. Fail-closed check: > MAX_INTEGRAL_CELLS (512) non-laminar overlapping integral ranges
    //    on one property must fail closed (rc=3) instead of silently dropping cell relations.
    let mut many_cells = String::from(
        "  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive \"0\"^^xsd:integer xsd:maxInclusive \"600\"^^xsd:integer)))\n",
    );
    for i in 0..270 {
        let lo = i * 2;
        let hi = lo + 2;
        many_cells.push_str(&format!(
            "  SubClassOf(:B DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive \"{lo}\"^^xsd:integer xsd:maxInclusive \"{hi}\"^^xsd:integer)))\n"
        ));
    }
    let many_cells_ofn = wrap(&many_cells);
    for &mode in &["strict", "lenient"] {
        let args: &[&str] = if mode == "strict" {
            &[]
        } else {
            &["--lenient", "--unknown-datatypes=free"]
        };
        let out = run_km(&format!("fail_closed_cells_{mode}"), &many_cells_ofn, args, &[("KM_ROUTE", "auto")]);
        assert_eq!(
            out.status.code(),
            Some(3),
            "non-laminar >512 integral cells ({mode}) must fail closed (rc=3), got {:?}\nstdout:\n{}\nstderr:\n{}",
            out.status,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

fn parse_types(out: &Output, name: &str) -> (bool, BTreeSet<(String, String)>) {
    assert!(
        out.status.success(),
        "{name} failed (status={:?}):\n{}",
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
    let v: serde_json::Value = serde_json::from_slice(&out.stdout).expect("parse JSON");
    assert_eq!(v["dropped"].as_u64().unwrap_or(0), 0, "{name} dropped axioms");
    let consistent = v["consistent"].as_bool().expect("consistent bool");
    if !consistent {
        return (false, BTreeSet::new());
    }
    let mut types = BTreeSet::new();
    if let Some(arr) = v["types"].as_array() {
        for pair in arr {
            if let (Some(ind), Some(cls)) = (pair[0].as_str(), pair[1].as_str()) {
                if !is_top_or_bot(cls) {
                    types.insert((ind.to_string(), cls.to_string()));
                }
            }
        }
    }
    (true, types)
}

#[test]
fn i128_min_and_neg_max_cut_exact_and_fail_closed() {
    // 1. Cut at -i128::MAX synthesizes (-inf, i128::MIN], which now parses cleanly and
    //    produces exact OWL 2 answers across auto, ht_bridge, cb_plain1, nominals, and --realize.
    let m: i128 = -i128::MAX;
    let m10 = m + 10;
    let m20 = m + 20;

    let neg_max_incons = wrap(&format!(
        r#"
  ClassAssertion(:A :a)
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:maxInclusive "{m20}"^^xsd:integer)))
  SubClassOf(:A ObjectComplementOf(DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive "{m}"^^xsd:integer xsd:maxInclusive "{m20}"^^xsd:integer))))
  SubClassOf(:A ObjectComplementOf(DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:maxInclusive "{m10}"^^xsd:integer))))
"#
    ));
    for &(label, args, route) in &[
        ("neg_max_incons_strict", &[][..], "auto"),
        ("neg_max_incons_lenient", &["--lenient", "--unknown-datatypes=free"][..], "auto"),
        ("neg_max_incons_realize", &["--realize"][..], "auto"),
        ("neg_max_incons_nom", &[][..], "nominals"),
    ] {
        let out = run_km(label, &neg_max_incons, args, &[("KM_ROUTE", route)]);
        let (cons, _, _) = parse_ans(&out, label);
        assert!(!cons, "{label}: expected inconsistent");
    }

    let neg_max_unsat = wrap(&format!(
        r#"
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:maxInclusive "{m20}"^^xsd:integer)))
  SubClassOf(:A ObjectComplementOf(DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive "{m}"^^xsd:integer xsd:maxInclusive "{m20}"^^xsd:integer))))
  SubClassOf(:A ObjectComplementOf(DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:maxInclusive "{m10}"^^xsd:integer))))
"#
    ));
    check_routes_exact(
        "neg_max_unsat",
        &neg_max_unsat,
        &["auto", "ht_bridge", "cb_plain1", "nominals"],
        |label, cons, unsat, _| {
            assert!(cons && unsat.contains(":A"), "{label}: expected :A unsat, got {unsat:?}");
        },
    );

    let neg_max_sub = wrap(&format!(
        r#"
  ClassAssertion(:A :a)
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:maxInclusive "{m20}"^^xsd:integer)))
  SubClassOf(:A ObjectComplementOf(DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive "{m}"^^xsd:integer xsd:maxInclusive "{m20}"^^xsd:integer))))
  EquivalentClasses(:D DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:maxInclusive "{m10}"^^xsd:integer)))
"#
    ));
    let cls = run_km("neg_max_sub_cls", &neg_max_sub, &[], &[("KM_ROUTE", "auto")]);
    let (cons, unsat, subs) = parse_ans(&cls, "neg_max_sub_cls");
    assert!(cons && unsat.is_empty() && subs.contains(&(":A".into(), ":D".into())));
    let real = run_km("neg_max_sub_real", &neg_max_sub, &["--realize"], &[("KM_ROUTE", "auto")]);
    let (rcons, types) = parse_types(&real, "neg_max_sub_real");
    assert!(rcons && types.contains(&(":a".into(), ":D".into())));

    // Mixed decimal + integer at -i128::MAX (exercises `vocabulary::decimal_cells` creating `<= i128::MIN`):
    // y in integer, y <= m20, y not in decimal[m, m20] => y <= i128::MIN <= m10, contradicting not (y <= m10).
    let neg_max_dec = wrap(&format!(
        r#"
  DataPropertyRange(:p xsd:integer)
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:decimal xsd:maxInclusive "{m20}"^^xsd:decimal)))
  SubClassOf(:A ObjectComplementOf(DataSomeValuesFrom(:p DatatypeRestriction(xsd:decimal xsd:minInclusive "{m}"^^xsd:decimal xsd:maxInclusive "{m20}"^^xsd:decimal))))
  SubClassOf(:A ObjectComplementOf(DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:maxInclusive "{m10}"^^xsd:integer))))
"#
    ));
    check_routes_exact(
        "neg_max_dec",
        &neg_max_dec,
        &["auto", "ht_bridge", "cb_plain1"],
        |label, cons, unsat, _| {
            assert!(cons && unsat.contains(":A"), "{label}: expected :A unsat, got {unsat:?}");
        },
    );

    // `simplify.rs` difference `integer \ [-i128::MAX, inf)` folds cleanly to `<= i128::MIN` <= m10 -> :A unsat.
    let neg_max_simp = wrap(&format!(
        r#"
  SubClassOf(:A DataSomeValuesFrom(:p DataIntersectionOf(xsd:integer DataComplementOf(DatatypeRestriction(xsd:integer xsd:minInclusive "{m}"^^xsd:integer)))))
  SubClassOf(:A ObjectComplementOf(DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:maxInclusive "{m10}"^^xsd:integer))))
"#
    ));
    check_routes_exact(
        "neg_max_simp",
        &neg_max_simp,
        &["auto", "ht_bridge", "cb_plain1"],
        |label, cons, unsat, _| {
            assert!(cons && unsat.contains(":A"), "{label}: expected :A unsat, got {unsat:?}");
        },
    );
}

#[test]
fn real_integral_and_decimal_cell_overflow_paths_fail_closed() {
    // Exercises ALL exact-arithmetic overflow paths where every source literal parses
    // cleanly in `parse_decimal` (so `vocabulary.undecided` does not short-circuit first):
    // 1. `integral_cell_covers_checked` Block 1 (`integral_interval` None): minExclusive +i128::MAX
    // 2. `integral_cell_covers_checked` Block 2 (`hi.checked_add(1)` None): maxInclusive +i128::MAX
    // 3. `integral_cell_covers_checked` Block 1 (`integral_interval` None): maxExclusive i128::MIN
    // 4. `integral_cell_covers_checked` Block 3 (`cut.checked_sub(1)` None): minInclusive i128::MIN
    // 5. `vocabulary::decimal_cells` overflow at i128::MIN and +i128::MAX
    let max_v: i128 = i128::MAX;
    let max_m10 = max_v - 10;
    let max_m15 = max_v - 15;
    let max_m20 = max_v - 20;
    let min_v: i128 = i128::MIN;
    let min_p10 = min_v + 10;
    let min_p20 = min_v + 20;

    let cases: Vec<(&str, String)> = vec![
        (
            "ovf_pos_blk1",
            wrap(&format!(
                r#"
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive "{max_m20}"^^xsd:integer)))
  SubClassOf(:A ObjectComplementOf(DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive "{max_m20}"^^xsd:integer xsd:maxInclusive "{max_v}"^^xsd:integer))))
  SubClassOf(:A ObjectComplementOf(DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minExclusive "{max_v}"^^xsd:integer))))
"#
            )),
        ),
        (
            "ovf_pos_blk2",
            wrap(&format!(
                r#"
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive "{max_m20}"^^xsd:integer xsd:maxInclusive "{max_v}"^^xsd:integer)))
  SubClassOf(:A ObjectComplementOf(DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive "{max_m20}"^^xsd:integer xsd:maxInclusive "{max_m10}"^^xsd:integer))))
  SubClassOf(:A ObjectComplementOf(DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive "{max_m15}"^^xsd:integer))))
"#
            )),
        ),
        (
            "ovf_min_blk1",
            wrap(&format!(
                r#"
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:maxInclusive "{min_p20}"^^xsd:integer)))
  SubClassOf(:A ObjectComplementOf(DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive "{min_v}"^^xsd:integer xsd:maxInclusive "{min_p20}"^^xsd:integer))))
  SubClassOf(:A ObjectComplementOf(DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:maxExclusive "{min_v}"^^xsd:integer))))
"#
            )),
        ),
        (
            "ovf_min_blk3",
            wrap(&format!(
                r#"
  ClassAssertion(:A :a)
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:maxInclusive "{min_p20}"^^xsd:integer)))
  SubClassOf(:A ObjectComplementOf(DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive "{min_v}"^^xsd:integer xsd:maxInclusive "{min_p20}"^^xsd:integer))))
  SubClassOf(:A ObjectComplementOf(DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:maxInclusive "{min_p10}"^^xsd:integer))))
"#
            )),
        ),
        (
            "ovf_dec_min",
            wrap(&format!(
                r#"
  DataPropertyRange(:p xsd:integer)
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:decimal xsd:maxInclusive "{min_p20}"^^xsd:decimal)))
  SubClassOf(:A ObjectComplementOf(DataSomeValuesFrom(:p DatatypeRestriction(xsd:decimal xsd:minInclusive "{min_v}"^^xsd:decimal xsd:maxInclusive "{min_p20}"^^xsd:decimal))))
  SubClassOf(:A ObjectComplementOf(DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:maxInclusive "{min_p10}"^^xsd:integer))))
"#
            )),
        ),
        (
            "ovf_dec_max",
            wrap(&format!(
                r#"
  DataPropertyRange(:p xsd:integer)
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:decimal xsd:minInclusive "{max_m20}"^^xsd:decimal)))
  SubClassOf(:A ObjectComplementOf(DataSomeValuesFrom(:p DatatypeRestriction(xsd:decimal xsd:minInclusive "{max_m20}"^^xsd:decimal xsd:maxInclusive "{max_v}"^^xsd:decimal))))
  SubClassOf(:A ObjectComplementOf(DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive "{max_m10}"^^xsd:integer))))
"#
            )),
        ),
    ];

    for (tag, ofn) in &cases {
        for &(mode, args) in &[
            ("strict", &[][..]),
            ("lenient", &["--lenient", "--unknown-datatypes=free"][..]),
        ] {
            let label = format!("{tag}_{mode}");
            let out = run_km(&label, ofn, args, &[("KM_ROUTE", "auto")]);
            assert_eq!(
                out.status.code(),
                Some(3),
                "{label}: exact-arithmetic overflow must fail closed (rc=3), got {:?}\nstdout:\n{}\nstderr:\n{}",
                out.status,
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            );
        }
    }
}

#[test]
fn bridge_group_finite_vals_cover_only_defers_under_disjoint_data_properties() {
    // Tests `group_finite_vals` retention in `konclude_ht/bridge.rs` (`decimal_cells_exact`)
    // when `cover_only` strips `"1".."8"` from `literals` (because `:s` has an exact cover
    // `integer[1, 8]`) while `:p` has uncovered `integer[1, 20]` and body-sensitive
    // `DataOneOf("1".."8")` under `DisjointDataProperties(:p :q)`:
    // - `required = 14`, `free = 20 - 8 = 12 < 14` -> `ht_bridge` MUST defer (`rc=3`).
    //   Kills BOTH `M_F7_16` (`disjoint_data` `group_finite_vals` loop) and `M_F2_06`
    //   (`group_finite_vals` collection).
    // - Without `DisjointDataProperties`, `required = 1 <= 12`, so `ht_bridge` admits and
    //   solves cleanly (`cons=true, unsat=[]`).
    for &(tag, disj_axiom, expect_defer) in &[
        ("disj", "  DisjointDataProperties(:p :q)\n", true),
        ("nodisj", "", false),
    ] {
        let mut body = format!(
            r#"{disj_axiom}  DataPropertyRange(:p DatatypeRestriction(xsd:integer xsd:minInclusive "1"^^xsd:integer xsd:maxInclusive "20"^^xsd:integer))
  DataPropertyRange(:q xsd:string)
  SubClassOf(:S DataSomeValuesFrom(:s DatatypeRestriction(xsd:integer xsd:minInclusive "1"^^xsd:integer xsd:maxInclusive "8"^^xsd:integer)))
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive "1"^^xsd:integer xsd:maxInclusive "20"^^xsd:integer)))
  SubClassOf(:A ObjectComplementOf(DataSomeValuesFrom(:p DataOneOf("1"^^xsd:integer "2"^^xsd:integer "3"^^xsd:integer "4"^^xsd:integer "5"^^xsd:integer "6"^^xsd:integer "7"^^xsd:integer "8"^^xsd:integer))))
  SubClassOf(:B DataSomeValuesFrom(:q xsd:string))
"#
        );
        for i in 1..=8 {
            body.push_str(&format!(
                "  SubClassOf(:B DataHasValue(:q \"s{i}\"^^xsd:string))\n"
            ));
        }
        let ofn = wrap(&body);
        let br = run_km(&format!("bridge_gfv_{tag}_htb"), &ofn, &[], &[("KM_ROUTE", "ht_bridge")]);
        if expect_defer {
            assert_eq!(
                br.status.code(),
                Some(3),
                "bridge_gfv_{tag}: cover_only + sensitive DataOneOf under DisjointDataProperties must defer in ht_bridge; stderr:\n{}",
                String::from_utf8_lossy(&br.stderr)
            );
        } else if br.status.code() != Some(3) {
            let (bcons, bunsat, _) = parse_ans(&br, &format!("bridge_gfv_{tag}_htb"));
            assert!(bcons && bunsat.is_empty(), "bridge_gfv_{tag}: expected satisfiable on ht_bridge, got {bunsat:?}");
        }
        let auto = run_km(&format!("bridge_gfv_{tag}_auto"), &ofn, &[], &[("KM_ROUTE", "auto")]);
        let (cons, unsat, _) = parse_ans(&auto, &format!("bridge_gfv_{tag}_auto"));
        assert!(cons && unsat.is_empty(), "bridge_gfv_{tag}: expected satisfiable, got {unsat:?}");
    }
}

#[test]
fn range_disjoint_empty_rhs_and_unbounded_extreme_decidable() {
    // 1. `range_disjoint(rdfs:Literal, integer(5, 6))` hits the RHS empty-DecimalInterval guard.
    let top = "__dt__Literal".to_string();
    let empty_int =
        "__dt__c__DatatypeRestriction(xsd:integer xsd:minExclusive \"5\"^^xsd:integer xsd:maxExclusive \"6\"^^xsd:integer)"
            .to_string();
    assert!(top < empty_int);
    let clauses = datatype_relation_clauses(&[top.clone(), empty_int.clone()].into_iter().collect(), 8);
    assert!(
        clauses.iter().any(|c| {
            c.head.is_empty()
                && c.body.len() == 2
                && c.body.iter().any(|a| matches!(a, Atom::Concept(n, _) if n == &top))
                && c.body.iter().any(|a| matches!(a, Atom::Concept(n, _) if n == &empty_int))
        }),
        "range_disjoint(rdfs:Literal, integer(5,6)) must emit pairwise disjointness"
    );

    // 2. Unbounded extreme intervals (`> i128::MAX` and `< i128::MIN`) remain decided.
    let gt_max = format!(
        "__dt__c__DatatypeRestriction(xsd:integer xsd:minExclusive \"{}\"^^xsd:integer)",
        i128::MAX
    );
    let lt_min = format!(
        "__dt__c__DatatypeRestriction(xsd:integer xsd:maxExclusive \"{}\"^^xsd:integer)",
        i128::MIN
    );
    datatype_relations_decidable(&[gt_max, "__dt__positiveInteger".to_string()].into_iter().collect())
        .expect("unbounded integer(> i128::MAX) vs positiveInteger must be decided");
    datatype_relations_decidable(&[lt_min, "__dt__negativeInteger".to_string()].into_iter().collect())
        .expect("unbounded integer(< i128::MIN) vs negativeInteger must be decided");
}
