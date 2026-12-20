//! Independent adversarial review regression tests for release 2.1.1 (agent a74).
//!
//! Covers F1 (`2e6f2aff5`), F2 (`10bde8bfe`), and F3 (`8c841f010`), including
//! fail-closed bridge admission guards and W7 opaque-value / partition soundness.

use std::collections::{BTreeSet, HashMap, HashSet};
use std::process::{Command, Output, Stdio};
use std::time::{Duration, Instant};

const OWL_THING_NAMES: &[&str] = &["http://www.w3.org/2002/07/owl#Thing", "owl:Thing"];
const OWL_NOTHING_NAMES: &[&str] = &["http://www.w3.org/2002/07/owl#Nothing", "owl:Nothing"];

const HDR: &str = "\
Prefix(:=<http://example.org/a74#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a74/test>
  Declaration(Class(:A))
  Declaration(Class(:B))
  Declaration(Class(:C))
  Declaration(Class(:D))
  Declaration(DataProperty(:p))
  Declaration(DataProperty(:q))
  Declaration(DataProperty(:r))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
";

fn wrap(body: &str) -> String {
    format!("{HDR}{body}\n)\n")
}

fn is_top_or_bot(s: &str) -> bool {
    OWL_THING_NAMES.contains(&s) || OWL_NOTHING_NAMES.contains(&s)
}

fn run_km(name: &str, ofn: &str, extra_args: &[&str], extra_env: &[(&str, &str)]) -> Output {
    let dir = std::env::temp_dir().join(format!("km-rel211-a74-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("create test temp dir");
    let path = dir.join(format!("{name}.ofn"));
    std::fs::write(&path, ofn).expect("write test ontology");

    let mut cmd = Command::new(env!("CARGO_BIN_EXE_km"));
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

// ---------------------------------------------------------------------------
// F1 (2e6f2aff5): exact_finite_overlap in local_foralls
// ---------------------------------------------------------------------------

#[test]
fn f1_body_sensitive_finite_overlap_defers_ht_bridge() {
    // Partially overlapping non-decimal local forall (`xsd:string`) vs a
    // body-sensitive `DataOneOf("a"^^xsd:string "1"^^xsd:integer)`:
    // `exact_finite_overlap` MUST reject body-sensitive finite enumerations
    // so `ht_bridge` defers (exit 3) while `auto` classifies accurately.
    let ofn = wrap(
        r#"
  SubClassOf(:A DataAllValuesFrom(:p xsd:string))
  SubClassOf(:A DataMaxCardinality(0 :p DataOneOf("a"^^xsd:string "1"^^xsd:integer)))
"#,
    );
    let br = run_km("f1_sens_str_br", &ofn, &[], &[("KM_ROUTE", "ht_bridge")]);
    assert_eq!(
        br.status.code(),
        Some(3),
        "body-sensitive finite overlap must defer in ht_bridge, got {:?}\nstderr:\n{}",
        br.status,
        String::from_utf8_lossy(&br.stderr)
    );
    let auto = run_km("f1_sens_str_auto", &ofn, &[], &[]);
    let (cons, unsat, _) = parse_ans(&auto, "f1_sens_str_auto");
    assert!(cons && unsat.is_empty(), "expected consistent with no unsat classes");

    // Same guard for an uncovered int[0, 9] local forall vs body-sensitive DataOneOf(0..10).
    let ofn_int = wrap(
        r#"
  SubClassOf(:A DataAllValuesFrom(:p DatatypeRestriction(xsd:int xsd:minInclusive "0"^^xsd:int xsd:maxInclusive "9"^^xsd:int)))
  SubClassOf(:A DataMinCardinality(2 :p DatatypeRestriction(xsd:int xsd:minInclusive "0"^^xsd:int xsd:maxInclusive "9"^^xsd:int)))
  SubClassOf(:A DataMaxCardinality(1 :p DataOneOf("0"^^xsd:int "1"^^xsd:int "2"^^xsd:int "3"^^xsd:int "4"^^xsd:int "5"^^xsd:int "6"^^xsd:int "7"^^xsd:int "8"^^xsd:int "9"^^xsd:int "10"^^xsd:int)))
"#,
    );
    let br_int = run_km("f1_sens_int_br", &ofn_int, &[], &[("KM_ROUTE", "ht_bridge")]);
    assert_eq!(
        br_int.status.code(),
        Some(3),
        "body-sensitive DataOneOf(0..10) over int[0,9] must defer in ht_bridge"
    );
}

#[test]
fn f1_subproperty_local_forall_and_duplicate_lexical_oneof_exact() {
    // SubDataPropertyOf(:p :q) with local forall on :q restricting :p's DataOneOf:
    // {1, 2, 10} intersected with [0, 5] leaves {1, 2}, which DataMaxCardinality(0) forbids -> :A unsat.
    let ofn_sub = wrap(
        r#"
  SubDataPropertyOf(:p :q)
  SubClassOf(:A DataSomeValuesFrom(:p DataOneOf("1"^^xsd:int "2"^^xsd:int "10"^^xsd:int)))
  SubClassOf(:A DataAllValuesFrom(:q DatatypeRestriction(xsd:int xsd:minInclusive "0"^^xsd:int xsd:maxInclusive "5"^^xsd:int)))
  SubClassOf(:A DataMaxCardinality(0 :p DataOneOf("1"^^xsd:int "2"^^xsd:int)))
"#,
    );
    let br = run_km("f1_subprop_br", &ofn_sub, &[], &[("KM_ROUTE", "ht_bridge")]);
    let (cons_br, unsat_br, _) = parse_ans(&br, "f1_subprop_br");
    assert!(cons_br && unsat_br.contains(":A"), "expected :A unsat in ht_bridge, got {unsat_br:?}");
    let auto = run_km("f1_subprop_auto", &ofn_sub, &[], &[]);
    assert_eq!(parse_ans(&auto, "f1_subprop_auto"), (cons_br, unsat_br, BTreeSet::new()));

    // Duplicate semantic value across lexical forms ("1"^^integer, "1.0"^^decimal, "01"^^short)
    // has value-space size 1, so DataMinCardinality(2) makes :A unsat.
    let ofn_dup = wrap(
        r#"
  SubClassOf(:A DataAllValuesFrom(:p DatatypeRestriction(xsd:int xsd:minInclusive "0"^^xsd:int xsd:maxInclusive "5"^^xsd:int)))
  SubClassOf(:A DataMinCardinality(2 :p DataOneOf("1"^^xsd:integer "1.0"^^xsd:decimal "01"^^xsd:short)))
"#,
    );
    let br_dup = run_km("f1_dup_br", &ofn_dup, &[], &[("KM_ROUTE", "ht_bridge")]);
    let (cons_d, unsat_d, _) = parse_ans(&br_dup, "f1_dup_br");
    assert!(cons_d && unsat_d.contains(":A"), "expected :A unsat on duplicate lexical values");

    // HasKey(:A () (:p)) + local forall + DataOneOf + DifferentIndividuals(:a :b) sharing "1"^^int -> inconsistent.
    let ofn_hk = wrap(
        r#"
  HasKey(:A () (:p))
  SubClassOf(:A DataAllValuesFrom(:p DatatypeRestriction(xsd:int xsd:minInclusive "0"^^xsd:int xsd:maxInclusive "5"^^xsd:int)))
  SubClassOf(:A DataSomeValuesFrom(:p DataOneOf("1"^^xsd:int "10"^^xsd:int)))
  ClassAssertion(:A :a)
  ClassAssertion(:A :b)
  DifferentIndividuals(:a :b)
  DataPropertyAssertion(:p :a "1"^^xsd:int)
  DataPropertyAssertion(:p :b "1"^^xsd:int)
"#,
    );
    let auto_hk = run_km("f1_haskey_auto", &ofn_hk, &[], &[]);
    let (cons_hk, _, _) = parse_ans(&auto_hk, "f1_haskey_auto");
    assert!(!cons_hk, "HasKey clash with local forall + DataOneOf must be inconsistent");
}

// ---------------------------------------------------------------------------
// F2 (10bde8bfe): partial overlaps, pure-value integral covers, group literals
// ---------------------------------------------------------------------------

#[test]
fn f2_sensitive_oneof_exhausting_cell_defers_ht_bridge() {
    // integer[1, 9] exhausted by a body-sensitive DataOneOf("1".."9"):
    // once `exhaustible_ranges` counts values inside `DataOneOf`, the frontend
    // emits the exact cover for integer[1, 9] and `ht_bridge` solves it cleanly
    // (`:A` unsat) rather than admitting an unrealizable cell.
    let ofn = wrap(
        r#"
  DataPropertyRange(:p DatatypeRestriction(xsd:integer xsd:minInclusive "1"^^xsd:integer xsd:maxInclusive "9"^^xsd:integer))
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive "1"^^xsd:integer xsd:maxInclusive "9"^^xsd:integer)))
  SubClassOf(:A ObjectComplementOf(DataSomeValuesFrom(:p DataOneOf("1"^^xsd:integer "2"^^xsd:integer "3"^^xsd:integer "4"^^xsd:integer "5"^^xsd:integer "6"^^xsd:integer "7"^^xsd:integer "8"^^xsd:integer "9"^^xsd:integer))))
"#,
    );
    let br = run_km("f2_sens_oneof9_br", &ofn, &[], &[("KM_ROUTE", "ht_bridge")]);
    if br.status.code() != Some(3) {
        let (cons, unsat, _) = parse_ans(&br, "f2_sens_oneof9_br");
        assert!(
            cons && unsat.contains(":A"),
            "ht_bridge must either defer or prove :A unsat, got cons={cons} unsat={unsat:?}"
        );
    }

    // An uncovered range (`integer[1, 19]`, 19 > 8 + 10) next to
    // `DisjointDataProperties(:p :q)` and a body-sensitive `DataOneOf("1".."8")`
    // on `:p` (with 8 extra quantifier occurrences on `:q`) still hits
    // `group_finite_vals` (`free = 11 < required = 12`) and defers (exit 3).
    let mut uncov = String::from(
        r#"
  DisjointDataProperties(:p :q)
  DataPropertyRange(:p DatatypeRestriction(xsd:integer xsd:minInclusive "1"^^xsd:integer xsd:maxInclusive "19"^^xsd:integer))
  DataPropertyRange(:q xsd:integer)
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive "1"^^xsd:integer xsd:maxInclusive "19"^^xsd:integer)))
  SubClassOf(:A ObjectComplementOf(DataSomeValuesFrom(:p DataOneOf("1"^^xsd:integer "2"^^xsd:integer "3"^^xsd:integer "4"^^xsd:integer "5"^^xsd:integer "6"^^xsd:integer "7"^^xsd:integer "8"^^xsd:integer))))
  SubClassOf(:B DataSomeValuesFrom(:q xsd:integer))
"#,
    );
    for i in 101..=108 {
        uncov.push_str(&format!("  SubClassOf(:B DataHasValue(:q \"{i}\"^^xsd:integer))\n"));
    }
    let ofn_uncov = wrap(&uncov);
    let br_uncov = run_km("f2_sens_oneof_uncov_br", &ofn_uncov, &[], &[("KM_ROUTE", "ht_bridge")]);
    assert_eq!(
        br_uncov.status.code(),
        Some(3),
        "uncovered range with sensitive DataOneOf under DisjointDataProperties must defer in ht_bridge"
    );
}

#[test]
fn f2_disjoint_data_properties_retain_global_literals_in_decimal_cells() {
    // DisjointDataProperties(:p :q) in pure TBox: 1 (:A) + 1 (:B) + 8 (DataHasValue on :q) = 10
    // data quantifier occurrences -> bound = 10, required = 12.
    // Range integer[1, 19] (size 19) is NOT covered by exhaustible_ranges (19 > 8 + 10 = 18):
    // - With global literals (disjoint_data = true): free_capacity([1,19], {1..8}) = 11 < 12 -> defer (exit 3).
    // - If disjoint_data erroneously scoped to :p's group: free_capacity([1,19], {}) = 19 >= 12 -> would admit!
    let mut body = String::from(
        r#"
  DisjointDataProperties(:p :q)
  DataPropertyRange(:p DatatypeRestriction(xsd:integer xsd:minInclusive "1"^^xsd:integer xsd:maxInclusive "19"^^xsd:integer))
  DataPropertyRange(:q xsd:integer)
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive "1"^^xsd:integer xsd:maxInclusive "19"^^xsd:integer)))
  SubClassOf(:B DataSomeValuesFrom(:q xsd:integer))
"#,
    );
    for i in 1..=8 {
        body.push_str(&format!("  SubClassOf(:B DataHasValue(:q \"{i}\"^^xsd:integer))\n"));
    }
    let ofn = wrap(&body);
    let br = run_km("f2_disj_glob_br", &ofn, &[], &[("KM_ROUTE", "ht_bridge"), ("KM_BRIDGE_PROGRESS", "1")]);
    assert_eq!(
        br.status.code(),
        Some(3),
        "disjoint data properties must keep global literals in decimal_cells_exact and defer; stderr:\n{}",
        String::from_utf8_lossy(&br.stderr)
    );
    let auto = run_km("f2_disj_glob_auto", &ofn, &[], &[]);
    let (cons, unsat, _) = parse_ans(&auto, "f2_disj_glob_auto");
    assert!(cons && unsat.is_empty());

    // Exhausting integer[1, 9] across DisjointDataProperties(:p :q) on :a -> inconsistent.
    let mut exh = String::from(
        r#"
  DisjointDataProperties(:p :q)
  DataPropertyRange(:p DatatypeRestriction(xsd:integer xsd:minInclusive "1"^^xsd:integer xsd:maxInclusive "9"^^xsd:integer))
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive "1"^^xsd:integer xsd:maxInclusive "9"^^xsd:integer)))
  ClassAssertion(:A :a)
"#,
    );
    for i in 1..=9 {
        exh.push_str(&format!("  DataPropertyAssertion(:q :a \"{i}\"^^xsd:integer)\n"));
    }
    let ofn_exh = wrap(&exh);
    let br_exh = run_km("f2_disj_exh_br", &ofn_exh, &[], &[("KM_ROUTE", "ht_bridge")]);
    assert!(!parse_ans(&br_exh, "f2_disj_exh_br").0, "must be inconsistent");
}

#[test]
fn f2_ieee_nan_inf_and_complement_overlap_exact() {
    // OWL 2 §4.2: xsd:float ∩ ¬[-INF, INF] = {NaN} (size 1):
    // >= 2 :p is unsat (:A), >= 1 :p is sat (:B).
    let ofn_nan = wrap(
        r#"
  DataPropertyRange(:p xsd:float)
  SubClassOf(:A DataMinCardinality(2 :p DataComplementOf(DatatypeRestriction(xsd:float xsd:minInclusive "-INF"^^xsd:float xsd:maxInclusive "INF"^^xsd:float))))
  SubClassOf(:B DataMinCardinality(1 :p DataComplementOf(DatatypeRestriction(xsd:float xsd:minInclusive "-INF"^^xsd:float xsd:maxInclusive "INF"^^xsd:float))))
"#,
    );
    let auto_nan = run_km("f2_ieee_nan", &ofn_nan, &[], &[]);
    let (cons_n, unsat_n, _) = parse_ans(&auto_nan, "f2_ieee_nan");
    assert!(cons_n && unsat_n.contains(":A") && !unsat_n.contains(":B"), "got {unsat_n:?}");

    // Empty IEEE interval (INF, INF] admitted by F2 partial overlap -> :B and :C unsat.
    let ofn_inf = wrap(
        r#"
  DataPropertyRange(:p xsd:float)
  SubClassOf(:A DataMinCardinality(1 :p DataComplementOf(DatatypeRestriction(xsd:float xsd:minExclusive "-0.0"^^xsd:float xsd:maxInclusive "INF"^^xsd:float))))
  SubClassOf(:B DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minExclusive "INF"^^xsd:float xsd:maxInclusive "INF"^^xsd:float)))
  SubClassOf(:C ObjectIntersectionOf(:A :B))
"#,
    );
    let br_inf = run_km("f2_ieee_inf_br", &ofn_inf, &[], &[("KM_ROUTE", "ht_bridge")]);
    let (cons_i, unsat_i, _) = parse_ans(&br_inf, "f2_ieee_inf_br");
    assert!(cons_i && unsat_i.contains(":B") && unsat_i.contains(":C") && !unsat_i.contains(":A"));

    // Complement vs Union covering the complemented interval -> :A unsat in ht_bridge.
    let ofn_cu = wrap(
        r#"
  DataPropertyRange(:p DataComplementOf(DatatypeRestriction(xsd:integer xsd:minInclusive "1"^^xsd:integer xsd:maxInclusive "10"^^xsd:integer)))
  SubClassOf(:A DataSomeValuesFrom(:p DataUnionOf(
    DatatypeRestriction(xsd:integer xsd:minInclusive "1"^^xsd:integer xsd:maxInclusive "5"^^xsd:integer)
    DatatypeRestriction(xsd:integer xsd:minInclusive "6"^^xsd:integer xsd:maxInclusive "10"^^xsd:integer)
  )))
"#,
    );
    let br_cu = run_km("f2_comp_union_br", &ofn_cu, &[], &[("KM_ROUTE", "ht_bridge")]);
    let (cons_cu, unsat_cu, _) = parse_ans(&br_cu, "f2_comp_union_br");
    assert!(cons_cu && unsat_cu.contains(":A"));

    // Cross-group DLSafeRule with DataPropertyAtom must fail closed in ht_bridge.
    let ofn_rule = wrap(
        r#"
  DataPropertyRange(:p DatatypeRestriction(xsd:integer xsd:minInclusive "1"^^xsd:integer xsd:maxInclusive "2"^^xsd:integer))
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive "1"^^xsd:integer xsd:maxInclusive "2"^^xsd:integer)))
  ClassAssertion(:A :a)
  NegativeDataPropertyAssertion(:q :a "1"^^xsd:integer)
  NegativeDataPropertyAssertion(:q :a "2"^^xsd:integer)
  DLSafeRule(Body(DataPropertyAtom(:p Variable(:x) Variable(:v))) Head(DataPropertyAtom(:q Variable(:x) Variable(:v))))
"#,
    );
    let br_rule = run_km("f2_rule_br", &ofn_rule, &[], &[("KM_ROUTE", "ht_bridge")]);
    assert_eq!(br_rule.status.code(), Some(3), "DLSafeRule data atoms must defer in ht_bridge");
}

// ---------------------------------------------------------------------------
// F3 (8c841f010): rdfs:Literal opaque values + partition-disjoint Rule C
// ---------------------------------------------------------------------------

#[test]
fn f3_canonical_xml_partition_exhaustion_and_union_counting_stay_blocked() {
    // All 7 infinite OWL 2 partitions blocked by DataMaxCardinality(1 :p T),
    // using canonical XML `"<a></a>"^^rdf:XMLLiteral` so no axiom is dropped in --lenient.
    let ofn_all7 = wrap(
        r#"
  SubClassOf(:A DataMaxCardinality(1 :p xsd:decimal))
  SubClassOf(:A DataMaxCardinality(1 :p xsd:string))
  SubClassOf(:A DataMaxCardinality(1 :p xsd:dateTime))
  SubClassOf(:A DataMaxCardinality(1 :p xsd:anyURI))
  SubClassOf(:A DataMaxCardinality(1 :p xsd:hexBinary))
  SubClassOf(:A DataMaxCardinality(1 :p xsd:base64Binary))
  SubClassOf(:A DataMaxCardinality(1 :p rdf:XMLLiteral))
  ClassAssertion(:A :a)
  DataPropertyAssertion(:p :a "1"^^xsd:integer)
  DataPropertyAssertion(:p :a "s"^^xsd:string)
  DataPropertyAssertion(:p :a "2020-01-01T00:00:00Z"^^xsd:dateTime)
  DataPropertyAssertion(:p :a "http://example.org/u"^^xsd:anyURI)
  DataPropertyAssertion(:p :a "0A"^^xsd:hexBinary)
  DataPropertyAssertion(:p :a "AA=="^^xsd:base64Binary)
  DataPropertyAssertion(:p :a "<a></a>"^^rdf:XMLLiteral)
  DataPropertyAssertion(:p :a "x"^^rdfs:Literal)
  DataPropertyAssertion(:p :b "x"^^rdfs:Literal)
"#,
    );
    let free = run_km(
        "f3_all7_free",
        &ofn_all7,
        &["--lenient", "--unknown-datatypes=free"],
        &[],
    );
    assert_eq!(
        free.status.code(),
        Some(3),
        "exhausting all 7 infinite partitions must block Rule C and decline (exit 3)"
    );
    let strict = run_km("f3_all7_strict", &ofn_all7, &[], &[]);
    assert_eq!(strict.status.code(), Some(2), "strict mode must reject rdfs:Literal literals");

    // Counting filler DataUnionOf(xsd:string xsd:decimal) excludes BOTH String and Numeric;
    // combined with range xsd:string (or xsd:decimal), Rule C must NOT rewrite (kills union-as-extend mutant).
    for range_dt in ["xsd:string", "xsd:decimal"] {
        let ofn_u = wrap(&format!(
            r#"
  DataPropertyRange(:p {range_dt})
  SubClassOf(:A DataMaxCardinality(1 :p DataUnionOf(xsd:string xsd:decimal)))
  DataPropertyAssertion(:p :a ""^^rdfs:Literal)
  DataPropertyAssertion(:p :b ""^^rdfs:Literal)
"#
        ));
        let out_u = run_km(
            "f3_union_block",
            &ofn_u,
            &["--lenient", "--unknown-datatypes=free"],
            &[],
        );
        assert_eq!(
            out_u.status.code(),
            Some(3),
            "DataUnionOf(string decimal) counting + range {range_dt} must block Rule C"
        );
    }

    // Non-weakening DataSomeValuesFrom(:p xsd:string) on LHS of SubClassOf with range xsd:string
    // forces v* in xsd:string -> :a in :B, clashing with ¬:B(:a); Rule C must NOT rewrite.
    let ofn_nw = wrap(
        r#"
  DataPropertyRange(:p xsd:string)
  SubClassOf(DataSomeValuesFrom(:p xsd:string) :B)
  ClassAssertion(ObjectComplementOf(:B) :a)
  DataPropertyAssertion(:p :a ""^^rdfs:Literal)
  DataPropertyAssertion(:p :b ""^^rdfs:Literal)
"#,
    );
    let out_nw = run_km(
        "f3_nonweak_some",
        &ofn_nw,
        &["--lenient", "--unknown-datatypes=free"],
        &[],
    );
    assert!(out_nw.status.success(), "expected rc=0, got {:?}", out_nw.status);
    let v_nw: serde_json::Value = serde_json::from_slice(&out_nw.stdout).expect("parse JSON");
    assert_eq!(v_nw["consistent"].as_bool(), Some(false), "must be inconsistent under W7");
    let notes_nw = v_nw["lenient"].to_string();
    assert!(
        !notes_nw.contains("data property assertion"),
        "Rule C must not rewrite non-weakening DataSomeValuesFrom(:p xsd:string) + range xsd:string; notes={notes_nw}"
    );
}

#[test]
fn f3_subproperty_neg_sub_pos_sup_functional_and_realize_w7() {
    // SubDataPropertyOf(:p :q) with positive :q and negative :p on same rdfs:Literal:
    // sound under W7 (fresh v* added only to :q, not :p).
    let ofn_ok = wrap(
        r#"
  SubDataPropertyOf(:p :q)
  DataPropertyAssertion(:q :a "x"^^rdfs:Literal)
  DataPropertyAssertion(:q :b "x"^^rdfs:Literal)
  NegativeDataPropertyAssertion(:p :a "x"^^rdfs:Literal)
"#,
    );
    let out_ok = run_km(
        "f3_sub_neg_ok",
        &ofn_ok,
        &["--lenient", "--unknown-datatypes=free"],
        &[],
    );
    assert!(parse_ans(&out_ok, "f3_sub_neg_ok").0);

    // Reversed (positive :p, negative super-property :q): inconsistent under W7.
    // Rule C must NOT rewrite it (otherwise :p(a,v) and ¬:q(a,v) would lose their shared literal).
    let ofn_bad = wrap(
        r#"
  SubDataPropertyOf(:p :q)
  DataPropertyAssertion(:p :a "x"^^rdfs:Literal)
  DataPropertyAssertion(:p :b "x"^^rdfs:Literal)
  NegativeDataPropertyAssertion(:q :a "x"^^rdfs:Literal)
"#,
    );
    let out_bad = run_km(
        "f3_sub_neg_bad",
        &ofn_bad,
        &["--lenient", "--unknown-datatypes=free"],
        &[],
    );
    assert!(
        !parse_ans(&out_bad, "f3_sub_neg_bad").0,
        "positive subproperty + negative superproperty on same rdfs:Literal must be inconsistent"
    );
    let v_bad: serde_json::Value = serde_json::from_slice(&out_bad.stdout).expect("parse JSON");
    let notes_bad = v_bad["lenient"].to_string();
    assert!(
        !notes_bad.contains("data property assertion"),
        "Rule C must stay blocked on positive subproperty + negative superproperty; notes={notes_bad}"
    );

    // Two distinct lexical forms typed rdfs:Literal on a functional property are consistent under W7.
    let ofn_fn = wrap(
        r#"
  FunctionalDataProperty(:p)
  DataPropertyAssertion(:p :a "x"^^rdfs:Literal)
  DataPropertyAssertion(:p :a "y"^^rdfs:Literal)
"#,
    );
    let out_fn = run_km(
        "f3_two_lits_func",
        &ofn_fn,
        &["--lenient", "--unknown-datatypes=free"],
        &[],
    );
    assert!(parse_ans(&out_fn, "f3_two_lits_func").0);
    assert_eq!(run_km("f3_two_lits_func_str", &ofn_fn, &[], &[]).status.code(), Some(2));

    // PGHDPROV-like shared rdfs:Literal + DataExactCardinality(1 :p xsd:string) classification
    // and --realize check with non-weakening DataSomeValuesFrom(:p xsd:string) ⊑ :C:
    // Rule C picks fresh v* in xsd:integer (disjoint from xsd:string), so :a (which has "s"^^string)
    // is realized as :C while :b (which only has ""^^rdfs:Literal) is NOT realized as :C.
    let ofn_cls = wrap(
        r#"
  DataPropertyRange(:p rdfs:Literal)
  DataPropertyRange(:q rdfs:Literal)
  SubClassOf(:A DataExactCardinality(1 :p xsd:string))
  SubClassOf(:A :C)
  ClassAssertion(:A :a)
  DataPropertyAssertion(:p :a "s"^^xsd:string)
  DataPropertyAssertion(:p :a ""^^rdfs:Literal)
  DataPropertyAssertion(:p :b ""^^rdfs:Literal)
  DataPropertyAssertion(:q :b ""^^rdfs:Literal)
"#,
    );
    let out_cls = run_km(
        "f3_cls_pghd",
        &ofn_cls,
        &["--lenient", "--unknown-datatypes=free"],
        &[],
    );
    let (cons_c, unsat_c, subs_c) = parse_ans(&out_cls, "f3_cls_pghd");
    assert!(cons_c && unsat_c.is_empty() && subs_c.contains(&(":A".to_string(), ":C".to_string())));

    let ofn_real = wrap(
        r#"
  DataPropertyDomain(:p :D)
  DataPropertyRange(:p rdfs:Literal)
  DataPropertyRange(:q rdfs:Literal)
  SubClassOf(:A :C)
  ClassAssertion(:A :a)
  DataPropertyAssertion(:p :a ""^^rdfs:Literal)
  DataPropertyAssertion(:p :b ""^^rdfs:Literal)
  DataPropertyAssertion(:q :b ""^^rdfs:Literal)
"#,
    );
    let out_real = run_km(
        "f3_realize_pghd",
        &ofn_real,
        &["--lenient", "--unknown-datatypes=free", "--realize"],
        &[],
    );
    let (cons_r, types_r) = parse_types(&out_real, "f3_realize_pghd");
    assert!(cons_r, "PGHDPROV-like realize ontology must be consistent");
    assert!(types_r.contains(&(":a".to_string(), ":A".to_string())), "got {types_r:?}");
    assert!(types_r.contains(&(":a".to_string(), ":C".to_string())), "got {types_r:?}");
    assert!(types_r.contains(&(":a".to_string(), ":D".to_string())), "got {types_r:?}");
    assert!(types_r.contains(&(":b".to_string(), ":D".to_string())), "got {types_r:?}");
    assert!(!types_r.contains(&(":b".to_string(), ":C".to_string())), "got {types_r:?}");
}
