//! Regression tests for release 2.1.1 BioPortal fixes.

use std::collections::{BTreeSet, HashMap, HashSet};
use std::process::{Command, Output, Stdio};
use std::time::{Duration, Instant};

const OWL_THING_NAMES: &[&str] = &["http://www.w3.org/2002/07/owl#Thing", "owl:Thing"];
const OWL_NOTHING_NAMES: &[&str] = &["http://www.w3.org/2002/07/owl#Nothing", "owl:Nothing"];

fn is_top_or_bot(s: &str) -> bool {
    OWL_THING_NAMES.contains(&s) || OWL_NOTHING_NAMES.contains(&s)
}

fn run_km_classify_with_env(
    name: &str,
    ofn: &str,
    extra_args: &[&str],
    extra_env: &[(&str, &str)],
    timeout_secs: u64,
) -> Output {
    let dir = std::env::temp_dir().join(format!("km-rel211-bp-{}", std::process::id()));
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
        .env("KM_JSON_GRAPH_EDGES", "1")
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    for &(k, v) in extra_env {
        cmd.env(k, v);
    }

    let mut child = cmd.spawn().expect("spawn km classify");
    let deadline = Instant::now() + Duration::from_secs(timeout_secs);
    loop {
        match child.try_wait().expect("poll km classify") {
            Some(_) => break,
            None if Instant::now() >= deadline => {
                let _ = child.kill();
                let _ = child.wait();
                panic!("km classify on `{name}` exceeded {timeout_secs}s");
            }
            None => std::thread::sleep(Duration::from_millis(25)),
        }
    }
    let out = child.wait_with_output().expect("collect km output");
    let _ = std::fs::remove_file(&path);
    out
}

fn normalized_answer(
    out: &Output,
    name: &str,
) -> (bool, BTreeSet<String>, BTreeSet<(String, String)>) {
    assert!(
        out.status.success(),
        "{name} failed (status={:?}):\n{}",
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
    let v: serde_json::Value =
        serde_json::from_slice(&out.stdout).expect("parse classification JSON");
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
    let mut closed: BTreeSet<(String, String)> = BTreeSet::new();
    for start in &nodes {
        let mut seen: HashSet<&str> = HashSet::new();
        let mut stack: Vec<&str> = vec![start.as_str()];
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

#[test]
fn nio_local_forall_int_range_with_data_one_of_admitted_by_ht_bridge() {
    let ofn = r#"
Prefix(:=<http://example.org/nio#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/nio>
  Declaration(Class(:A))
  Declaration(Class(:B))
  Declaration(Class(:C))
  Declaration(Class(:Both))
  Declaration(DataProperty(:p))
  Declaration(DataProperty(:q))
  Declaration(ObjectProperty(:s))
  Declaration(NamedIndividual(:i1))
  FunctionalDataProperty(:p)
  FunctionalDataProperty(:q)
  DataPropertyRange(:q DataOneOf("0"^^xsd:integer "1"^^xsd:integer "2"^^xsd:integer "3"^^xsd:integer "4"^^xsd:integer "5"^^xsd:integer "6"^^xsd:integer "7"^^xsd:integer "8"^^xsd:integer "9"^^xsd:integer "10"^^xsd:integer))
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:int xsd:minInclusive "0"^^xsd:int xsd:maxInclusive "4"^^xsd:int)))
  SubClassOf(:A DataAllValuesFrom(:p DatatypeRestriction(xsd:int xsd:minInclusive "0"^^xsd:int xsd:maxInclusive "4"^^xsd:int)))
  SubClassOf(:B DataSomeValuesFrom(:p DatatypeRestriction(xsd:int xsd:minInclusive "6"^^xsd:int xsd:maxInclusive "20"^^xsd:int)))
  SubClassOf(:B DataAllValuesFrom(:p DatatypeRestriction(xsd:int xsd:minInclusive "6"^^xsd:int xsd:maxInclusive "20"^^xsd:int)))
  SubClassOf(:C DataExactCardinality(1 :q))
  SubClassOf(:Both ObjectIntersectionOf(:A :B))
  ClassAssertion(:A :i1)
  SubClassOf(:C ObjectSomeValuesFrom(:s ObjectOneOf(:i1)))
)
"#;
    let out = run_km_classify_with_env(
        "nio_witness_bridge",
        ofn,
        &["--lenient", "--unknown-datatypes=free"],
        &[("KM_ROUTE", "ht_bridge"), ("KM_BRIDGE_PROGRESS", "1")],
        30,
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("BRIDGE-DATATYPE-GATE: admitted=true"),
        "expected ht_bridge to admit NIO witness, stderr:\n{stderr}"
    );
    let (cons, unsat, _subs) = normalized_answer(&out, "nio_witness_bridge");
    assert!(cons);
    assert_eq!(unsat, BTreeSet::from([":Both".to_string()]));
}

#[test]
fn nio_local_forall_finite_overlap_exact_semantics_and_body_sensitive_fail_closed() {
    // 1. Pigeonhole clash via SubDataPropertyOf(:p :q): range(:q)={0, 5, 6} +
    //    local forall(:p, [0..4]) + >=2 p.xsd:int => :A unsat, :B sat.
    let unsat_pigeonhole = r#"
Prefix(:=<http://example.org/nio_ph#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/nio_ph>
  Declaration(Class(:A))
  Declaration(Class(:B))
  Declaration(DataProperty(:p))
  Declaration(DataProperty(:q))
  SubDataPropertyOf(:p :q)
  DataPropertyRange(:q DataOneOf("0"^^xsd:integer "5"^^xsd:integer "6"^^xsd:integer))
  SubClassOf(:A DataAllValuesFrom(:p DatatypeRestriction(xsd:int xsd:minInclusive "0"^^xsd:int xsd:maxInclusive "4"^^xsd:int)))
  SubClassOf(:A DataMinCardinality(2 :p xsd:int))
  SubClassOf(:B DataAllValuesFrom(:p DatatypeRestriction(xsd:int xsd:minInclusive "0"^^xsd:int xsd:maxInclusive "4"^^xsd:int)))
  SubClassOf(:B DataMinCardinality(1 :p xsd:int))
)
"#;
    let out = run_km_classify_with_env(
        "nio_pigeonhole",
        unsat_pigeonhole,
        &[],
        &[("KM_ROUTE", "ht_bridge"), ("KM_BRIDGE_PROGRESS", "1")],
        30,
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("BRIDGE-DATATYPE-GATE: admitted=true"),
        "expected ht_bridge to admit same-property pigeonhole witness, stderr:\n{stderr}"
    );
    let (cons, unsat, _) = normalized_answer(&out, "nio_pigeonhole");
    assert!(cons);
    assert_eq!(unsat, BTreeSet::from([":A".to_string()]));

    // 2. Overlap boundary via SubDataPropertyOf(:p :q): range(:q)={0, 1, 5, 6} +
    //    local forall(:p, [0..4]) leaves 2 admissible values ({0, 1}), so
    //    >=2 p.xsd:int is satisfiable (:A sat), while disjoint range(:r)={5, 6, 7} +
    //    >=1 p2.xsd:int clashes (:C unsat) and vacuous forall(:p2, [0..4]) is sat (:D sat).
    let overlap_boundary = r#"
Prefix(:=<http://example.org/nio_ob#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/nio_ob>
  Declaration(Class(:A))
  Declaration(Class(:C))
  Declaration(Class(:D))
  Declaration(DataProperty(:p))
  Declaration(DataProperty(:q))
  Declaration(DataProperty(:p2))
  Declaration(DataProperty(:r))
  SubDataPropertyOf(:p :q)
  SubDataPropertyOf(:p2 :r)
  DataPropertyRange(:q DataOneOf("0"^^xsd:integer "1"^^xsd:integer "5"^^xsd:integer "6"^^xsd:integer))
  DataPropertyRange(:r DataOneOf("5"^^xsd:integer "6"^^xsd:integer "7"^^xsd:integer))
  SubClassOf(:A DataAllValuesFrom(:p DatatypeRestriction(xsd:int xsd:minInclusive "0"^^xsd:int xsd:maxInclusive "4"^^xsd:int)))
  SubClassOf(:A DataMinCardinality(2 :p xsd:int))
  SubClassOf(:C DataAllValuesFrom(:p2 DatatypeRestriction(xsd:int xsd:minInclusive "0"^^xsd:int xsd:maxInclusive "4"^^xsd:int)))
  SubClassOf(:C DataSomeValuesFrom(:p2 xsd:int))
  SubClassOf(:D DataAllValuesFrom(:p2 DatatypeRestriction(xsd:int xsd:minInclusive "0"^^xsd:int xsd:maxInclusive "4"^^xsd:int)))
)
"#;
    let out = run_km_classify_with_env(
        "nio_overlap_boundary",
        overlap_boundary,
        &[],
        &[("KM_ROUTE", "ht_bridge"), ("KM_BRIDGE_PROGRESS", "1")],
        30,
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("BRIDGE-DATATYPE-GATE: admitted=true"),
        "expected ht_bridge to admit overlap_boundary witness, stderr:\n{stderr}"
    );
    let (cons, unsat, _) = normalized_answer(&out, "nio_overlap_boundary");
    assert!(cons);
    assert_eq!(unsat, BTreeSet::from([":C".to_string()]));

    // 3. Body-sensitive DataOneOf with local forall: auto mode must still get the exact entailment.
    let body_sens = r#"
Prefix(:=<http://example.org/nio_bs#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/nio_bs>
  Declaration(Class(:A))
  Declaration(Class(:B))
  Declaration(DataProperty(:p))
  SubClassOf(:A DataAllValuesFrom(:p DatatypeRestriction(xsd:int xsd:minInclusive "0"^^xsd:int xsd:maxInclusive "4"^^xsd:int)))
  SubClassOf(:A DataMinCardinality(2 :p DatatypeRestriction(xsd:int xsd:minInclusive "0"^^xsd:int xsd:maxInclusive "1"^^xsd:int)))
  SubClassOf(:A DataMaxCardinality(1 :p DataOneOf("0"^^xsd:integer "1"^^xsd:integer "10"^^xsd:integer)))
  SubClassOf(:B DataMinCardinality(2 :p DatatypeRestriction(xsd:int xsd:minInclusive "0"^^xsd:int xsd:maxInclusive "2"^^xsd:int)))
  SubClassOf(:B DataMaxCardinality(1 :p DataOneOf("0"^^xsd:integer "1"^^xsd:integer "10"^^xsd:integer)))
)
"#;
    let out = run_km_classify_with_env("nio_body_sens", body_sens, &[], &[], 30);
    let (cons, unsat, _) = normalized_answer(&out, "nio_body_sens");
    assert!(cons);
    assert_eq!(unsat, BTreeSet::from([":A".to_string()]));
}
