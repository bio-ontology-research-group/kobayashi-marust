//! Regression tests for release 2.1.1 BioPortal timeout fixes.
//!
//! 1. **BHO, ADHER_INTCARE_EN, ADHER_INTCARE_SP** (native bridge datatype gate):
//!    - `exact_atomic_datatype_bridge_fragment` rejected existentials whose
//!      datatype partially overlapped a global `DataPropertyRange` on the same
//!      role (e.g. `xsd:integer[>=0]` vs `xsd:int` in BHO; `DataComplementOf(
//!      xsd:integer[>=3])` vs `xsd:integer` in ADHER_INTCARE_EN/SP), even though
//!      `tbox_extension_evidence_exact` and `decimal_cells_exact` already certify
//!      those exact partial overlaps.
//!    - `cell_literals_and_requirement` did not recognize pure-value integral
//!      covers (`[6, 10] -> 6 v ... v 10`) as cover-only values, and
//!      `decimal_cells_exact` subtracted literals from disconnected data-role
//!      groups (e.g. `"1".."6"` from `:Adh_ASRQ_Value` and `"6".."10"` from
//!      `:Adh_MARS-10__Value` subtracted from `:Adh_BMQ__Value`'s `[1, 11]`),
//!      spuriously deferring `ADHER_INTCARE_EN` and `ADHER_INTCARE_SP` to CB.

use std::collections::{BTreeSet, HashMap, HashSet};
use std::process::{Command, Output, Stdio};
use std::time::{Duration, Instant};

const OWL_THING_NAMES: &[&str] = &["http://www.w3.org/2002/07/owl#Thing", "owl:Thing"];
const OWL_NOTHING_NAMES: &[&str] = &["http://www.w3.org/2002/07/owl#Nothing", "owl:Nothing"];

fn is_top_or_bot(s: &str) -> bool {
    OWL_THING_NAMES.contains(&s) || OWL_NOTHING_NAMES.contains(&s)
}

fn run_km_classify(name: &str, ofn: &str, extra_args: &[&str], timeout_secs: u64) -> Output {
    run_km_classify_with_env(name, ofn, extra_args, &[], timeout_secs)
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
fn bho_overlapping_integer_facet_against_int_range_admitted_by_ht_bridge() {
    let ofn = r#"Prefix(:=<http://example.org/bho#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/bho>
  Declaration(Class(:Score))
  Declaration(Class(:ValidScore))
  Declaration(Class(:BadScore))
  Declaration(DataProperty(:has_score))
  FunctionalDataProperty(:has_score)
  DataPropertyRange(:has_score xsd:int)
  SubClassOf(:ValidScore ObjectIntersectionOf(
    DataSomeValuesFrom(:has_score DatatypeRestriction(xsd:integer xsd:minInclusive "-3"^^xsd:integer))
    DataSomeValuesFrom(:has_score DatatypeRestriction(xsd:integer xsd:maxInclusive "45"^^xsd:integer))))
  SubClassOf(:BadScore ObjectIntersectionOf(
    DataSomeValuesFrom(:has_score DatatypeRestriction(xsd:integer xsd:minInclusive "50"^^xsd:integer))
    DataSomeValuesFrom(:has_score DatatypeRestriction(xsd:integer xsd:maxInclusive "45"^^xsd:integer))))
  EquivalentClasses(:Score DataSomeValuesFrom(:has_score DatatypeRestriction(xsd:integer xsd:minInclusive "-10"^^xsd:integer)))
)
"#;
    let out = run_km_classify_with_env(
        "bho_overlap_witness",
        ofn,
        &["--lenient", "--unknown-datatypes=free"],
        &[("KM_ROUTE", "ht_bridge"), ("KM_BRIDGE_PROGRESS", "1")],
        15,
    );
    let (cons, unsat, subs) = normalized_answer(&out, "bho_overlap_witness");
    assert!(cons);
    assert_eq!(
        unsat,
        BTreeSet::from(["http://example.org/bho#BadScore".to_string()])
    );
    assert!(subs.contains(&(
        "http://example.org/bho#ValidScore".to_string(),
        "http://example.org/bho#Score".to_string(),
    )));
}

#[test]
fn adher_intcare_complement_range_overlap_and_cross_group_literals_admitted_by_ht_bridge() {
    let ofn = r#"Prefix(:=<http://example.org/adher#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/adher>
  Declaration(Class(:MAQ))
  Declaration(Class(:SatMAQ))
  Declaration(Class(:UnsatMAQ))
  Declaration(Class(:BMQ))
  Declaration(Class(:SatBMQ))
  Declaration(Class(:UnsatBMQ))
  Declaration(Class(:SatMARS))
  Declaration(Class(:UnsatMARS))
  Declaration(Class(:ASRQ1))
  Declaration(Class(:ASRQ2))
  Declaration(Class(:ASRQ3))
  Declaration(Class(:ASRQ4))
  Declaration(Class(:ASRQ5))
  Declaration(Class(:ASRQ6))
  Declaration(Class(:BadHaynes))
  Declaration(Class(:GoodHaynes))
  Declaration(DataProperty(:maq_val))
  Declaration(DataProperty(:bmq_val))
  Declaration(DataProperty(:mars_val))
  Declaration(DataProperty(:asrq_val))
  Declaration(DataProperty(:haynes_val))

  DataPropertyRange(:maq_val xsd:integer)
  DataPropertyRange(:bmq_val xsd:integer)
  DataPropertyRange(:mars_val xsd:integer)
  DataPropertyRange(:asrq_val xsd:integer)
  DataPropertyRange(:haynes_val DataOneOf("Fail" "Non-Fail"))

  EquivalentClasses(:SatMAQ DataExactCardinality(1 :maq_val DataComplementOf(DatatypeRestriction(xsd:integer xsd:minInclusive "3"^^xsd:integer))))
  EquivalentClasses(:UnsatMAQ DataExactCardinality(1 :maq_val DataIntersectionOf(DataComplementOf(DatatypeRestriction(xsd:integer xsd:minInclusive "4"^^xsd:integer)) DatatypeRestriction(xsd:integer xsd:minInclusive "3"^^xsd:integer))))
  EquivalentClasses(:MAQ ObjectUnionOf(:SatMAQ :UnsatMAQ))

  EquivalentClasses(:SatBMQ DataHasValue(:bmq_val "0"^^xsd:integer))
  EquivalentClasses(:UnsatBMQ DataExactCardinality(1 :bmq_val DataIntersectionOf(DataComplementOf(DatatypeRestriction(xsd:integer xsd:minInclusive "12"^^xsd:integer)) DatatypeRestriction(xsd:integer xsd:minInclusive "1"^^xsd:integer))))
  EquivalentClasses(:BMQ ObjectUnionOf(:SatBMQ :UnsatBMQ))

  EquivalentClasses(:SatMARS DataExactCardinality(1 :mars_val DataIntersectionOf(DataComplementOf(DatatypeRestriction(xsd:integer xsd:minExclusive "10"^^xsd:integer)) DatatypeRestriction(xsd:integer xsd:minInclusive "6"^^xsd:integer))))
  EquivalentClasses(:UnsatMARS DataExactCardinality(1 :mars_val DataComplementOf(DatatypeRestriction(xsd:integer xsd:minInclusive "6"^^xsd:integer))))

  EquivalentClasses(:ASRQ1 DataHasValue(:asrq_val "1"^^xsd:integer))
  EquivalentClasses(:ASRQ2 DataHasValue(:asrq_val "2"^^xsd:integer))
  EquivalentClasses(:ASRQ3 DataHasValue(:asrq_val "3"^^xsd:integer))
  EquivalentClasses(:ASRQ4 DataHasValue(:asrq_val "4"^^xsd:integer))
  EquivalentClasses(:ASRQ5 DataHasValue(:asrq_val "5"^^xsd:integer))
  EquivalentClasses(:ASRQ6 DataHasValue(:asrq_val "6"^^xsd:integer))

  EquivalentClasses(:BadHaynes DataExactCardinality(1 :haynes_val DataOneOf("Non_Fail")))
  EquivalentClasses(:GoodHaynes DataExactCardinality(1 :haynes_val DataOneOf("Fail")))
)
"#;
    let out = run_km_classify_with_env(
        "adher_intcare_witness",
        ofn,
        &["--lenient", "--unknown-datatypes=free"],
        &[("KM_ROUTE", "ht_bridge"), ("KM_BRIDGE_PROGRESS", "1")],
        15,
    );
    let (cons, unsat, subs) = normalized_answer(&out, "adher_intcare_witness");
    assert!(cons);
    assert_eq!(
        unsat,
        BTreeSet::from(["http://example.org/adher#BadHaynes".to_string()])
    );
    assert!(subs.contains(&(
        "http://example.org/adher#SatMAQ".to_string(),
        "http://example.org/adher#MAQ".to_string(),
    )));
    assert!(subs.contains(&(
        "http://example.org/adher#UnsatBMQ".to_string(),
        "http://example.org/adher#BMQ".to_string(),
    )));
}

#[test]
fn overlapping_range_pigeonhole_and_helly_soundness() {
    let ofn = r#"Prefix(:=<http://example.org/sound#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/sound>
  Declaration(Class(:OneValCount2))
  Declaration(Class(:OneValCount1))
  Declaration(Class(:CompOneValCount2))
  Declaration(Class(:HellyEmpty))
  Declaration(Class(:DisjPropTight))
  Declaration(DataProperty(:p))
  Declaration(DataProperty(:q))
  Declaration(DataProperty(:h))
  Declaration(DataProperty(:d1))
  Declaration(DataProperty(:d2))

  DataPropertyRange(:p xsd:nonNegativeInteger)
  SubClassOf(:OneValCount2 DataMinCardinality(2 :p xsd:nonPositiveInteger))
  SubClassOf(:OneValCount1 DataMinCardinality(1 :p xsd:nonPositiveInteger))

  DataPropertyRange(:q DatatypeRestriction(xsd:integer xsd:minInclusive "1"^^xsd:integer xsd:maxInclusive "2"^^xsd:integer))
  SubClassOf(:CompOneValCount2 DataMinCardinality(2 :q DataComplementOf(DatatypeRestriction(xsd:integer xsd:minInclusive "2"^^xsd:integer))))

  FunctionalDataProperty(:h)
  DataPropertyRange(:h DatatypeRestriction(xsd:decimal xsd:minInclusive "1.2"^^xsd:decimal xsd:maxInclusive "3.0"^^xsd:decimal))
  SubClassOf(:HellyEmpty ObjectIntersectionOf(
    DataSomeValuesFrom(:h DatatypeRestriction(xsd:decimal xsd:minInclusive "0.0"^^xsd:decimal xsd:maxInclusive "1.8"^^xsd:decimal))
    DataSomeValuesFrom(:h xsd:integer)))

  DisjointDataProperties(:d1 :d2)
  DataPropertyRange(:d1 DatatypeRestriction(xsd:integer xsd:minInclusive "1"^^xsd:integer xsd:maxInclusive "1"^^xsd:integer))
  DataPropertyRange(:d2 DatatypeRestriction(xsd:integer xsd:minInclusive "1"^^xsd:integer xsd:maxInclusive "1"^^xsd:integer))
  SubClassOf(:DisjPropTight ObjectIntersectionOf(
    DataSomeValuesFrom(:d1 xsd:integer)
    DataSomeValuesFrom(:d2 xsd:integer)))
)
"#;
    let out = run_km_classify(
        "overlapping_range_soundness",
        ofn,
        &["--lenient", "--unknown-datatypes=free"],
        15,
    );
    let (cons, unsat, _) = normalized_answer(&out, "overlapping_range_soundness");
    assert!(cons);
    assert_eq!(
        unsat,
        BTreeSet::from([
            "http://example.org/sound#OneValCount2".to_string(),
            "http://example.org/sound#CompOneValCount2".to_string(),
            "http://example.org/sound#HellyEmpty".to_string(),
            "http://example.org/sound#DisjPropTight".to_string(),
        ])
    );
}
