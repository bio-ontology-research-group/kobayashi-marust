//! Regression tests for BioPortal 2.1.1 refusal fixes (agent a69).

use std::collections::{BTreeSet, HashMap, HashSet};
use std::process::{Command, Output, Stdio};
use std::time::{Duration, Instant};

const OWL_THING_NAMES: &[&str] = &["http://www.w3.org/2002/07/owl#Thing", "owl:Thing"];
const OWL_NOTHING_NAMES: &[&str] = &["http://www.w3.org/2002/07/owl#Nothing", "owl:Nothing"];

fn is_top_or_bot(s: &str) -> bool {
    OWL_THING_NAMES.contains(&s) || OWL_NOTHING_NAMES.contains(&s)
}

fn run_km_classify(name: &str, ofn: &str, extra_args: &[&str], timeout_secs: u64) -> Output {
    let dir = std::env::temp_dir().join(format!("km-rel211-bp-a69-{}", std::process::id()));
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
    let extended_query = extra_args.iter().any(|a| {
        matches!(
            *a,
            "--realize" | "--values" | "--different" | "--properties" | "--top" | "--data-properties"
        )
    });
    if !extended_query {
        cmd.env("KM_JSON_GRAPH_EDGES", "1");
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

fn parse_json(out: &Output, name: &str) -> serde_json::Value {
    assert!(
        out.status.success(),
        "{name} failed (status={:?}):\n{}",
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
    serde_json::from_slice(&out.stdout).expect("parse classification JSON")
}

fn normalized_answer(
    out: &Output,
    name: &str,
) -> (bool, BTreeSet<String>, BTreeSet<(String, String)>) {
    let v = parse_json(out, name);
    assert!(v["approximate"].is_null(), "{name} must not be approximate: {v}");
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

/// BioPortal PGHDPROV witness: shared `""^^rdfs:Literal` assertions across
/// properties with `rdfs:Literal` range alongside `DataExactCardinality(1 :dataSource xsd:string)`.
#[test]
fn pghdprov_shared_rdfs_literal_with_disjoint_qualified_exact_cardinality() {
    let witness = r#"Prefix(:=<http://example.org/pghd#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/pghd>
  Declaration(Class(:Entity))
  Declaration(Class(:PGHD))
  Declaration(Class(:Patient))
  Declaration(DataProperty(:dataSource))
  Declaration(DataProperty(:name))
  Declaration(DataProperty(:unit))
  Declaration(DataProperty(:value))
  Declaration(NamedIndividual(:bp1))
  Declaration(NamedIndividual(:pat1))
  DataPropertyDomain(:dataSource :PGHD)
  DataPropertyRange(:dataSource rdfs:Literal)
  DataPropertyRange(:name rdfs:Literal)
  DataPropertyRange(:unit rdfs:Literal)
  DataPropertyRange(:value rdfs:Literal)
  SubClassOf(:PGHD :Entity)
  SubClassOf(:PGHD DataExactCardinality(1 :dataSource xsd:string))
  DisjointClasses(:PGHD :Patient)
  ClassAssertion(:PGHD :bp1)
  ClassAssertion(:Patient :pat1)
  DataPropertyAssertion(:name :bp1 ""^^rdfs:Literal)
  DataPropertyAssertion(:dataSource :bp1 ""^^rdfs:Literal)
  DataPropertyAssertion(:unit :bp1 ""^^rdfs:Literal)
  DataPropertyAssertion(:value :bp1 ""^^rdfs:Literal)
  DataPropertyAssertion(:name :pat1 "")
)"#;

    let out = run_km_classify(
        "pghdprov_witness_lenient",
        witness,
        &["--lenient", "--unknown-datatypes=free"],
        20,
    );
    let (cons, unsat, subs) = normalized_answer(&out, "pghdprov_witness_lenient");
    assert!(cons, "witness must be consistent");
    assert!(unsat.is_empty(), "expected 0 unsat, got {unsat:?}");
    assert!(
        subs.contains(&(":PGHD".to_string(), ":Entity".to_string())),
        "missing (:PGHD, :Entity) in {subs:?}"
    );

    // Strict mode without --unknown-datatypes=free must still reject rdfs:Literal literals.
    let strict = run_km_classify("pghdprov_witness_strict", witness, &[], 20);
    assert_eq!(strict.status.code(), Some(2));
}

/// Soundness regressions for `""^^rdfs:Literal` and disjoint-partition Rule C:
/// every truly inconsistent ontology must return `consistent=false` or honest `rc=3`.
#[test]
fn pghdprov_rdfs_literal_rule_c_soundness_clashes() {
    let unsat_cases: &[(&str, &str)] = &[
        (
            "same_partition_range_and_exact_card_clash",
            r#"Prefix(:=<http://example.org/a69#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a69/c1>
  Declaration(Class(:C))
  Declaration(DataProperty(:p))
  Declaration(DataProperty(:q))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  DataPropertyRange(:p xsd:string)
  SubClassOf(:C DataExactCardinality(1 :p xsd:string))
  ClassAssertion(:C :a)
  DataPropertyAssertion(:p :a "foo"^^xsd:string)
  DataPropertyAssertion(:p :a ""^^rdfs:Literal)
  DataPropertyAssertion(:q :b ""^^rdfs:Literal)
  NegativeDataPropertyAssertion(:q :b "foo"^^xsd:string)
)"#,
        ),
        (
            "unqualified_exact_card_clash",
            r#"Prefix(:=<http://example.org/a69#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a69/c2>
  Declaration(Class(:C))
  Declaration(DataProperty(:p))
  Declaration(DataProperty(:q))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  SubClassOf(:C DataExactCardinality(1 :p))
  ClassAssertion(:C :a)
  DataPropertyAssertion(:p :a "foo"^^xsd:string)
  DataPropertyAssertion(:p :a ""^^rdfs:Literal)
  DataPropertyAssertion(:q :b ""^^rdfs:Literal)
  NegativeDataPropertyAssertion(:q :b "foo"^^xsd:string)
)"#,
        ),
        (
            "disjoint_ranges_on_shared_rdfs_literal_clash",
            r#"Prefix(:=<http://example.org/a69#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a69/c3>
  Declaration(DataProperty(:p))
  Declaration(DataProperty(:q))
  Declaration(NamedIndividual(:a))
  DataPropertyRange(:p xsd:string)
  DataPropertyRange(:q xsd:integer)
  DataPropertyAssertion(:p :a ""^^rdfs:Literal)
  DataPropertyAssertion(:q :a ""^^rdfs:Literal)
)"#,
        ),
        (
            "pos_neg_same_rdfs_literal_clash",
            r#"Prefix(:=<http://example.org/a69#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Ontology(<http://example.org/a69/c4>
  Declaration(DataProperty(:p))
  Declaration(NamedIndividual(:a))
  DataPropertyAssertion(:p :a ""^^rdfs:Literal)
  NegativeDataPropertyAssertion(:p :a ""^^<http://www.w3.org/2000/01/rdf-schema#Literal>)
)"#,
        ),
        (
            "has_value_rdfs_literal_clash",
            r#"Prefix(:=<http://example.org/a69#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Ontology(<http://example.org/a69/c5>
  Declaration(Class(:A))
  Declaration(DataProperty(:p))
  Declaration(NamedIndividual(:a))
  ClassAssertion(:A :a)
  DataPropertyAssertion(:p :a "NULL"^^rdfs:Literal)
  SubClassOf(ObjectIntersectionOf(:A DataHasValue(:p "NULL"^^rdfs:Literal)) owl:Nothing)
)"#,
        ),
    ];

    let modes: &[(&str, &[&str])] = &[
        ("len_cls", &["--lenient", "--unknown-datatypes=free"]),
        ("free_cls", &["--unknown-datatypes=free"]),
        ("len_real", &["--lenient", "--unknown-datatypes=free", "--realize"]),
        ("len_vals", &["--lenient", "--unknown-datatypes=free", "--realize", "--values"]),
    ];

    for &(cname, ofn) in unsat_cases {
        for &(mname, args) in modes {
            let label = format!("a69_{cname}_{mname}");
            let out = run_km_classify(&label, ofn, args, 20);
            if out.status.success() {
                let v = parse_json(&out, &label);
                assert_eq!(
                    v["consistent"].as_bool(),
                    Some(false),
                    "{label} must never return unsound consistent=true: {v}"
                );
                assert!(v["approximate"].is_null(), "{label}: {v}");
            } else {
                assert_eq!(
                    out.status.code(),
                    Some(3),
                    "{label} expected rc=3 refusal, got {:?} stderr={}",
                    out.status,
                    String::from_utf8_lossy(&out.stderr)
                );
            }
        }
    }
}
