//! Regression tests for release 2.1.1 fixes rebased onto v2.1.1 (agent a71b).

use std::collections::{BTreeSet, HashMap, HashSet};
use std::process::{Command, Output, Stdio};
use std::time::{Duration, Instant};

const OWL_THING_NAMES: &[&str] = &["http://www.w3.org/2002/07/owl#Thing", "owl:Thing"];
const OWL_NOTHING_NAMES: &[&str] = &["http://www.w3.org/2002/07/owl#Nothing", "owl:Nothing"];

fn is_top_or_bot(s: &str) -> bool {
    OWL_THING_NAMES.contains(&s) || OWL_NOTHING_NAMES.contains(&s)
}

fn run_km_classify(name: &str, ofn: &str, extra_args: &[&str], timeout_secs: u64) -> Output {
    let dir = std::env::temp_dir().join(format!("km-rel211-bp-a71-{}", std::process::id()));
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

fn parse_closure(stdout: &[u8]) -> (bool, BTreeSet<String>, BTreeSet<(String, String)>) {
    let v: serde_json::Value = serde_json::from_slice(stdout).expect("parse km JSON output");
    let consistent = v["consistent"].as_bool().expect("consistent bool");
    let unsat: BTreeSet<String> = v["unsatisfiable"]
        .as_array()
        .map(|arr| {
            arr.iter()
                .filter_map(|x| x.as_str().map(str::to_owned))
                .filter(|c| !is_top_or_bot(c))
                .collect()
        })
        .unwrap_or_default();
    let mut adj: HashMap<String, Vec<String>> = HashMap::new();
    let mut nodes: HashSet<String> = HashSet::new();
    if let Some(arr) = v["subsumptions"].as_array() {
        for pair in arr {
            if let Some(items) = pair.as_array() {
                if items.len() == 2 {
                    if let (Some(a), Some(b)) = (items[0].as_str(), items[1].as_str()) {
                        if !is_top_or_bot(a)
                            && !is_top_or_bot(b)
                            && a != b
                            && !unsat.contains(a)
                            && !unsat.contains(b)
                        {
                            adj.entry(a.to_owned()).or_default().push(b.to_owned());
                            nodes.insert(a.to_owned());
                            nodes.insert(b.to_owned());
                        }
                    }
                }
            }
        }
    }
    let mut closure = BTreeSet::new();
    for start in nodes {
        let mut seen = HashSet::from([start.clone()]);
        let mut stack = vec![start.clone()];
        while let Some(cur) = stack.pop() {
            for next in adj.get(&cur).into_iter().flatten() {
                if seen.insert(next.clone()) {
                    stack.push(next.clone());
                }
            }
        }
        seen.remove(&start);
        for sup in seen {
            closure.insert((start.clone(), sup));
        }
    }
    (consistent, unsat, closure)
}

/// Strict OWL 2 DL witness for the `elcomplete.rs` `CertMode::Repair` merge
/// closure defect (`F4_02_0443_lit`), present on released `v2.1.1` without F4:
/// `:p ≡ :q ≡ :r`, `Range(:p xsd:integer)`, `:B ⊑ >=1 :r rdfs:Literal` and
/// `:B ≡ =0 :r rdfs:Literal` force `:B ⊑ ⊥`, hence every individual has a
/// `:q`-value in `xsd:integer`, so `:D ≡ ∃:q.xsd:integer ≡ owl:Thing` and
/// `:A ⊑ :D`, `:C ⊑ :D`. Without redirecting post-merge NF3 edges onto their
/// union-find representatives and re-closing under EL++ before re-syncing
/// witness mirrors, `elc` repair falsely certifies `subs = []`.
#[test]
fn elcomplete_repair_merge_f4_02_0443_strict_witness() {
    let ofn = r#"
Prefix(:=<http://example.org/t#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/t>
  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C)) Declaration(Class(:D))
  Declaration(DataProperty(:p)) Declaration(DataProperty(:q)) Declaration(DataProperty(:r))
  EquivalentDataProperties(:p :q)
  SubDataPropertyOf(:q :r)
  SubDataPropertyOf(:r :p)
  DataPropertyRange(:q rdfs:Literal)
  DataPropertyRange(:p xsd:integer)
  SubClassOf(:B DataMinCardinality(1 :r rdfs:Literal))
  EquivalentClasses(:B DataExactCardinality(0 :r rdfs:Literal))
  EquivalentClasses(:D DataSomeValuesFrom(:q xsd:integer))
  SubClassOf(:D DataMaxCardinality(1 :q rdfs:Literal))
)
"#;
    for (tag, args) in [
        ("strict", &[][..]),
        ("lenient", &["--lenient", "--unknown-datatypes=free"][..]),
    ] {
        let out = run_km_classify(&format!("elc_repair_f4_02_0443_{tag}"), ofn, args, 30);
        assert!(
            out.status.success(),
            "{tag}: expected rc=0, got {:?}\nstderr:\n{}",
            out.status.code(),
            String::from_utf8_lossy(&out.stderr)
        );
        let (consistent, unsat, closure) = parse_closure(&out.stdout);
        assert!(consistent, "{tag}: witness must be consistent");
        assert_eq!(
            unsat,
            BTreeSet::from([":B".to_string()]),
            "{tag}: expected only :B unsat, got {unsat:?}"
        );
        assert!(
            closure.contains(&(":A".to_string(), ":D".to_string())),
            "{tag}: missing :A <= :D; got {closure:?}"
        );
        assert!(
            closure.contains(&(":C".to_string(), ":D".to_string())),
            "{tag}: missing :C <= :D; got {closure:?}"
        );
    }
}

/// Witness for BioPortal `AIDENTIFYAGE`:
/// `DataPropertyRange(:p xsd:date)` combined with `DataExactCardinality(1 :p xsd:date)`
/// and `DataMaxCardinality(1 :q xsd:date)` (with `DataPropertyRange(:q xsd:date)`),
/// alongside `SameIndividual`, closed `ObjectOneOf`, an idle `DLSafeRule`, and
/// a private `xsd:time` exact cardinality (handled by `private_data_expr`).
/// Under `--unknown-datatypes=free`, Lemma 1 simplifies range-implied `xsd:date`
/// fillers to `rdfs:Literal`, allowing `free_datatypes` to eliminate `xsd:date`
/// so `ht_bridge` classifies the ontology directly instead of deferring to CB.
#[test]
fn aidentifyage_range_implied_free_datatype_witness() {
    let ofn = r#"
Prefix(:=<urn:rel211:aidentifyage#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<urn:rel211:aidentifyage>
  Declaration(Datatype(xsd:date))
  Declaration(Datatype(xsd:time))
  Declaration(Class(:Role))
  Declaration(Class(:Exam))
  Declaration(Class(:DatedExam))
  Declaration(Class(:Report))
  Declaration(Class(:Status))
  Declaration(ObjectProperty(:bearerOf))
  Declaration(ObjectProperty(:hasRole))
  Declaration(DataProperty(:examDate))
  Declaration(DataProperty(:examTime))
  Declaration(DataProperty(:ageDate))
  Declaration(DataProperty(:birthDate))
  Declaration(NamedIndividual(:s1))
  Declaration(NamedIndividual(:s2))
  Declaration(NamedIndividual(:t1))
  Declaration(NamedIndividual(:t2))

  EquivalentClasses(:Status ObjectOneOf(:s1 :s2))
  SameIndividual(:t1 :t2)
  DifferentIndividuals(:s1 :s2)

  SubObjectPropertyOf(:hasRole :bearerOf)
  DLSafeRule(
    Body(ObjectPropertyAtom(:bearerOf Variable(<urn:v#e>) Variable(<urn:v#d>))
         ClassAtom(:Role Variable(<urn:v#d>)))
    Head(ObjectPropertyAtom(:hasRole Variable(<urn:v#e>) Variable(<urn:v#d>)))
  )

  DataPropertyRange(:examDate xsd:date)
  DataPropertyRange(:ageDate xsd:date)
  DataPropertyRange(:birthDate xsd:date)
  SubClassOf(:DatedExam DataExactCardinality(1 :examDate xsd:date))
  SubClassOf(:DatedExam DataExactCardinality(1 :examTime xsd:time))
  SubClassOf(:Report DataMaxCardinality(1 :ageDate xsd:date))
  SubClassOf(DataExactCardinality(1 :examDate rdfs:Literal) :Exam)
  SubClassOf(:DatedExam DataExactCardinality(1 :birthDate xsd:dateTime))
)
"#;
    let out = run_km_classify(
        "aidentifyage_witness",
        ofn,
        &["--lenient", "--unknown-datatypes=free"],
        30,
    );
    assert!(
        out.status.success(),
        "expected rc=0, got {:?}\nstderr:\n{}",
        out.status.code(),
        String::from_utf8_lossy(&out.stderr)
    );
    let (consistent, unsat, closure) = parse_closure(&out.stdout);
    assert!(consistent);
    assert!(unsat.is_empty(), "unexpected unsat: {unsat:?}");
    assert!(
        closure.contains(&(":DatedExam".to_string(), ":Exam".to_string())),
        "expected :DatedExam <= :Exam via range-implied DataExactCardinality(1 :examDate xsd:date); got {closure:?}"
    );
}

