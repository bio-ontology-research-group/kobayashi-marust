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
        BTreeSet::from([":BadScore".to_string()])
    );
    assert!(subs.contains(&(
        ":ValidScore".to_string(),
        ":Score".to_string(),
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
        BTreeSet::from([":BadHaynes".to_string()])
    );
    assert!(subs.contains(&(
        ":SatMAQ".to_string(),
        ":MAQ".to_string(),
    )));
    assert!(subs.contains(&(
        ":UnsatBMQ".to_string(),
        ":BMQ".to_string(),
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
            ":OneValCount2".to_string(),
            ":CompOneValCount2".to_string(),
            ":HellyEmpty".to_string(),
            ":DisjPropTight".to_string(),
        ])
    );
}

#[test]
fn value_singleton_carrier_never_blocks_distinct_sibling() {
    // Witness s0479_f1_dec_overlap: positiveInteger ∩ [0.0, 1.0) = ∅ => :B ≡ ⊥ =>
    // :A ≡ ⊥ => owl:Thing ⊑ ¬:A ≡ ≥2 :p.decimal[0.5, 1.8), while positiveInteger ∩
    // [0.5, 1.8) = {1} has cardinality 1. Previously node=1 derived value singleton
    // "1" and anywhere-blocked distinct sibling node=2 before node=2 derived "1",
    // hiding the singleton merge clash and returning consistent=true.
    let inconsistent_ofn = r#"Prefix(:=<http://example.org/a70#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a70/s0479>
  Declaration(Class(:A))
  Declaration(Class(:B))
  Declaration(Class(:C))
  Declaration(Class(:D))
  Declaration(ObjectProperty(:r))
  Declaration(DataProperty(:p))
  DataPropertyRange(:p xsd:positiveInteger)
  EquivalentClasses(:A DataMaxCardinality(1 :p DatatypeRestriction(xsd:decimal xsd:minInclusive "0.5"^^xsd:decimal xsd:maxExclusive "1.8"^^xsd:decimal)))
  SubClassOf(:B ObjectIntersectionOf(
    DataMaxCardinality(1 :p DatatypeRestriction(xsd:decimal xsd:minInclusive "0.5"^^xsd:decimal xsd:maxExclusive "1.8"^^xsd:decimal))
    DataMinCardinality(1 :p DatatypeRestriction(xsd:decimal xsd:minInclusive "0.0"^^xsd:decimal xsd:maxExclusive "1.0"^^xsd:decimal))))
  SubClassOf(:C DataMinCardinality(2 :p DatatypeRestriction(xsd:decimal xsd:minExclusive "1.0"^^xsd:decimal xsd:maxInclusive "2.0"^^xsd:decimal)))
  SubClassOf(:D ObjectIntersectionOf(:A :C))
  SubClassOf(:C DataHasValue(:p "255"^^xsd:integer))
  SubClassOf(:A ObjectSomeValuesFrom(:r :B))
  FunctionalObjectProperty(:r)
)
"#;
    for &(label, env) in &[
        ("s0479_default", &[][..]),
        ("s0479_ht_bridge", &[("KM_ROUTE", "ht_bridge")][..]),
    ] {
        let out = run_km_classify_with_env(
            label,
            inconsistent_ofn,
            &["--lenient", "--unknown-datatypes=free"],
            env,
            15,
        );
        let (cons, _, _) = normalized_answer(&out, label);
        assert!(!cons, "{label} must be inconsistent");
    }

    // Two-probe cache-exclusion witness: :OneValue is satisfiable (one carrier of "1"),
    // while :TwoValues requires two distinct carriers of "1" and must remain unsatisfiable
    // even after :OneValue has been probed and cached in the same classification run.
    let cache_ofn = r#"Prefix(:=<http://example.org/a70cache#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a70cache>
  Declaration(Class(:OneValue))
  Declaration(Class(:TwoValues))
  Declaration(DataProperty(:p))
  DataPropertyRange(:p xsd:positiveInteger)
  SubClassOf(:OneValue DataSomeValuesFrom(:p DatatypeRestriction(xsd:decimal xsd:minInclusive "0.5"^^xsd:decimal xsd:maxExclusive "1.8"^^xsd:decimal)))
  SubClassOf(:TwoValues DataMinCardinality(2 :p DatatypeRestriction(xsd:decimal xsd:minInclusive "0.5"^^xsd:decimal xsd:maxExclusive "1.8"^^xsd:decimal)))
)
"#;
    let out = run_km_classify_with_env(
        "value_singleton_cache_exclusion",
        cache_ofn,
        &["--lenient", "--unknown-datatypes=free"],
        &[("KM_ROUTE", "ht_bridge")],
        15,
    );
    let (cons, unsat, _) = normalized_answer(&out, "value_singleton_cache_exclusion");
    assert!(cons);
    assert_eq!(unsat, BTreeSet::from([":TwoValues".to_string()]));

    // Termination witness (s0901_f2_comp_dec pattern): a GCI forcing every
    // individual (including data value nodes) to have DataHasValue(:p "4") must
    // merge the duplicate "4" carrier eagerly instead of unfolding an infinite chain.
    let gci_chain_ofn = r#"Prefix(:=<http://example.org/a70chain#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a70chain>
  Declaration(Class(:A))
  Declaration(Class(:B))
  Declaration(Class(:C))
  Declaration(Class(:D))
  Declaration(DataProperty(:p))
  DataPropertyRange(:p DatatypeRestriction(xsd:integer xsd:minInclusive "0"^^xsd:integer xsd:maxInclusive "5"^^xsd:integer))
  FunctionalDataProperty(:p)
  SubClassOf(:A DataSomeValuesFrom(:p DataComplementOf(xsd:positiveInteger)))
  EquivalentClasses(:B DataMaxCardinality(1 :p DataComplementOf(xsd:positiveInteger)))
  EquivalentClasses(:C ObjectUnionOf(:A :B))
  SubClassOf(:D ObjectIntersectionOf(:A :B))
  SubClassOf(:C DataHasValue(:p "4"^^xsd:integer))
  DisjointClasses(:A :B)
)
"#;
    let out = run_km_classify_with_env(
        "value_singleton_gci_chain_termination",
        gci_chain_ofn,
        &["--lenient", "--unknown-datatypes=free"],
        &[("KM_ROUTE", "ht_bridge")],
        15,
    );
    let (cons, unsat, _) = normalized_answer(&out, "value_singleton_gci_chain_termination");
    assert!(cons);
    assert_eq!(
        unsat,
        BTreeSet::from([":A".to_string(), ":D".to_string()])
    );
}

#[test]
fn oce_exact_cardinality_fast_clash_and_subrole_qualifier_soundness() {
    // Small OCE-like SHQ witness with 8 exact-cardinality periods (=1..=8) and
    // EquivalentClasses, plus fast-clash soundness checks for role hierarchy,
    // qualifier asymmetry, and dependency-directed backtracking under branching.
    let ofn = r#"Prefix(:=<http://example.org/oce#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/oce>
  Declaration(Class(:Atom))
  Declaration(Class(:Shell))
  Declaration(Class(:P1))
  Declaration(Class(:P2))
  Declaration(Class(:P3))
  Declaration(Class(:P4))
  Declaration(Class(:P5))
  Declaration(Class(:P6))
  Declaration(Class(:P7))
  Declaration(Class(:P8))
  Declaration(Class(:H))
  Declaration(Class(:P1AndP8))
  Declaration(Class(:SubSupUnsat))
  Declaration(Class(:SupSubSat))
  Declaration(Class(:QualAtleastUnqualAtmostUnsat))
  Declaration(Class(:UnqualAtleastQualAtmostSat))
  Declaration(Class(:BranchBacktrackSat))
  Declaration(Class(:ZeroVsSomeUnsat))
  Declaration(Class(:ZeroUnqualVsNegAllUnsat))
  Declaration(Class(:ZeroQualVsNegAllSat))
  Declaration(Class(:Ok))
  Declaration(ObjectProperty(:has_shell))
  Declaration(ObjectProperty(:sub_r))
  Declaration(ObjectProperty(:sup_r))

  SubObjectPropertyOf(:sub_r :sup_r)
  DisjointClasses(:P1 :P2 :P3 :P4 :P5 :P6 :P7 :P8)
  EquivalentClasses(:P1 ObjectIntersectionOf(:Atom ObjectExactCardinality(1 :has_shell :Shell)))
  EquivalentClasses(:P2 ObjectIntersectionOf(:Atom ObjectExactCardinality(2 :has_shell :Shell)))
  EquivalentClasses(:P3 ObjectIntersectionOf(:Atom ObjectExactCardinality(3 :has_shell :Shell)))
  EquivalentClasses(:P4 ObjectIntersectionOf(:Atom ObjectExactCardinality(4 :has_shell :Shell)))
  EquivalentClasses(:P5 ObjectIntersectionOf(:Atom ObjectExactCardinality(5 :has_shell :Shell)))
  EquivalentClasses(:P6 ObjectIntersectionOf(:Atom ObjectExactCardinality(6 :has_shell :Shell)))
  EquivalentClasses(:P7 ObjectIntersectionOf(:Atom ObjectExactCardinality(7 :has_shell :Shell)))
  EquivalentClasses(:P8 ObjectIntersectionOf(:Atom ObjectExactCardinality(8 :has_shell :Shell)))

  SubClassOf(:H ObjectIntersectionOf(:Atom ObjectExactCardinality(1 :has_shell :Shell)))
  SubClassOf(:P1AndP8 ObjectIntersectionOf(:P1 :P8))

  SubClassOf(:SubSupUnsat ObjectIntersectionOf(
    ObjectMinCardinality(3 :sub_r :Shell)
    ObjectMaxCardinality(2 :sup_r :Shell)))
  SubClassOf(:SupSubSat ObjectIntersectionOf(
    ObjectMinCardinality(3 :sup_r :Shell)
    ObjectMaxCardinality(2 :sub_r :Shell)))

  SubClassOf(:QualAtleastUnqualAtmostUnsat ObjectIntersectionOf(
    ObjectMinCardinality(3 :has_shell :Shell)
    ObjectMaxCardinality(2 :has_shell)))
  SubClassOf(:UnqualAtleastQualAtmostSat ObjectIntersectionOf(
    ObjectMinCardinality(3 :has_shell)
    ObjectMaxCardinality(2 :has_shell :Shell)))

  SubClassOf(:BranchBacktrackSat ObjectIntersectionOf(
    ObjectMaxCardinality(1 :has_shell :Shell)
    ObjectUnionOf(ObjectMinCardinality(8 :has_shell :Shell) :Ok)))

  SubClassOf(:ZeroVsSomeUnsat ObjectIntersectionOf(
    ObjectMaxCardinality(0 :has_shell :Shell)
    ObjectSomeValuesFrom(:has_shell :Shell)))
  SubClassOf(:ZeroUnqualVsNegAllUnsat ObjectIntersectionOf(
    ObjectMaxCardinality(0 :has_shell)
    ObjectComplementOf(ObjectAllValuesFrom(:has_shell :Shell))))
  SubClassOf(:ZeroQualVsNegAllSat ObjectIntersectionOf(
    ObjectMaxCardinality(0 :has_shell :Shell)
    ObjectComplementOf(ObjectAllValuesFrom(:has_shell :Shell))))
)
"#;
    let out = run_km_classify_with_env(
        "oce_witness",
        ofn,
        &["--lenient", "--unknown-datatypes=free"],
        &[("KM_ROUTE", "ht_bridge")],
        15,
    );
    let (cons, unsat, subs) = normalized_answer(&out, "oce_witness");
    assert!(cons);
    assert_eq!(
        unsat,
        BTreeSet::from([
            ":P1AndP8".to_string(),
            ":SubSupUnsat".to_string(),
            ":QualAtleastUnqualAtmostUnsat".to_string(),
            ":ZeroVsSomeUnsat".to_string(),
            ":ZeroUnqualVsNegAllUnsat".to_string(),
        ])
    );
    assert!(subs.contains(&(":H".to_string(), ":P1".to_string())));
}

#[test]
fn cdmonto_isolated_data_cardinality_threshold_rewrite_and_soundness() {
    // Witness matching CDMONTO's four isolated data-property patterns:
    //  - :bmi (xsd:float range, thresholds 18/25/30, domain :BMI)
    //  - :diastolic (xsd:float range, xsd:int fillers => disjoint from range)
    //  - :formulations (rdfs:Literal range, xsd:string Exact(500) nested inside
    //    DataPropertyDomain, multiple string assertions)
    let cdm_ofn = r#"Prefix(:=<http://example.org/cdm#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/cdm>
  Declaration(Class(:BMI))
  Declaration(Class(:NormalWeight))
  Declaration(Class(:OverWeight))
  Declaration(Class(:UnderWeight))
  Declaration(Class(:BloodPressure))
  Declaration(Class(:HighBP))
  Declaration(Class(:LowBP))
  Declaration(Class(:NoBPValue))
  Declaration(Class(:HasBPAndNoInt))
  Declaration(Class(:Sulfonylureas))
  Declaration(DataProperty(:bmi))
  Declaration(DataProperty(:diastolic))
  Declaration(DataProperty(:formulations))
  Declaration(NamedIndividual(:drug1))
  Declaration(NamedIndividual(:drug2))
  Declaration(NamedIndividual(:drug3))

  DataPropertyDomain(:bmi :BMI)
  DataPropertyRange(:bmi xsd:float)
  SubClassOf(:NormalWeight DataMinCardinality(18 :bmi xsd:float))
  SubClassOf(:NormalWeight DataMaxCardinality(25 :bmi xsd:float))
  SubClassOf(:OverWeight DataMinCardinality(25 :bmi xsd:float))
  SubClassOf(:OverWeight DataMaxCardinality(30 :bmi xsd:float))
  SubClassOf(:UnderWeight DataMaxCardinality(18 :bmi xsd:float))

  DataPropertyDomain(:diastolic :BloodPressure)
  DataPropertyRange(:diastolic xsd:float)
  SubClassOf(:HighBP DataMinCardinality(90 :diastolic xsd:int))
  SubClassOf(:LowBP DataMaxCardinality(60 :diastolic xsd:int))
  SubClassOf(:NoBPValue DataAllValuesFrom(:diastolic xsd:int))
  SubClassOf(:HasBPAndNoInt ObjectIntersectionOf(
    DataSomeValuesFrom(:diastolic xsd:float)
    DataAllValuesFrom(:diastolic xsd:int)))

  DataPropertyDomain(:formulations :Sulfonylureas)
  DataPropertyDomain(:formulations DataExactCardinality(500 :formulations xsd:string))
  DataPropertyAssertion(:formulations :drug1 "5mg tablets")
  DataPropertyAssertion(:formulations :drug2 "10mg tablets")
  DataPropertyAssertion(:formulations :drug3 "20mg tablets")
)
"#;
    let out = run_km_classify(
        "cdmonto_witness",
        cdm_ofn,
        &["--lenient", "--unknown-datatypes=free"],
        15,
    );
    let (cons, unsat, subs) = normalized_answer(&out, "cdmonto_witness");
    assert!(cons);
    assert_eq!(
        unsat,
        BTreeSet::from([":HighBP".to_string(), ":HasBPAndNoInt".to_string()])
    );
    assert!(subs.contains(&(":NormalWeight".to_string(), ":BMI".to_string())));
    assert!(subs.contains(&(":OverWeight".to_string(), ":BMI".to_string())));
    assert!(!subs.contains(&(":UnderWeight".to_string(), ":BMI".to_string())));

    // Soundness check 1: K=2 distinct asserted values merged via SameIndividual
    // violate DataMaxCardinality(1 :p xsd:string). The rewrite must refuse
    // because split point s_2 = 2 <= K = 2.
    let same_ind_ofn = r#"Prefix(:=<http://example.org/cdm_same#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/cdm_same>
  Declaration(Class(:AtMostOne))
  Declaration(DataProperty(:p))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  DataPropertyRange(:p xsd:string)
  SubClassOf(:AtMostOne DataMaxCardinality(1 :p xsd:string))
  ClassAssertion(:AtMostOne :a)
  SameIndividual(:a :b)
  DataPropertyAssertion(:p :a "v1"^^xsd:string)
  DataPropertyAssertion(:p :b "v2"^^xsd:string)
)
"#;
    let out = run_km_classify(
        "cdm_same_ind_unsat",
        same_ind_ofn,
        &["--lenient", "--unknown-datatypes=free"],
        15,
    );
    let (cons, _, _) = normalized_answer(&out, "cdm_same_ind_unsat");
    assert!(!cons, "SameIndividual merging 2 distinct strings must violate Max(1)");

    // Soundness check 2: finite datatype xsd:boolean (|A| = 2). Min(3) is UNSAT
    // and Max(2) is tautological (its complement is UNSAT). Rewrite must refuse
    // when max split point > |A|.
    let bool_ofn = r#"Prefix(:=<http://example.org/cdm_bool#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/cdm_bool>
  Declaration(Class(:Min3Bool))
  Declaration(Class(:NotMax2Bool))
  Declaration(Class(:Exact2Bool))
  Declaration(DataProperty(:b))
  DataPropertyRange(:b xsd:boolean)
  SubClassOf(:Min3Bool DataMinCardinality(3 :b xsd:boolean))
  SubClassOf(:NotMax2Bool ObjectComplementOf(DataMaxCardinality(2 :b xsd:boolean)))
  SubClassOf(:Exact2Bool DataExactCardinality(2 :b xsd:boolean))
)
"#;
    let out = run_km_classify(
        "cdm_bool_finite",
        bool_ofn,
        &["--lenient", "--unknown-datatypes=free"],
        15,
    );
    let (cons, unsat, _) = normalized_answer(&out, "cdm_bool_finite");
    assert!(cons);
    assert_eq!(
        unsat,
        BTreeSet::from([":Min3Bool".to_string(), ":NotMax2Bool".to_string()])
    );

    // Soundness check 3: strict sub-range A = xsd:string ⊊ rdfs:Literal = R
    // with an integer assertion (outside A, inside R): consistent with Max(0 :p xsd:string)
    // yet triggers DataPropertyDomain(:p :Dom).
    let subrange_ofn = r#"Prefix(:=<http://example.org/cdm_sub#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/cdm_sub>
  Declaration(Class(:Dom))
  Declaration(Class(:NoString))
  Declaration(Class(:BadCombo))
  Declaration(DataProperty(:p))
  Declaration(NamedIndividual(:intInd))
  DataPropertyDomain(:p :Dom)
  SubClassOf(:NoString DataMaxCardinality(0 :p xsd:string))
  SubClassOf(:BadCombo ObjectIntersectionOf(
    DataExactCardinality(5 :p xsd:string)
    DataMaxCardinality(0 :p xsd:string)))
  ClassAssertion(:NoString :intInd)
  DataPropertyAssertion(:p :intInd "42"^^xsd:integer)
)
"#;
    let out = run_km_classify(
        "cdm_subrange_non_a_assertion",
        subrange_ofn,
        &["--lenient", "--unknown-datatypes=free"],
        15,
    );
    let (cons, unsat, _) = normalized_answer(&out, "cdm_subrange_non_a_assertion");
    assert!(cons);
    assert_eq!(unsat, BTreeSet::from([":BadCombo".to_string()]));
}
