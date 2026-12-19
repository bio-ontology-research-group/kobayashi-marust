//! Regression tests for the two 2.1.0 BioPortal regressions against 2.0.2j:
//!
//! 1. **ARCONTOLOGY** (first bad commit `346bfc0b3`):
//!    Merge phase 5 (`u15.rs`) unconditionally reactivated every individual
//!    blocked by `from_ancestor` when relocating `from_ancestor -> child` onto
//!    a nominal `merge_into`. Combined with a missing
//!    `set_blocking_individual_node(blocker_node)` write (`u20.rs`), quadratic
//!    dedup over irrelevant `ObjectHasValue` (`CCSOME`) entries in
//!    `optimized_blocking_blocker_role_restrictions` (`u19.rs`), and an
//!    unrelated global `FunctionalDataProperty(:hasValue)`, ontologies with
//!    large `ObjectHasValue` collections on a cyclic class blew up in blocking
//!    retests and failed in HT.
//!
//! 2. **SITBAC** (first bad commit `b1f47997c`, merged at `48561881c`):
//!    `idle_rules::encode_sandwich` fell back to `.unwrap_or(&of_rule[0])`
//!    even when every body predicate of a rule was already asserted on named
//!    individuals (making the `strong` ontology provably trivially
//!    inconsistent), while still running `weak = O \ R` first. When `O` had
//!    foreign datatype assertions (`xsd:date`) referenced by rules, `weak`
//!    bypassed rule-free lenient data passes under `TrustedRewrite`, deferred
//!    out of `ht_bridge` at the datatype gate, and hit a $k^8$ Cartesian
//!    product in CB on `ObjectMaxCardinality(4 ...)`.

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
    let dir = std::env::temp_dir().join(format!("km-rel210-bp-{}", std::process::id()));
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

/// Normalize a classification JSON into `(consistent, unsat, transitive_subsumptions)`,
/// excluding `owl:Thing`, `owl:Nothing`, reflexive pairs, and unsatisfiable subjects.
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
fn arcontology_nominal_merge_relocation_blocking_with_functional_data_property() {
    let mut lines = vec![
        "Prefix(:=<http://example.org/arcw#>)".to_string(),
        "Prefix(owl:=<http://www.w3.org/2002/07/owl#>)".to_string(),
        "Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)".to_string(),
        "Ontology(<http://example.org/arcw>".to_string(),
        "Declaration(Class(:Col))".to_string(),
        "Declaration(Class(:Feature))".to_string(),
        "Declaration(Class(:Obj))".to_string(),
        "Declaration(Class(:Proc))".to_string(),
        "Declaration(Class(:Member))".to_string(),
        "Declaration(Class(:HasMember))".to_string(),
        "Declaration(ObjectProperty(:hasItem))".to_string(),
        "Declaration(ObjectProperty(:isItemIn))".to_string(),
        "Declaration(ObjectProperty(:isFeatureOf))".to_string(),
        "Declaration(ObjectProperty(:hasPart))".to_string(),
        "Declaration(DataProperty(:hasValue))".to_string(),
        "InverseObjectProperties(:hasItem :isItemIn)".to_string(),
        "TransitiveObjectProperty(:hasPart)".to_string(),
        "ReflexiveObjectProperty(:hasPart)".to_string(),
        "FunctionalDataProperty(:hasValue)".to_string(),
        "SubClassOf(:Col :Feature)".to_string(),
        "SubClassOf(:Col ObjectAllValuesFrom(:hasItem owl:Thing))".to_string(),
        "SubClassOf(:Feature ObjectSomeValuesFrom(:isFeatureOf ObjectUnionOf(:Obj :Proc)))"
            .to_string(),
        "SubClassOf(:Feature ObjectAllValuesFrom(:hasPart :Feature))".to_string(),
        "SubClassOf(ObjectSomeValuesFrom(:hasItem :Member) :HasMember)".to_string(),
        "DisjointClasses(:Obj :Proc)".to_string(),
    ];
    for i in 0..80 {
        lines.push(format!("Declaration(NamedIndividual(:item_{i}))"));
        lines.push(format!(
            "ClassAssertion(ObjectSomeValuesFrom(:isItemIn :Col) :item_{i})"
        ));
        lines.push(format!(
            "SubClassOf(:Col ObjectHasValue(:hasItem :item_{i}))"
        ));
        lines.push(format!(
            "DataPropertyAssertion(:hasValue :item_{i} \"v{i}\"^^xsd:string)"
        ));
    }
    lines.push("ClassAssertion(:Member :item_0)".to_string());
    lines.push(")".to_string());
    let ofn = lines.join("\n") + "\n";

    let out = run_km_classify(
        "arcontology_witness",
        &ofn,
        &["--lenient", "--unknown-datatypes=free"],
        30,
    );
    let (consistent, unsat, subs) = normalized_answer(&out, "arcontology_witness");
    assert!(consistent);
    assert!(unsat.is_empty(), "unexpected unsat: {unsat:?}");
    let expected: BTreeSet<(String, String)> = [
        (":Col".to_string(), ":Feature".to_string()),
        (":Col".to_string(), ":HasMember".to_string()),
    ]
    .into_iter()
    .collect();
    assert_eq!(subs, expected);
}

#[test]
fn arcontology_relocation_guard_keeps_atmost_on_nominal_sound() {
    let mut lines = vec![
        "Prefix(:=<http://example.org/arcguard#>)".to_string(),
        "Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)".to_string(),
        "Ontology(<http://example.org/arcguard>".to_string(),
        "Declaration(Class(:Base))".to_string(),
        "Declaration(Class(:Tag0))".to_string(),
        "Declaration(Class(:Tag1))".to_string(),
        "Declaration(Class(:Cycle0))".to_string(),
        "Declaration(Class(:Cycle1))".to_string(),
        "Declaration(ObjectProperty(:hasItem))".to_string(),
        "Declaration(ObjectProperty(:isItemIn))".to_string(),
        "Declaration(ObjectProperty(:step))".to_string(),
        "Declaration(DataProperty(:hasValue))".to_string(),
        "InverseObjectProperties(:hasItem :isItemIn)".to_string(),
        "FunctionalDataProperty(:hasValue)".to_string(),
        "DisjointClasses(:Tag0 :Tag1)".to_string(),
        "SubClassOf(:Cycle0 ObjectIntersectionOf(:Base :Tag0 ObjectSomeValuesFrom(:step :Cycle1)))"
            .to_string(),
        "SubClassOf(:Cycle1 ObjectIntersectionOf(:Base :Tag1 ObjectSomeValuesFrom(:step :Cycle0)))"
            .to_string(),
    ];
    for i in 0..8 {
        lines.push(format!("Declaration(NamedIndividual(:item_{i}))"));
        lines.push(format!(
            "SubClassOf(:Base ObjectHasValue(:hasItem :item_{i}))"
        ));
        lines.push(format!(
            "DataPropertyAssertion(:hasValue :item_{i} \"v{i}\"^^xsd:string)"
        ));
    }
    lines.push("ClassAssertion(ObjectMaxCardinality(1 :isItemIn :Base) :item_0)".to_string());
    lines.push(")".to_string());
    let ofn = lines.join("\n") + "\n";

    let out = run_km_classify("arcontology_soundness_guard", &ofn, &[], 30);
    let (consistent, unsat, subs) = normalized_answer(&out, "arcontology_soundness_guard");
    assert!(consistent);
    let expected_unsat: BTreeSet<String> = [":Cycle0".to_string(), ":Cycle1".to_string()]
        .into_iter()
        .collect();
    assert_eq!(unsat, expected_unsat);
    assert!(subs.is_empty(), "unexpected subs: {subs:?}");
}

fn count_block_tests(out: &Output) -> usize {
    String::from_utf8_lossy(&out.stderr)
        .lines()
        .filter(|line| line.contains("BLOCK-SEARCH"))
        .count()
}

fn parse_json(out: &Output, name: &str) -> serde_json::Value {
    assert!(
        out.status.success(),
        "{name} failed (status={:?}):\nstdout={}\nstderr={}",
        out.status,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    serde_json::from_slice(&out.stdout).expect("parse classification JSON")
}

#[test]
fn arcontology_relocation_retest_counts_skipped_vs_not_skipped() {
    let build = |atmost_bound: Option<usize>| -> String {
        let mut lines = vec![
            "Prefix(:=<http://example.org/arcretest#>)".to_string(),
            "Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)".to_string(),
            "Ontology(<http://example.org/arcretest>".to_string(),
            "Declaration(Class(:Base))".to_string(),
            "Declaration(Class(:Tag0))".to_string(),
            "Declaration(Class(:Tag1))".to_string(),
            "Declaration(Class(:Cycle0))".to_string(),
            "Declaration(Class(:Cycle1))".to_string(),
            "Declaration(ObjectProperty(:hasItem))".to_string(),
            "Declaration(ObjectProperty(:isItemIn))".to_string(),
            "Declaration(ObjectProperty(:step))".to_string(),
            "Declaration(DataProperty(:hasValue))".to_string(),
            "InverseObjectProperties(:hasItem :isItemIn)".to_string(),
            "FunctionalDataProperty(:hasValue)".to_string(),
            "DisjointClasses(:Tag0 :Tag1)".to_string(),
            "SubClassOf(:Cycle0 ObjectIntersectionOf(:Base :Tag0 ObjectSomeValuesFrom(:step :Cycle1)))"
                .to_string(),
            "SubClassOf(:Cycle1 ObjectIntersectionOf(:Base :Tag1 ObjectSomeValuesFrom(:step :Cycle0)))"
                .to_string(),
        ];
        for i in 0..24 {
            lines.push(format!("Declaration(NamedIndividual(:item_{i}))"));
            lines.push(format!("SubClassOf(:Base ObjectHasValue(:hasItem :item_{i}))"));
            lines.push(format!(
                "DataPropertyAssertion(:hasValue :item_{i} \"v{i}\"^^xsd:string)"
            ));
        }
        if let Some(bound) = atmost_bound {
            lines.push(format!(
                "ClassAssertion(ObjectMaxCardinality({bound} :isItemIn :Base) :item_0)"
            ));
        }
        lines.push(")".to_string());
        lines.join("\n") + "\n"
    };

    // Skipped side (proven invariant): low BLOCK-SEARCH count, Cycle0/Cycle1 satisfiable.
    let out_skipped = run_km_classify_with_env(
        "retest_skipped",
        &build(None),
        &[],
        &[("KM_HT_BLOCK_TEST_TRACE", "1"), ("KM_ROUTE", "ht_bridge")],
        30,
    );
    let (cons_s, unsat_s, _) = normalized_answer(&out_skipped, "retest_skipped");
    assert!(cons_s && unsat_s.is_empty(), "invariant side must stay satisfiable");
    let count_skipped = count_block_tests(&out_skipped);

    // Not-skipped side (satisfiable at-most on nominal triggers M1 guard without early clash):
    // strictly more BLOCK-SEARCH re-tests while keeping the same satisfiable answer.
    let out_not_skipped = run_km_classify_with_env(
        "retest_not_skipped",
        &build(Some(10)),
        &[],
        &[("KM_HT_BLOCK_TEST_TRACE", "1"), ("KM_ROUTE", "ht_bridge")],
        30,
    );
    let (cons_ns, unsat_ns, _) = normalized_answer(&out_not_skipped, "retest_not_skipped");
    assert!(cons_ns && unsat_ns.is_empty(), "satisfiable at-most(10) side must stay satisfiable");
    let count_not_skipped = count_block_tests(&out_not_skipped);

    // Soundness side (at-most 1 on nominal forces merge clash on Cycle0/Cycle1).
    let out_unsat = run_km_classify_with_env(
        "retest_unsat",
        &build(Some(1)),
        &[],
        &[("KM_ROUTE", "ht_bridge")],
        30,
    );
    let (cons_u, unsat_u, _) = normalized_answer(&out_unsat, "retest_unsat");
    assert!(cons_u);
    assert_eq!(
        unsat_u,
        [":Cycle0".to_string(), ":Cycle1".to_string()].into_iter().collect(),
        "at-most(1) on nominal must prove Cycle0/Cycle1 unsatisfiable"
    );
    assert!(
        count_skipped > 0 && count_skipped < 500,
        "proven-invariant relocation should exercise blocking with low BLOCK-SEARCH count (got {count_skipped})"
    );
    assert!(
        count_not_skipped > count_skipped,
        "at-most on nominal must trigger more BLOCK-SEARCH re-tests (not_skipped={count_not_skipped} <= skipped={count_skipped})"
    );
}

#[test]
fn blocker1_dmdsont_inconsistent_in_all_modes() {
    let ofn = r#"Prefix(:=<http://km-benchmark.example/bioportal-DMDSONT#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)
Prefix(xml:=<http://www.w3.org/XML/1998/namespace>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Ontology(<http://km-benchmark.example/bioportal-DMDSONT>
Declaration(Class(<http://www.semanticweb.org/begum/ontologies/2018/10/untitled-ontology-6#Patient>))
Declaration(DataProperty(<http://www.semanticweb.org/begum/ontologies/2018/10/untitled-ontology-6#WaistCircumferencePoint>))
Declaration(DataProperty(<http://www.semanticweb.org/begum/ontologies/2018/10/untitled-ontology-6#hasHeight>))
Declaration(DataProperty(<http://www.semanticweb.org/begum/ontologies/2018/10/untitled-ontology-6#hasIdealWeight_MAX>))
Declaration(AnnotationProperty(<http://swrl.stanford.edu/ontologies/3.3/swrla.owl#isRuleEnabled>))
DataPropertyRange(<http://www.semanticweb.org/begum/ontologies/2018/10/untitled-ontology-6#WaistCircumferencePoint> xsd:double)
ClassAssertion(<http://www.semanticweb.org/begum/ontologies/2018/10/untitled-ontology-6#Patient> <http://www.semanticweb.org/begum/ontologies/2018/10/untitled-ontology-6#Patient_2>)
DataPropertyAssertion(<http://www.semanticweb.org/begum/ontologies/2018/10/untitled-ontology-6#WaistCircumferencePoint> <http://www.semanticweb.org/begum/ontologies/2018/10/untitled-ontology-6#Patient_2> "4.0"^^xsd:float)
DataPropertyAssertion(<http://www.semanticweb.org/begum/ontologies/2018/10/untitled-ontology-6#hasHeight> <http://www.semanticweb.org/begum/ontologies/2018/10/untitled-ontology-6#Patient_2> "175.0"^^xsd:double)
DLSafeRule(Annotation(<http://swrl.stanford.edu/ontologies/3.3/swrla.owl#isRuleEnabled> "true"^^xsd:boolean) Annotation(rdfs:comment "IDEAL WEIGHT MAX") Annotation(rdfs:label "IDEAL WEIGHT MAX") Body(ClassAtom(<http://www.semanticweb.org/begum/ontologies/2018/10/untitled-ontology-6#Patient> Variable(<http://www.semanticweb.org/begum/ontologies/2018/10/untitled-ontology-6#p>)) DataPropertyAtom(<http://www.semanticweb.org/begum/ontologies/2018/10/untitled-ontology-6#hasHeight> Variable(<http://www.semanticweb.org/begum/ontologies/2018/10/untitled-ontology-6#p>) Variable(<http://www.semanticweb.org/begum/ontologies/2018/10/untitled-ontology-6#h>)) BuiltInAtom(<http://swrl.stanford.edu/ontologies/built-ins/3.4/swrlm.owl#eval> Variable(<http://www.semanticweb.org/begum/ontologies/2018/10/untitled-ontology-6#ideal>) "(25.0*(pow(h, 2)))/10000" Variable(<http://www.semanticweb.org/begum/ontologies/2018/10/untitled-ontology-6#h>))) Head(DataPropertyAtom(<http://www.semanticweb.org/begum/ontologies/2018/10/untitled-ontology-6#hasIdealWeight_MAX> Variable(<http://www.semanticweb.org/begum/ontologies/2018/10/untitled-ontology-6#p>) Variable(<http://www.semanticweb.org/begum/ontologies/2018/10/untitled-ontology-6#ideal>))))
)
"#;
    let modes: &[(&str, &[&str])] = &[
        ("dmdsont_strict_cls", &[]),
        ("dmdsont_lenient_cls", &["--lenient", "--unknown-datatypes=free"]),
        ("dmdsont_strict_realize", &["--realize"]),
        ("dmdsont_lenient_realize", &["--lenient", "--unknown-datatypes=free", "--realize"]),
        ("dmdsont_lenient_values", &["--lenient", "--unknown-datatypes=free", "--realize", "--values"]),
    ];
    for &(label, args) in modes {
        let out = run_km_classify(label, ofn, args, 30);
        let v = parse_json(&out, label);
        assert_eq!(v["consistent"].as_bool(), Some(false), "{label}: {v}");
        assert!(v["approximate"].is_null(), "{label}: unexpected approximate: {v}");
        assert_eq!(v["dropped"].as_u64().unwrap_or(0), 0, "{label}: {v}");
    }
}

#[test]
fn blocker1_asserted_rules_o_minus_r_inconsistent_and_minor1_dt_notes() {
    // O \ R inconsistent via free-datatype shared-literal clash (caught by
    // rule-independent data_abox precheck even with an unsupported BuiltInAtom).
    let ofn_dt = r#"Prefix(:=<http://example.org/b1dt#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/b1dt>
Declaration(Class(:A))
Declaration(Class(:C))
Declaration(DataProperty(:dp))
Declaration(NamedIndividual(:a))
ClassAssertion(:A :a)
DataPropertyAssertion(:dp :a "2020-01-01"^^xsd:date)
NegativeDataPropertyAssertion(:dp :a "2020-01-01"^^<http://www.w3.org/2001/XMLSchema#date>)
DLSafeRule(Body(ClassAtom(:A Variable(:x)) BuiltInAtom(<http://example.org/bi#eval> Variable(:x))) Head(ClassAtom(:C Variable(:x))))
)
"#;
    let out = run_km_classify(
        "b1_o_minus_r_free_dt",
        ofn_dt,
        &["--lenient", "--unknown-datatypes=free"],
        30,
    );
    let v = parse_json(&out, "b1_o_minus_r_free_dt");
    assert_eq!(v["consistent"].as_bool(), Some(false), "{v}");
    assert!(v["approximate"].is_null(), "{v}");

    // MINOR #1: rule-free free_datatypes note must be published when idle_rules succeeds.
    let ofn_note = r#"Prefix(:=<http://example.org/m1note#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/m1note>
Declaration(Class(:Dormant))
Declaration(Class(:Out))
Declaration(DataProperty(:dp))
Declaration(NamedIndividual(:a))
FunctionalDataProperty(:dp)
DataPropertyAssertion(:dp :a "2020-01-01"^^xsd:date)
DLSafeRule(Body(ClassAtom(:Dormant Variable(:x)) DataPropertyAtom(:dp Variable(:x) Variable(:v))) Head(ClassAtom(:Out Variable(:x))))
)
"#;
    let out = run_km_classify(
        "minor1_dt_note",
        ofn_note,
        &["--lenient", "--unknown-datatypes=free"],
        30,
    );
    let v = parse_json(&out, "minor1_dt_note");
    assert_eq!(v["consistent"].as_bool(), Some(true), "{v}");
    let notes: Vec<&str> = v["lenient"]
        .as_array()
        .map(|a| a.iter().filter_map(|x| x.as_str()).collect())
        .unwrap_or_default();
    assert!(
        notes.iter().any(|n| n.contains("outside OWL 2")),
        "expected free_datatypes lenient note to be published, got {notes:?}"
    );
}

#[test]
fn older1_ht_bridge_reflexive_equiv_is_complete() {
    let ofn_nom = r#"Prefix(:=<http://example.org/arc#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/arc/min>
Declaration(Class(:Col))
Declaration(Class(:Col2))
Declaration(Class(:A))
Declaration(Class(:B))
Declaration(ObjectProperty(:p))
Declaration(ObjectProperty(:q))
Declaration(NamedIndividual(:n0))
InverseObjectProperties(:p :q)
ReflexiveObjectProperty(:p)
ClassAssertion(ObjectSomeValuesFrom(:p :Col) :n0)
SubClassOf(:Col2 :Col)
SubClassOf(:Col ObjectSomeValuesFrom(:p :Col))
DisjointClasses(:A :B)
EquivalentClasses(:A ObjectIntersectionOf(:Col ObjectSomeValuesFrom(:p :Col2)))
)
"#;
    let expected: BTreeSet<(String, String)> = [
        (":A".to_string(), ":Col".to_string()),
        (":Col2".to_string(), ":A".to_string()),
        (":Col2".to_string(), ":Col".to_string()),
    ]
    .into_iter()
    .collect();

    for &(label, args, env) in &[
        ("older1_strict", &[][..], &[][..]),
        ("older1_ht_bridge", &[][..], &[("KM_ROUTE", "ht_bridge")][..]),
        ("older1_lenient", &["--lenient", "--unknown-datatypes=free"][..], &[][..]),
        ("older1_realize", &["--realize"][..], &[][..]),
    ] {
        let out = run_km_classify_with_env(label, ofn_nom, args, env, 30);
        let (cons, unsat, subs) = normalized_answer(&out, label);
        assert!(cons, "{label}: expected consistent");
        assert!(unsat.is_empty(), "{label}: unexpected unsat {unsat:?}");
        assert_eq!(subs, expected, "{label}: missing :Col2 <= :A");
    }

    // Nominal-free TBox variant (directly introduced in e0b1cb337).
    let ofn_tbox = ofn_nom
        .replace("Declaration(NamedIndividual(:n0))\n", "")
        .replace("ClassAssertion(ObjectSomeValuesFrom(:p :Col) :n0)\n", "");
    let out = run_km_classify_with_env(
        "older1_tbox_ht_bridge",
        &ofn_tbox,
        &[],
        &[("KM_ROUTE", "ht_bridge")],
        30,
    );
    let (cons, unsat, subs) = normalized_answer(&out, "older1_tbox_ht_bridge");
    assert!(cons && unsat.is_empty());
    assert_eq!(subs, expected);
}

#[test]
fn older2_free_datatype_shared_clashes_and_non_distinctness() {
    let o2a = r#"Prefix(:=<http://example.org/o2a#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/o2a>
Declaration(DataProperty(:p))
Declaration(NamedIndividual(:a))
DataPropertyAssertion(:p :a "2020-01-01"^^xsd:date)
NegativeDataPropertyAssertion(:p :a "2020-01-01"^^<http://www.w3.org/2001/XMLSchema#date>)
)
"#;
    let o2b = r#"Prefix(:=<http://example.org/o2b#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/o2b>
Declaration(DataProperty(:p))
Declaration(NamedIndividual(:a))
DataPropertyAssertion(:p :a "2020-01-01"^^xsd:date)
NegativeDataPropertyAssertion(:p :a "2020-01-01"^^xsd:date)
)
"#;
    // Also test with a dormant DL-safe rule (B2a-B2d pattern) so idle_rules paths are covered too.
    let o2a_rule = r#"Prefix(:=<http://example.org/o2ar#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/o2ar>
Declaration(Class(:Dormant))
Declaration(Class(:Out))
Declaration(DataProperty(:p))
Declaration(NamedIndividual(:a))
DataPropertyAssertion(:p :a "2020-01-01"^^xsd:date)
NegativeDataPropertyAssertion(:p :a "2020-01-01"^^<http://www.w3.org/2001/XMLSchema#date>)
DLSafeRule(Body(ClassAtom(:Dormant Variable(:x))) Head(ClassAtom(:Out Variable(:x))))
)
"#;
    let o2_disjoint = r#"Prefix(:=<http://example.org/o2disj#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/o2disj>
Declaration(DataProperty(:p))
Declaration(DataProperty(:q))
Declaration(NamedIndividual(:a))
DisjointDataProperties(:p :q)
DataPropertyAssertion(:p :a "2020-01-01"^^xsd:date)
DataPropertyAssertion(:q :a "2020-01-01"^^<http://www.w3.org/2001/XMLSchema#date>)
)
"#;
    let o2_hasvalue_neg = r#"Prefix(:=<http://example.org/o2hv#>)
Prefix(x1:=<http://example.org/dt#>)
Prefix(x2:=<http://example.org/dt#>)
Ontology(<http://example.org/o2hv>
Declaration(DataProperty(:p))
Declaration(NamedIndividual(:a))
DataPropertyAssertion(:p :a "v1"^^x1:mydate)
ClassAssertion(ObjectComplementOf(DataHasValue(:p "v1"^^x2:mydate)) :a)
)
"#;

    let clash_cases: &[(&str, &str)] = &[
        ("o2a", o2a),
        ("o2b", o2b),
        ("o2a_rule", o2a_rule),
        ("o2_disjoint", o2_disjoint),
        ("o2_hasvalue_neg", o2_hasvalue_neg),
    ];
    let modes: &[(&str, &[&str])] = &[
        ("lenient_cls", &["--lenient", "--unknown-datatypes=free"]),
        ("free_cls", &["--unknown-datatypes=free"]),
        ("lenient_realize", &["--lenient", "--unknown-datatypes=free", "--realize"]),
        ("lenient_values", &["--lenient", "--unknown-datatypes=free", "--realize", "--values"]),
    ];
    for &(cname, ofn) in clash_cases {
        for &(mname, args) in modes {
            let label = format!("{cname}_{mname}");
            let out = run_km_classify(&label, ofn, args, 30);
            let v = parse_json(&out, &label);
            assert_eq!(v["consistent"].as_bool(), Some(false), "{label}: {v}");
            assert!(v["approximate"].is_null(), "{label}: {v}");
            assert_eq!(v["dropped"].as_u64().unwrap_or(0), 0, "{label}: {v}");
        }
    }

    // Different lexical forms of a free datatype must NEVER be assumed distinct.
    let o2_diff_lex_func = r#"Prefix(:=<http://example.org/o2func#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/o2func>
Declaration(DataProperty(:p))
Declaration(NamedIndividual(:a))
FunctionalDataProperty(:p)
DataPropertyAssertion(:p :a "2020-01-01"^^xsd:date)
DataPropertyAssertion(:p :a "2020-01-02"^^xsd:date)
)
"#;
    for &(mname, args) in modes {
        let label = format!("o2_diff_lex_func_{mname}");
        let out = run_km_classify(&label, o2_diff_lex_func, args, 30);
        if out.status.success() {
            let v = parse_json(&out, &label);
            assert_eq!(v["consistent"].as_bool(), Some(true), "{label}: {v}");
            assert!(v["approximate"].is_null(), "{label}: {v}");
        } else {
            // Modes without lenient `free_datatypes` rewrite may honestly decline (rc=3)
            // rather than assume distinctness, while `lenient_cls` must answer consistent=true.
            assert!(
                mname != "lenient_cls" && out.status.code() == Some(3),
                "{label} failed unexpectedly: status={:?} stderr={}",
                out.status,
                String::from_utf8_lossy(&out.stderr)
            );
        }
    }

    // DataOneOf cardinalities on free datatype: 2 different forms can be distinct (>=2 sat, >=3 unsat),
    // whereas 2 spellings of the same literal denote 1 value (>=2 unsat). Honest rc=3 is allowed
    // where CB cannot certify an opaque DataOneOf, but any rc=0 answer must be exact.
    let oneof_2_sat = r#"Prefix(:=<http://example.org/o2oo#>)
Ontology(<http://example.org/o2oo>
Declaration(DataProperty(:p))
Declaration(NamedIndividual(:a))
ClassAssertion(DataMinCardinality(2 :p DataOneOf("x"^^:u "y"^^:u)) :a)
)
"#;
    let oneof_3_unsat = oneof_2_sat.replace("DataMinCardinality(2", "DataMinCardinality(3");
    let oneof_same_unsat = oneof_2_sat.replace("\"y\"^^:u", "\"x\"^^<http://example.org/o2oo#u>");

    for (label, ofn, expected_cons) in [
        ("o2_oneof_2_sat", oneof_2_sat, true),
        ("o2_oneof_3_unsat", oneof_3_unsat.as_str(), false),
        ("o2_oneof_same_unsat", oneof_same_unsat.as_str(), false),
    ] {
        let out = run_km_classify(label, ofn, &["--lenient", "--unknown-datatypes=free"], 30);
        if out.status.success() {
            let v = parse_json(&out, label);
            assert_eq!(v["consistent"].as_bool(), Some(expected_cons), "{label}: {v}");
            assert!(v["approximate"].is_null(), "{label}: {v}");
        } else {
            assert_eq!(
                out.status.code(),
                Some(3),
                "{label} unexpected exit: status={:?} stderr={}",
                out.status,
                String::from_utf8_lossy(&out.stderr)
            );
        }
    }
}

/// Round-3 BLOCKER #1 regression: `DisjointDataProperties` has set semantics
/// (OWL 2 §9.3.3), so duplicate operands (`(:p :p)`, `(:p :q :p)`, mixed
/// prefix/full IRI) must collapse and stay consistent across all 7 modes.
#[test]
fn blocker1_r3_disjoint_dp_duplicate_operands_consistent() {
    let b1a = r#"Prefix(:=<http://example.org/b1a#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/b1a>
Declaration(DataProperty(:p))
Declaration(DataProperty(:q))
Declaration(NamedIndividual(:a))
DisjointDataProperties(:p :q :p)
ClassAssertion(DataHasValue(:p "1"^^xsd:integer) :a)
)
"#;
    let b1b = r#"Prefix(:=<http://example.org/b1b#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/b1b>
Declaration(DataProperty(:p))
Declaration(NamedIndividual(:a))
DisjointDataProperties(:p <http://example.org/b1b#p>)
DataPropertyAssertion(:p :a "1"^^xsd:integer)
)
"#;
    let b1c_pair = r#"Prefix(:=<http://example.org/b1c#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/b1c>
Declaration(DataProperty(:p))
Declaration(NamedIndividual(:a))
Declaration(NamedIndividual(:b))
DisjointDataProperties(:p <http://example.org/b1c#p>)
DataPropertyAssertion(:p :a "2020-01-01"^^xsd:date)
DataPropertyAssertion(:p :b "2020-01-01"^^xsd:date)
)
"#;
    let b1c_triple = r#"Prefix(:=<http://example.org/b1ct#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/b1ct>
Declaration(DataProperty(:p))
Declaration(DataProperty(:q))
Declaration(NamedIndividual(:a))
Declaration(NamedIndividual(:b))
DisjointDataProperties(:p :q <http://example.org/b1ct#p>)
DataPropertyAssertion(:p :a "2020-01-01"^^xsd:date)
DataPropertyAssertion(:p :b "2020-01-01"^^xsd:date)
)
"#;
    let all_modes: &[(&str, &[&str])] = &[
        ("str_cls", &[]),
        ("str_real", &["--realize"]),
        ("free_cls", &["--unknown-datatypes=free"]),
        ("len_cls", &["--lenient", "--unknown-datatypes=free"]),
        ("len_real", &["--lenient", "--unknown-datatypes=free", "--realize"]),
        ("len_vals", &["--lenient", "--unknown-datatypes=free", "--values"]),
        ("len_diff", &["--lenient", "--unknown-datatypes=free", "--different"]),
    ];
    for (name, ofn) in [("b1a", b1a), ("b1b", b1b)] {
        for &(mname, args) in all_modes {
            let label = format!("r3_{name}_{mname}");
            let out = run_km_classify(&label, ofn, args, 30);
            assert!(
                out.status.success(),
                "{label} failed: status={:?} stderr={}",
                out.status,
                String::from_utf8_lossy(&out.stderr)
            );
            let v = parse_json(&out, &label);
            assert_eq!(v["consistent"].as_bool(), Some(true), "{label}: {v}");
            assert!(v["approximate"].is_null(), "{label}: {v}");
        }
    }
    for &(mname, args) in &all_modes[2..] {
        let label = format!("r3_b1c_pair_{mname}");
        let out = run_km_classify(&label, b1c_pair, args, 30);
        assert!(
            out.status.success(),
            "{label} failed: status={:?} stderr={}",
            out.status,
            String::from_utf8_lossy(&out.stderr)
        );
        let v = parse_json(&out, &label);
        assert_eq!(v["consistent"].as_bool(), Some(true), "{label}: {v}");
        assert!(v["approximate"].is_null(), "{label}: {v}");

        // With a distinct pair (:p, :q) and shared free literal, KM must never
        // return an unsound consistent=false (must answer consistent=true or
        // honestly decline rc=3 on the dropped opaque singleton clause).
        let label_t = format!("r3_b1c_triple_{mname}");
        let out_t = run_km_classify(&label_t, b1c_triple, args, 30);
        if out_t.status.success() {
            let v = parse_json(&out_t, &label_t);
            assert_eq!(v["consistent"].as_bool(), Some(true), "{label_t}: {v}");
            assert!(v["approximate"].is_null(), "{label_t}: {v}");
        } else {
            assert_eq!(
                out_t.status.code(),
                Some(3),
                "{label_t} unexpected exit: status={:?} stderr={}",
                out_t.status,
                String::from_utf8_lossy(&out_t.stderr)
            );
        }
    }

    // Genuine distinct disjoint properties with SubDataPropertyOf / SameIndividual still clash.
    let genuine_clash = r#"Prefix(:=<http://example.org/b1g#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/b1g>
Declaration(DataProperty(:p))
Declaration(DataProperty(:q))
Declaration(DataProperty(:r))
Declaration(NamedIndividual(:a))
Declaration(NamedIndividual(:b))
DisjointDataProperties(:p :q :p)
SubDataPropertyOf(:r :p)
SameIndividual(:a :b)
DataPropertyAssertion(:r :a "2020-01-01"^^xsd:date)
DataPropertyAssertion(:q :b "2020-01-01"^^<http://www.w3.org/2001/XMLSchema#date>)
)
"#;
    for &(mname, args) in &all_modes[2..] {
        let label = format!("r3_b1g_{mname}");
        let out = run_km_classify(&label, genuine_clash, args, 30);
        assert!(
            out.status.success(),
            "{label} failed: status={:?} stderr={}",
            out.status,
            String::from_utf8_lossy(&out.stderr)
        );
        let v = parse_json(&out, &label);
        assert_eq!(v["consistent"].as_bool(), Some(false), "{label}: {v}");
        assert!(v["approximate"].is_null(), "{label}: {v}");
    }
}

/// Round-3 BLOCKER #2 regression: weak-only O\R inconsistency check must run
/// without any wall-clock cutoff and prove O\R inconsistent across all modes
/// with no lossy rule-drop note.
#[test]
fn blocker2_r3_weak_probe_no_wall_clock_cutoff() {
    // PHP(6,5) + SWRL BuiltInAtom whose body predicate is asserted on :seed.
    let ofn = r#"Prefix(:=<http://example.org/b2r3#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/b2r3>
Declaration(Class(:Seed))
Declaration(Class(:Out))
Declaration(Class(:Pigeon))
Declaration(ObjectProperty(:inHole))
Declaration(ObjectProperty(:hasPigeon))
InverseObjectProperties(:inHole :hasPigeon)
Declaration(NamedIndividual(:seed))
ClassAssertion(:Seed :seed)
Declaration(NamedIndividual(:h0))
ClassAssertion(ObjectMaxCardinality(1 :hasPigeon :Pigeon) :h0)
Declaration(NamedIndividual(:h1))
ClassAssertion(ObjectMaxCardinality(1 :hasPigeon :Pigeon) :h1)
Declaration(NamedIndividual(:h2))
ClassAssertion(ObjectMaxCardinality(1 :hasPigeon :Pigeon) :h2)
Declaration(NamedIndividual(:h3))
ClassAssertion(ObjectMaxCardinality(1 :hasPigeon :Pigeon) :h3)
Declaration(NamedIndividual(:h4))
ClassAssertion(ObjectMaxCardinality(1 :hasPigeon :Pigeon) :h4)
SubClassOf(:Pigeon ObjectSomeValuesFrom(:inHole ObjectOneOf(:h0 :h1 :h2 :h3 :h4)))
Declaration(NamedIndividual(:p0)) ClassAssertion(:Pigeon :p0)
Declaration(NamedIndividual(:p1)) ClassAssertion(:Pigeon :p1)
Declaration(NamedIndividual(:p2)) ClassAssertion(:Pigeon :p2)
Declaration(NamedIndividual(:p3)) ClassAssertion(:Pigeon :p3)
Declaration(NamedIndividual(:p4)) ClassAssertion(:Pigeon :p4)
Declaration(NamedIndividual(:p5)) ClassAssertion(:Pigeon :p5)
DifferentIndividuals(:p0 :p1 :p2 :p3 :p4 :p5)
DLSafeRule(Body(ClassAtom(:Seed Variable(:x)) BuiltInAtom(<http://example.org/bi#eval> Variable(:x))) Head(ClassAtom(:Out Variable(:x))))
)
"#;
    let modes: &[(&str, &[&str])] = &[
        ("str_cls", &[]),
        ("str_real", &["--realize"]),
        ("len_cls", &["--lenient", "--unknown-datatypes=free"]),
        ("len_real", &["--lenient", "--unknown-datatypes=free", "--realize"]),
        ("len_vals", &["--lenient", "--unknown-datatypes=free", "--values"]),
        ("len_diff", &["--lenient", "--unknown-datatypes=free", "--different"]),
    ];
    for &(mname, args) in modes {
        let label = format!("r3_b2_{mname}");
        let out = run_km_classify(&label, ofn, args, 30);
        assert!(
            out.status.success(),
            "{label} failed: status={:?} stderr={}",
            out.status,
            String::from_utf8_lossy(&out.stderr)
        );
        let v = parse_json(&out, &label);
        assert_eq!(v["consistent"].as_bool(), Some(false), "{label}: {v}");
        assert!(v["approximate"].is_null(), "{label}: {v}");
        assert!(
            v["notes"].is_null() || v["notes"].as_array().is_some_and(|a| a.is_empty()),
            "{label} must emit no lossy rule-drop note: {v}"
        );
    }
}

/// Round-3 W3C OWL 2 (2012) §4.1-§4.8 datatype identity & equality tests,
/// including §4.7 `xsd:dateTime` / `xsd:dateTimeStamp` timezone identity.
#[test]
fn older1_r3_owl2_datatype_value_identity_and_datetime_spec() {
    let cases: &[(&str, &str, bool)] = &[
        // W3C OWL 2 (2012) §4.7: different timezone offsets on the same instant
        // are EQUAL (for facets) but NOT IDENTICAL (for assertions / functionality).
        (
            "dt_diff_tz_neg_consistent",
            r#"DataPropertyAssertion(:p :a "2020-01-01T00:00:00Z"^^xsd:dateTimeStamp)
               NegativeDataPropertyAssertion(:p :a "2020-01-01T01:00:00+01:00"^^xsd:dateTimeStamp)"#,
            true,
        ),
        (
            "dt_diff_tz_func_inconsistent",
            r#"FunctionalDataProperty(:p)
               DataPropertyAssertion(:p :a "1956-06-25T04:00:00-05:00"^^xsd:dateTime)
               DataPropertyAssertion(:p :a "1956-06-25T10:00:00+01:00"^^xsd:dateTime)"#,
            false,
        ),
        // Same offset forms (Z == +00:00 == -00:00, 24:00:00 == next day 00:00:00,
        // trailing fractional zeros, dateTime == dateTimeStamp) ARE identical.
        (
            "dt_z_vs_plus00_neg_inconsistent",
            r#"DataPropertyAssertion(:p :a "2020-01-01T00:00:00Z"^^xsd:dateTimeStamp)
               NegativeDataPropertyAssertion(:p :a "2020-01-01T00:00:00+00:00"^^xsd:dateTimeStamp)"#,
            false,
        ),
        (
            "dt_z_vs_minus00_neg_inconsistent",
            r#"DataPropertyAssertion(:p :a "2020-01-01T00:00:00Z"^^xsd:dateTimeStamp)
               NegativeDataPropertyAssertion(:p :a "2020-01-01T00:00:00-00:00"^^xsd:dateTimeStamp)"#,
            false,
        ),
        (
            "dt_midnight24_neg_inconsistent",
            r#"DataPropertyAssertion(:p :a "1999-12-31T24:00:00.000Z"^^xsd:dateTime)
               NegativeDataPropertyAssertion(:p :a "2000-01-01T00:00:00+00:00"^^xsd:dateTimeStamp)"#,
            false,
        ),
        (
            "dt_untz_vs_z_neg_consistent",
            r#"DataPropertyAssertion(:p :a "2020-01-01T00:00:00"^^xsd:dateTime)
               NegativeDataPropertyAssertion(:p :a "2020-01-01T00:00:00Z"^^xsd:dateTime)"#,
            true,
        ),
        // Numbers (§4.1): integer, decimal, rational share one value space.
        (
            "num_int_dec_rat_inconsistent",
            r#"DataPropertyAssertion(:p :a "01"^^xsd:int)
               NegativeDataPropertyAssertion(:p :a "1.0"^^xsd:decimal)"#,
            false,
        ),
        (
            "num_rat_dec_inconsistent",
            r#"DataPropertyAssertion(:p :a "2/4"^^owl:rational)
               NegativeDataPropertyAssertion(:p :a "0.50"^^xsd:decimal)"#,
            false,
        ),
        // Floating-point (§4.2): +0.0 vs -0.0 are distinct; NaN is identical to NaN.
        (
            "float_pos0_neg0_consistent",
            r#"DataPropertyAssertion(:p :a "0.0"^^xsd:float)
               NegativeDataPropertyAssertion(:p :a "-0.0"^^xsd:float)"#,
            true,
        ),
        (
            "double_nan_identical_inconsistent",
            r#"DataPropertyAssertion(:p :a "NaN"^^xsd:double)
               NegativeDataPropertyAssertion(:p :a "NaN"^^xsd:double)"#,
            false,
        ),
        // Strings (§4.3), booleans (§4.4), binary (§4.5), anyURI (§4.6), XMLLiteral (§4.8).
        (
            "plain_lang_case_inconsistent",
            r#"DataPropertyAssertion(:p :a "hi"@en-US)
               NegativeDataPropertyAssertion(:p :a "hi@EN-us"^^rdf:PlainLiteral)"#,
            false,
        ),
        (
            "bool_1_true_inconsistent",
            r#"DataPropertyAssertion(:p :a "1"^^xsd:boolean)
               NegativeDataPropertyAssertion(:p :a "true"^^xsd:boolean)"#,
            false,
        ),
        (
            "hex_case_inconsistent",
            r#"DataPropertyAssertion(:p :a "0aFF"^^xsd:hexBinary)
               NegativeDataPropertyAssertion(:p :a "0Aff"^^xsd:hexBinary)"#,
            false,
        ),
        (
            "b64_ws_inconsistent",
            r#"DataPropertyAssertion(:p :a "AQID"^^xsd:base64Binary)
               NegativeDataPropertyAssertion(:p :a "AQ ID"^^xsd:base64Binary)"#,
            false,
        ),
        (
            "anyuri_vs_string_consistent",
            r#"DataPropertyAssertion(:p :a "http://example.org/x"^^xsd:anyURI)
               NegativeDataPropertyAssertion(:p :a "http://example.org/x"^^xsd:string)"#,
            true,
        ),
    ];
    for &(name, body, expected) in cases {
        let ofn = format!(
            "Prefix(:=<http://example.org/dt_{name}#>)\n\
             Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n\
             Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)\n\
             Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n\
             Ontology(<http://example.org/dt_{name}>\n\
             Declaration(DataProperty(:p))\n\
             Declaration(NamedIndividual(:a))\n\
             {body}\n)\n"
        );
        let out = run_km_classify(name, &ofn, &[], 30);
        assert!(
            out.status.success(),
            "{name} failed: status={:?} stderr={}",
            out.status,
            String::from_utf8_lossy(&out.stderr)
        );
        let v = parse_json(&out, name);
        assert_eq!(v["consistent"].as_bool(), Some(expected), "{name}: {v}");
        assert!(v["approximate"].is_null(), "{name}: {v}");
    }
}

/// Round-4 BLOCKER #1 regression (`a62` `blocker_01a/c/d`): deterministic
/// binary existential tree + asserted-body `DLSafeRule` must follow base's
/// direct `KM_GROUND_RULE_SOURCE` route order with zero weak-only Stage-1
/// `HtBridge` blowup, for both inconsistent and consistent `O` (1-atom and
/// 2-atom rules, strict and lenient).
#[test]
fn blocker1_r4_tree_plus_asserted_rule_follows_base_route_without_weak_probe_blowup() {
    let build_tree = |depth: usize, clash: bool, two_atom: bool| -> String {
        let mut lines = vec![
            "Prefix(:=<http://example.org/a62b1#>)".to_string(),
            "Prefix(owl:=<http://www.w3.org/2002/07/owl#>)".to_string(),
            "Ontology(<http://example.org/a62b1>".to_string(),
            "Declaration(Class(:AAA_Trig))".to_string(),
            "Declaration(Class(:AAA_Hit))".to_string(),
            "Declaration(Class(:AAA_Anti))".to_string(),
            "Declaration(ObjectProperty(:p_rule))".to_string(),
            "Declaration(NamedIndividual(:aaa_t0))".to_string(),
            "Declaration(NamedIndividual(:aaa_t1))".to_string(),
            "ClassAssertion(:AAA_Trig :aaa_t0)".to_string(),
        ];
        if two_atom {
            lines.push("ObjectPropertyAssertion(:p_rule :aaa_t0 :aaa_t1)".to_string());
            lines.push(
                "DLSafeRule(Body(ClassAtom(:AAA_Trig Variable(:x)) ObjectPropertyAtom(:p_rule Variable(:x) Variable(:y))) Head(ClassAtom(:AAA_Hit Variable(:x))))"
                    .to_string(),
            );
        } else {
            lines.push(
                "DLSafeRule(Body(ClassAtom(:AAA_Trig Variable(:x))) Head(ClassAtom(:AAA_Hit Variable(:x))))"
                    .to_string(),
            );
        }
        if clash {
            lines.push("ClassAssertion(:AAA_Anti :aaa_t0)".to_string());
            lines.push("DisjointClasses(:AAA_Hit :AAA_Anti)".to_string());
        }
        lines.push("Declaration(ObjectProperty(:r0))".to_string());
        lines.push("Declaration(ObjectProperty(:r1))".to_string());
        lines.push("Declaration(Class(:ZZZ_Root))".to_string());
        lines.push("Declaration(NamedIndividual(:zzz_0))".to_string());
        lines.push("ClassAssertion(:ZZZ_Root :zzz_0)".to_string());
        for i in 0..=depth {
            lines.push(format!("Declaration(Class(:D{i}))"));
            lines.push(format!("Declaration(Class(:X{i}))"));
            lines.push(format!("Declaration(Class(:Y{i}))"));
            lines.push(format!("DisjointClasses(:X{i} :Y{i})"));
        }
        lines.push("SubClassOf(:ZZZ_Root :D0)".to_string());
        for i in 0..depth {
            let next = i + 1;
            lines.push(format!(
                "SubClassOf(:D{i} ObjectSomeValuesFrom(:r0 ObjectIntersectionOf(:D{next} :X{i})))"
            ));
            lines.push(format!(
                "SubClassOf(:D{i} ObjectSomeValuesFrom(:r1 ObjectIntersectionOf(:D{next} :Y{i})))"
            ));
            lines.push(format!("SubClassOf(:X{i} ObjectAllValuesFrom(:r0 :X{i}))"));
            lines.push(format!("SubClassOf(:X{i} ObjectAllValuesFrom(:r1 :X{i}))"));
            lines.push(format!("SubClassOf(:Y{i} ObjectAllValuesFrom(:r0 :Y{i}))"));
            lines.push(format!("SubClassOf(:Y{i} ObjectAllValuesFrom(:r1 :Y{i}))"));
        }
        lines.push(")".to_string());
        lines.join("\n") + "\n"
    };

    for (name, clash, two_atom, extra_args) in [
        ("r4_b1_clash_1atom_str", true, false, &[][..]),
        ("r4_b1_sat_1atom_str", false, false, &[][..]),
        ("r4_b1_clash_2atom_len", true, true, &["--lenient", "--unknown-datatypes=free"][..]),
    ] {
        let ofn = build_tree(11, clash, two_atom);
        let out = run_km_classify_with_env(name, &ofn, extra_args, &[("KM_TIMING", "1")], 20);
        assert!(
            out.status.success(),
            "{name} failed: status={:?} stderr={}",
            out.status,
            String::from_utf8_lossy(&out.stderr)
        );
        let v = parse_json(&out, name);
        assert_eq!(v["consistent"].as_bool(), Some(!clash), "{name}: {v}");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            !stderr.contains("idle rules (weak-only)"),
            "{name} must not run Stage-1 weak-only probe before O: {stderr}"
        );
    }
}

/// Round-4 functional pure-free-datatype value-blind exactness & guard check:
/// shared `xsd:date` literals on a pure-free functional property stay exact
/// without approximation, while a shared free literal coupled to OWL 2 integer
/// values across two functional properties preserves its inconsistency clash.
#[test]
fn sitbac_r4_functional_free_datatype_exact_and_counterexample_guard() {
    let consistent_shared = r#"Prefix(:=<http://example.org/r4func#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/r4func>
  Declaration(DataProperty(:f))
  FunctionalDataProperty(:f)
  DataPropertyRange(:f xsd:date)
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  DataPropertyAssertion(:f :a "2008-03-26"^^xsd:date)
  DataPropertyAssertion(:f :b "2008-03-26"^^xsd:date)
  DataPropertyAssertion(:f :a "2008-03-27"^^xsd:date)
)"#;
    let out = run_km_classify(
        "r4_func_free_cons",
        consistent_shared,
        &["--lenient", "--unknown-datatypes=free"],
        20,
    );
    assert!(out.status.success(), "stderr={}", String::from_utf8_lossy(&out.stderr));
    let v = parse_json(&out, "r4_func_free_cons");
    assert_eq!(v["consistent"].as_bool(), Some(true), "{v}");
    assert!(v["approximate"].is_null(), "{v}");

    // Even under `KM_LENIENT_SKIP_OPT_REWRITES=1` (Attempt 1b retry ladder),
    // pure-free functional assertions still rewrite cleanly via
    // `value_blind_free_only` so `ht_bridge` does not defer on raw `xsd:date`.
    let out_skip = run_km_classify_with_env(
        "r4_func_free_cons_skip_opt",
        consistent_shared,
        &["--lenient", "--unknown-datatypes=free"],
        &[("KM_LENIENT_SKIP_OPT_REWRITES", "1"), ("KM_TIMING", "1")],
        20,
    );
    assert!(
        out_skip.status.success(),
        "stderr={}",
        String::from_utf8_lossy(&out_skip.stderr)
    );
    let v_skip = parse_json(&out_skip, "r4_func_free_cons_skip_opt");
    assert_eq!(v_skip["consistent"].as_bool(), Some(true), "{v_skip}");
    assert!(v_skip["approximate"].is_null(), "{v_skip}");
    let stderr_skip = String::from_utf8_lossy(&out_skip.stderr);
    assert!(
        !stderr_skip.contains("BRIDGE-DATATYPE-GATE: admitted=false"),
        "Attempt-1b skip-opt must not defer at datatype gate on pure-free functional xsd:date: {stderr_skip}"
    );

    // Counterexample guard: `:p` forces `"v"^^:myDt = 1` and `:q` forces
    // `"v"^^:myDt = 2`, so the ontology is genuinely inconsistent under
    // `--unknown-datatypes=free` and must NOT be weakened to consistent.
    let inconsistent_coupled = r#"Prefix(:=<http://example.org/r4funccx#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/r4funccx>
  Declaration(DataProperty(:p))
  Declaration(DataProperty(:q))
  FunctionalDataProperty(:p)
  FunctionalDataProperty(:q)
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  DataPropertyAssertion(:p :a "v"^^:myDt)
  DataPropertyAssertion(:p :a "1"^^xsd:integer)
  DataPropertyAssertion(:q :b "v"^^:myDt)
  DataPropertyAssertion(:q :b "2"^^xsd:integer)
)"#;
    let out2 = run_km_classify(
        "r4_func_free_cx",
        inconsistent_coupled,
        &["--lenient", "--unknown-datatypes=free"],
        20,
    );
    if out2.status.success() {
        let v2 = parse_json(&out2, "r4_func_free_cx");
        assert_eq!(
            v2["consistent"].as_bool(),
            Some(false),
            "coupled functional integer/free-dt clash must never be called consistent: {v2}"
        );
    } else {
        assert_eq!(
            out2.status.code(),
            Some(3),
            "must answer false or honestly refuse rc=3, stderr={}",
            String::from_utf8_lossy(&out2.stderr)
        );
    }
}

/// Round-4 M4 regression: BCP 47 case-insensitive language-tag clash (`@en` vs `@EN`).
#[test]
fn mutant_m4_r4_lang_tag_case_folding_clash() {
    let ofn = r#"Prefix(:=<http://example.org/r4m4#>)
Ontology(<http://example.org/r4m4>
  Declaration(DataProperty(:p))
  Declaration(DataProperty(:q))
  DisjointDataProperties(:p :q)
  Declaration(NamedIndividual(:a))
  DataPropertyAssertion(:p :a "hello"@en)
  DataPropertyAssertion(:q :a "hello"@EN)
)"#;
    let out = run_km_classify("r4_m4_lang", ofn, &[], 20);
    assert!(out.status.success(), "stderr={}", String::from_utf8_lossy(&out.stderr));
    let v = parse_json(&out, "r4_m4_lang");
    assert_eq!(v["consistent"].as_bool(), Some(false), "{v}");
}

/// Round-5 BLOCKER #1: decoy `:BuiltInAtom` / `:DataPropertyAtom` class IRIs
/// and `# BuiltInAtom` comments with a pure class-atom rule and shared unknown
/// datatype literals must classify cleanly (`rc=0, consistent=true`) with exact
/// base free-datatype notes (never refused `rc=3`).
#[test]
fn r5_blocker1_decoy_builtin_dpatom_comment_classify_not_refused() {
    for (label, ofn) in [
        (
            "r5_b1a_builtin_class",
            r#"Prefix(:=<http://ex.org/w4#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://ex.org/w4>
  Declaration(Class(:A))
  Declaration(Class(:BuiltInAtom))
  Declaration(DataProperty(:p))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  DataPropertyDomain(:p :A)
  DataPropertyAssertion(:p :a "2020-01-01"^^:customDt)
  DataPropertyAssertion(:p :b "2020-01-01"^^:customDt)
  DLSafeRule(Body(ClassAtom(:A Variable(:x))) Head(ClassAtom(:BuiltInAtom Variable(:x))))
)"#,
        ),
        (
            "r5_b1b_dpatom_class",
            r#"Prefix(:=<http://ex.org/w4#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://ex.org/w4>
  Declaration(Class(:A))
  Declaration(Class(:DataPropertyAtom))
  Declaration(DataProperty(:p))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  DataPropertyDomain(:p :A)
  DataPropertyAssertion(:p :a "2020-01-01"^^xsd:date)
  DataPropertyAssertion(:p :b "2020-01-01"^^xsd:date)
  DLSafeRule(Body(ClassAtom(:A Variable(:x))) Head(ClassAtom(:DataPropertyAtom Variable(:x))))
)"#,
        ),
        (
            "r5_b1c_builtin_comment",
            r#"Prefix(:=<http://ex.org/w4#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://ex.org/w4>
  # BuiltInAtom
  Declaration(Class(:A))
  Declaration(Class(:B))
  Declaration(DataProperty(:p))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  DataPropertyDomain(:p :A)
  DataPropertyAssertion(:p :a "2020-01-01"^^xsd:date)
  DataPropertyAssertion(:p :b "2020-01-01"^^xsd:date)
  DLSafeRule(Body(ClassAtom(:A Variable(:x))) Head(ClassAtom(:B Variable(:x))))
)"#,
        ),
    ] {
        let out = run_km_classify_with_env(
            label,
            ofn,
            &["--lenient", "--unknown-datatypes=free"],
            &[("KM_TIMING", "1")],
            20,
        );
        assert!(
            out.status.success(),
            "{label} refused: stderr={}",
            String::from_utf8_lossy(&out.stderr)
        );
        let v = parse_json(&out, label);
        assert_eq!(v["consistent"].as_bool(), Some(true), "{label}: {v}");
        let notes: Vec<&str> = v["lenient"]
            .as_array()
            .expect("lenient notes")
            .iter()
            .filter_map(|x| x.as_str())
            .collect();
        assert_eq!(notes.len(), 2, "{label} expected 2 base notes, got {notes:?}");
        assert!(
            notes[1].contains("2 of them share"),
            "{label} missing share note: {notes:?}"
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("KM_TIMING free datatypes:"),
            "{label} expected free datatypes trace: {stderr}"
        );
        assert!(
            !stderr.contains("KM_TIMING value-blind data properties:"),
            "{label} must not emit separate value-blind trace: {stderr}"
        );
    }
}

/// Round-5 BLOCKER #2 (a/b/c/e/f) + BLOCKER #3:
/// - Unrelated `FunctionalDataProperty`, decoy `Class(:FunctionalDataProperty)`,
///   and `DataRangeAtom` rules must NOT trigger outer free-dt rewriting before
///   base answers (preserving exact notes, subsumptions, and trace).
/// - Rule-free shared `xsd:date` preserves base's 2 notes and `free datatypes`
///   trace without triggering `value-blind` or `KM_SOURCE_DATA_OR_ENUMERATIONS_REMOVED`.
/// - Custom `BuiltInAtom` + `FunctionalDataProperty` + `xsd:date` must not repeat
///   a redundant byte-identical Attempt 1b (`lenient source rewritten` count <= 1).
#[test]
fn r5_blocker2_and_blocker3_invariant1_exact_base_parity() {
    // BLOCKER #2a (unrelated FunctionalDataProperty) & #2b (decoy Class(:FunctionalDataProperty))
    // & #2c (DataRangeAtom): must NOT emit `value-blind data properties`.
    for (label, ofn) in [
        (
            "r5_b2a_unrelated_func",
            r#"Prefix(:=<http://ex.org/w4#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://ex.org/w4>
  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C)) Declaration(Class(:U))
  Declaration(DataProperty(:p)) Declaration(DataProperty(:r)) Declaration(DataProperty(:f))
  Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
  FunctionalDataProperty(:f)
  DataPropertyDomain(:f :A)
  DataPropertyAssertion(:f :a "1"^^xsd:integer)
  DataPropertyDomain(:p :A)
  DataPropertyAssertion(:p :a "2020-01-01"^^xsd:date)
  DataPropertyAssertion(:p :b "2020-01-01"^^xsd:date)
  SubClassOf(:C DataSomeValuesFrom(:r xsd:integer))
  SubClassOf(:U ObjectIntersectionOf(:A ObjectComplementOf(:A)))
  DLSafeRule(Body(ClassAtom(:U Variable(:x)) DataPropertyAtom(:r Variable(:x) Variable(:v))) Head(ClassAtom(:B Variable(:x))))
)"#,
        ),
        (
            "r5_b2b_decoy_func",
            r#"Prefix(:=<http://ex.org/w4#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://ex.org/w4>
  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C)) Declaration(Class(:U))
  Declaration(Class(:FunctionalDataProperty))
  Declaration(DataProperty(:p)) Declaration(DataProperty(:r))
  Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
  DataPropertyDomain(:p :A)
  DataPropertyAssertion(:p :a "2020-01-01"^^xsd:date)
  DataPropertyAssertion(:p :b "2020-01-01"^^xsd:date)
  SubClassOf(:C DataSomeValuesFrom(:r xsd:integer))
  SubClassOf(:U ObjectIntersectionOf(:A ObjectComplementOf(:A)))
  DLSafeRule(Body(ClassAtom(:U Variable(:x)) DataPropertyAtom(:r Variable(:x) Variable(:v))) Head(ClassAtom(:B Variable(:x))))
)"#,
        ),
        (
            "r5_b2c_datarange",
            r#"Prefix(:=<http://ex.org/w4#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://ex.org/w4>
  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:U))
  Declaration(DataProperty(:p))
  Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
  DataPropertyDomain(:p :A)
  DataPropertyAssertion(:p :a "2020-01-01"^^xsd:date)
  DataPropertyAssertion(:p :b "2020-01-01"^^xsd:date)
  SubClassOf(:U ObjectIntersectionOf(:A ObjectComplementOf(:A)))
  DLSafeRule(Body(ClassAtom(:U Variable(:x)) DataRangeAtom(xsd:integer Variable(:v))) Head(ClassAtom(:B Variable(:x))))
)"#,
        ),
    ] {
        let out = run_km_classify_with_env(
            label,
            ofn,
            &["--lenient", "--unknown-datatypes=free"],
            &[("KM_TIMING", "1")],
            20,
        );
        assert!(out.status.success(), "{label}: {}", String::from_utf8_lossy(&out.stderr));
        let v = parse_json(&out, label);
        assert_eq!(v["consistent"].as_bool(), Some(true), "{label}: {v}");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            !stderr.contains("KM_TIMING value-blind data properties:"),
            "{label} must not run value-blind: {stderr}"
        );
        assert!(
            !stderr.contains("KM_TIMING free datatypes:"),
            "{label} must not run free datatypes under data-reading rules: {stderr}"
        );
    }

    // BLOCKER #2e: rule-free shared xsd:date keeps base's 2 notes and `free datatypes` trace.
    let w02e = r#"Prefix(:=<http://ex.org/w4#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://ex.org/w4>
  Declaration(Class(:A))
  Declaration(DataProperty(:p))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  DataPropertyDomain(:p :A)
  DataPropertyAssertion(:p :a "2020-01-01"^^xsd:date)
  DataPropertyAssertion(:p :b "2020-01-01"^^xsd:date)
)"#;
    let out_e = run_km_classify_with_env(
        "r5_b2e_shared_date",
        w02e,
        &["--lenient", "--unknown-datatypes=free"],
        &[("KM_TIMING", "1")],
        20,
    );
    assert!(out_e.status.success());
    let ve = parse_json(&out_e, "r5_b2e_shared_date");
    let notes_e: Vec<&str> = ve["lenient"]
        .as_array()
        .expect("lenient")
        .iter()
        .filter_map(|x| x.as_str())
        .collect();
    assert_eq!(notes_e.len(), 2, "w02e must match base 2 notes: {notes_e:?}");
    assert!(notes_e[1].contains("2 of them share"), "{notes_e:?}");
    let stderr_e = String::from_utf8_lossy(&out_e.stderr);
    assert!(stderr_e.contains("KM_TIMING free datatypes:"), "{stderr_e}");
    assert!(!stderr_e.contains("KM_TIMING value-blind data properties:"), "{stderr_e}");

    // BLOCKER #2f: decoy Class(:FunctionalDataProperty) + custom BuiltInAtom must
    // match base exactly (subs=[], 3 notes, dropping :p and builtin rule).
    let w02f = r#"Prefix(:=<http://ex.org/w4#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://ex.org/w4>
  Declaration(Class(:A))
  Declaration(Class(:B))
  Declaration(Class(:FunctionalDataProperty))
  Declaration(DataProperty(:p))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  DataPropertyDomain(:p :A)
  DataPropertyAssertion(:p :a "2020-01-01"^^:customDt)
  DataPropertyAssertion(:p :b "2020-01-01"^^:customDt)
  SubClassOf(:B ObjectOneOf(:a :b))
  ClassAssertion(:A :a)
  DLSafeRule(Body(ClassAtom(:A Variable(:x)) BuiltInAtom(<http://ex.org/bi#custom> Variable(:x))) Head(ClassAtom(:B Variable(:x))))
)"#;
    let out_f = run_km_classify(
        "r5_b2f_decoy_func_builtin",
        w02f,
        &["--lenient", "--unknown-datatypes=free"],
        20,
    );
    let (cons_f, unsat_f, subs_f) = normalized_answer(&out_f, "r5_b2f_decoy_func_builtin");
    assert!(cons_f);
    assert!(unsat_f.is_empty());
    assert!(subs_f.is_empty(), "w02f must match base subs=[], got {subs_f:?}");
    let vf = parse_json(&out_f, "r5_b2f_decoy_func_builtin");
    assert_eq!(vf["lenient"].as_array().map(Vec::len), Some(3), "{vf}");

    // BLOCKER #3: FunctionalDataProperty + shared xsd:date + custom BuiltInAtom
    // must NOT trigger a wasted byte-identical Attempt 1b (`lenient source rewritten` <= 1).
    let w03 = r#"Prefix(:=<http://ex.org/w8#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://ex.org/w8>
  Declaration(Class(:A))
  Declaration(Class(:B))
  Declaration(DataProperty(:p))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  FunctionalDataProperty(:p)
  DataPropertyDomain(:p :A)
  DataPropertyAssertion(:p :a "2020-01-01"^^xsd:date)
  DataPropertyAssertion(:p :b "2020-01-01"^^xsd:date)
  ClassAssertion(:A :a)
  ClassAssertion(ObjectComplementOf(:B) :a)
  DLSafeRule(Body(ClassAtom(:A Variable(:x)) BuiltInAtom(<http://ex.org/bi#custom> Variable(:x))) Head(ClassAtom(:B Variable(:x))))
)"#;
    let out_3 = run_km_classify_with_env(
        "r5_b3_no_attempt1b",
        w03,
        &["--lenient", "--unknown-datatypes=free"],
        &[("KM_TIMING", "1")],
        20,
    );
    assert!(out_3.status.success(), "stderr={}", String::from_utf8_lossy(&out_3.stderr));
    let stderr_3 = String::from_utf8_lossy(&out_3.stderr);
    let rw_count = stderr_3.matches("lenient source rewritten").count();
    assert!(
        rw_count <= 1,
        "w03 must not repeat lenient rewrite in a wasted Attempt 1b (got {rw_count}): {stderr_3}"
    );
    assert!(
        !stderr_3.contains("KM_TIMING value-blind data properties:"),
        "w03 must not run value-blind: {stderr_3}"
    );
}

/// Round-5 BLOCKER #4 & OLDER #1: `km incremental-source` must guard
/// `lenient::rewrite_source` with `EnvironmentGuard` on both `Init` and
/// `Replace` (whether the lenient revision succeeds or fails conformance, and
/// for both `xsd:date` and `xsd:string` value-blind inputs).
#[test]
fn r5_blocker4_and_older1_incremental_source_no_env_leak() {
    use std::io::Write;

    let date_ok = r#"Prefix(:=<http://ex.org/inc#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://ex.org/inc>
  Declaration(Class(:A))
  Declaration(DataProperty(:p))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  DataPropertyDomain(:p :A)
  DataPropertyAssertion(:p :a "2020-01-01"^^xsd:date)
  DataPropertyAssertion(:p :b "2020-01-01"^^xsd:date)
)"#;
    let str_ok = r#"Prefix(:=<http://ex.org/inc#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://ex.org/inc>
  Declaration(Class(:A))
  Declaration(DataProperty(:p))
  Declaration(NamedIndividual(:a))
  DataPropertyDomain(:p :A)
  DataPropertyAssertion(:p :a "hello"^^xsd:string)
)"#;
    let date_err = r#"Prefix(:=<http://ex.org/inc#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://ex.org/inc>
  Declaration(DataProperty(:p))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  DataPropertyAssertion(:p :a "2020-01-01"^^xsd:date)
  DataPropertyAssertion(:p :b "2020-01-01"^^xsd:date)
  SubClassOf(:UndeclaredClass :A)
)"#;
    let strict_rev2 = r#"Prefix(:=<http://ex.org/inc#>)
Ontology(<http://ex.org/inc>
  Declaration(Class(:A))
  Declaration(Class(:B))
  SubClassOf(:A :B)
)"#;

    let run_session = |cmds: &[serde_json::Value]| -> Vec<serde_json::Value> {
        let mut child = Command::new(env!("CARGO_BIN_EXE_km"))
            .arg("incremental-source")
            .env_remove("KM_SOURCE_DATA_OR_ENUMERATIONS_REMOVED")
            .env("KM_THREADS", "1")
            .env("KM_LENIENT_FULL_REPAIR", "1")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn km incremental-source");
        {
            let stdin = child.stdin.as_mut().expect("stdin");
            for cmd in cmds {
                writeln!(stdin, "{}", serde_json::to_string(cmd).unwrap()).unwrap();
            }
        }
        let out = child.wait_with_output().expect("wait incremental-source");
        assert!(
            out.status.success(),
            "incremental-source failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8_lossy(&out.stdout)
            .lines()
            .filter(|l| !l.trim().is_empty())
            .map(|l| serde_json::from_str(l).expect("valid JSON line"))
            .collect()
    };

    let fresh = run_session(&[serde_json::json!({
        "op": "init", "lenient": false, "unknown_datatypes": "strict",
        "functional_syntax": strict_rev2,
    })]);
    assert_eq!(fresh[0]["status"], "ok");

    for (label, first_cmds) in [
        (
            "date_ok",
            vec![
                serde_json::json!({"op": "init", "lenient": true, "unknown_datatypes": "free", "functional_syntax": date_ok}),
                serde_json::json!({"op": "replace", "lenient": false, "unknown_datatypes": "strict", "functional_syntax": strict_rev2}),
            ],
        ),
        (
            "str_ok_older1",
            vec![
                serde_json::json!({"op": "init", "lenient": true, "unknown_datatypes": "free", "functional_syntax": str_ok}),
                serde_json::json!({"op": "replace", "lenient": false, "unknown_datatypes": "strict", "functional_syntax": strict_rev2}),
            ],
        ),
        (
            "date_err",
            vec![
                serde_json::json!({"op": "init", "lenient": false, "unknown_datatypes": "strict", "functional_syntax": strict_rev2}),
                serde_json::json!({"op": "replace", "lenient": true, "unknown_datatypes": "free", "functional_syntax": date_err}),
                serde_json::json!({"op": "replace", "lenient": false, "unknown_datatypes": "strict", "functional_syntax": strict_rev2}),
            ],
        ),
    ] {
        let res = run_session(&first_cmds);
        let last = res.last().unwrap();
        assert_eq!(last["status"], "ok", "{label}: {last}");
        assert_eq!(last["consistent"], fresh[0]["consistent"], "{label}");
        assert_eq!(last["subsumptions"], fresh[0]["subsumptions"], "{label}");
        assert_eq!(last["unsatisfiable"], fresh[0]["unsatisfiable"], "{label}");
    }
}

/// Round-5 / Round-6: under lenient classify, when `O \ R` is inconsistent and
/// `O` refuses because of a custom `BuiltInAtom` rule, the outer
/// `DROP_BUILTIN_RULES_ENV` retry preserves base's
/// `"ignored 1 rule(s) with SWRL built-in atoms"` note.
#[test]
fn r5_mutant_m7_post_refusal_defers_to_builtin_retry_note() {
    let ofn = r#"Prefix(:=<http://ex.org/m7#>)
Ontology(<http://ex.org/m7>
  Declaration(Class(:A))
  Declaration(Class(:B))
  Declaration(NamedIndividual(:a))
  ClassAssertion(:A :a)
  ClassAssertion(ObjectComplementOf(:A) :a)
  DLSafeRule(Body(ClassAtom(:A Variable(:x)) BuiltInAtom(<http://ex.org/bi#custom> Variable(:x))) Head(ClassAtom(:B Variable(:x))))
)"#;
    let out = run_km_classify(
        "r5_m7_defer",
        ofn,
        &["--lenient", "--unknown-datatypes=free"],
        20,
    );
    assert!(out.status.success(), "stderr={}", String::from_utf8_lossy(&out.stderr));
    let v = parse_json(&out, "r5_m7_defer");
    assert_eq!(v["consistent"].as_bool(), Some(false), "{v}");
    let notes: Vec<&str> = v["lenient"]
        .as_array()
        .map(|a| a.iter().filter_map(|x| x.as_str()).collect())
        .unwrap_or_default();
    assert!(
        notes.iter().any(|n| n.contains("ignored 1 rule(s) with SWRL built-in atoms")),
        "expected base builtin-drop note, got {notes:?}"
    );
}

/// Round-6 BLOCKER #1 & BLOCKER #2 & MINOR #2 (`a64` witnesses):
/// Every non-hazardous shared/negative unknown-datatype shape (two negatives,
/// disconnected positive+negative, unique negative with non-weakening datatype,
/// `DataPropertyRange(:p xsd:string)`, `DataPropertyRange(:p DataUnionOf(xsd:date xsd:integer))`,
/// vacuous `DisjointDataProperties(:p :p)`, and `DataPropertyRange(:p xsd:date)`)
/// must match base 4303e380c identically (rc=0, consistent=true, exact 2 notes,
/// route, and `range(s) that cannot matter replaced` counter).
#[test]
fn r6_blocker1_and_blocker2_free_datatypes_exact_base_parity() {
    let cases: &[(&str, &str, bool, Option<&str>)] = &[
        (
            "r6_b1a_two_neg",
            r#"Prefix(:=<http://example.org/b1a#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/b1a>
  Declaration(DataProperty(:p))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  NegativeDataPropertyAssertion(:p :a "2020-01-01"^^xsd:date)
  NegativeDataPropertyAssertion(:p :b "2020-01-01"^^xsd:date)
)"#,
            true,
            None,
        ),
        (
            "r6_b1b_pos_p_neg_q",
            r#"Prefix(:=<http://example.org/b1b#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/b1b>
  Declaration(DataProperty(:p))
  Declaration(DataProperty(:q))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  DataPropertyAssertion(:p :a "2020-01-01"^^xsd:date)
  NegativeDataPropertyAssertion(:q :b "2020-01-01"^^xsd:date)
)"#,
            true,
            None,
        ),
        (
            "r6_b1c_non_weak_neg",
            r#"Prefix(:=<http://example.org/b1c#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Ontology(<http://example.org/b1c>
  Declaration(Class(:A))
  Declaration(Datatype(:myDt))
  Declaration(DataProperty(:p))
  Declaration(DataProperty(:q))
  Declaration(NamedIndividual(:a))
  ClassAssertion(:A :a)
  SubClassOf(:A DataAllValuesFrom(:q DataComplementOf(:myDt)))
  NegativeDataPropertyAssertion(:p :a "x"^^:myDt)
)"#,
            false,
            None,
        ),
        (
            "r6_b2a_range_str",
            r#"Prefix(:=<http://example.org/b2a#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/b2a>
  Declaration(DataProperty(:p))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  DataPropertyRange(:p xsd:string)
  DataPropertyAssertion(:p :a "2020-01-01"^^xsd:date)
  DataPropertyAssertion(:p :b "2020-01-01"^^xsd:date)
)"#,
            true,
            Some("1 range(s) that cannot matter replaced"),
        ),
        (
            "r6_b2b_range_union",
            r#"Prefix(:=<http://example.org/b2b#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/b2b>
  Declaration(DataProperty(:p))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  DataPropertyRange(:p DataUnionOf(xsd:date xsd:integer))
  DataPropertyAssertion(:p :a "2020-01-01"^^xsd:date)
  DataPropertyAssertion(:p :b "2020-01-01"^^xsd:date)
)"#,
            true,
            Some("1 range(s) that cannot matter replaced"),
        ),
        (
            "r6_b2c_vacuous_disj_dup",
            r#"Prefix(:=<http://example.org/b1d#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/b1d>
  Declaration(DataProperty(:p))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  DisjointDataProperties(:p :p)
  DataPropertyAssertion(:p :a "2020-01-01"^^xsd:date)
  DataPropertyAssertion(:p :b "2020-01-01"^^xsd:date)
)"#,
            true,
            None,
        ),
        (
            "r6_m2_range_date_counter",
            r#"Prefix(:=<http://example.org/m2#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/m2>
  Declaration(DataProperty(:p))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  DataPropertyRange(:p xsd:date)
  DataPropertyAssertion(:p :a "2020-01-01"^^xsd:date)
  DataPropertyAssertion(:p :b "2020-01-01"^^xsd:date)
)"#,
            true,
            Some("1 range(s) that cannot matter replaced"),
        ),
    ];

    for &(label, ofn, expect_share, expect_timing) in cases {
        let out = run_km_classify_with_env(
            label,
            ofn,
            &["--lenient", "--unknown-datatypes=free"],
            &[("KM_TIMING", "1")],
            20,
        );
        assert!(
            out.status.success(),
            "{label} failed: status={:?} stderr={}",
            out.status,
            String::from_utf8_lossy(&out.stderr)
        );
        let v = parse_json(&out, label);
        assert_eq!(v["consistent"].as_bool(), Some(true), "{label}: {v}");
        let notes: Vec<&str> = v["lenient"]
            .as_array()
            .expect("lenient notes")
            .iter()
            .filter_map(|x| x.as_str())
            .collect();
        assert_eq!(notes.len(), 2, "{label} expected base 2 notes, got {notes:?}");
        if expect_share {
            assert!(notes[1].contains("2 of them share"), "{label}: {notes:?}");
        }
        if let Some(needle) = expect_timing {
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert!(
                stderr.contains(needle),
                "{label} missing expected timing `{needle}` in stderr: {stderr}"
            );
        }
    }
}

/// Round-6 soundness check: hazardous shared/equated unknown-datatype literals
/// (cross-property disjoint ranges, functional equating distinct literals into
/// a pos/neg clash) must NEVER be called consistent, while same-property
/// disjoint `DataPropertyRange`s still prove inconsistent cleanly.
#[test]
fn r6_free_datatypes_soundness_hazards_preserve_clashes() {
    for (label, ofn) in [
        (
            "r6_haz_cross_prop_ranges",
            r#"Prefix(:=<http://example.org/h5#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/h5>
  Declaration(DataProperty(:p))
  Declaration(DataProperty(:q))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  DataPropertyRange(:p xsd:integer)
  DataPropertyRange(:q xsd:string)
  DataPropertyAssertion(:p :a "2020-01-01"^^xsd:date)
  DataPropertyAssertion(:q :b "2020-01-01"^^xsd:date)
)"#,
        ),
        (
            "r6_haz_func_equate_pos_neg",
            r#"Prefix(:=<http://example.org/h4h2#>)
Ontology(<http://example.org/h4h2>
  Declaration(Datatype(:myDt))
  Declaration(DataProperty(:p))
  Declaration(DataProperty(:q))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  FunctionalDataProperty(:p)
  DataPropertyAssertion(:p :a "v1"^^:myDt)
  DataPropertyAssertion(:p :a "v2"^^:myDt)
  DataPropertyAssertion(:q :b "v1"^^:myDt)
  NegativeDataPropertyAssertion(:q :b "v2"^^:myDt)
)"#,
        ),
    ] {
        let out = run_km_classify(
            label,
            ofn,
            &["--lenient", "--unknown-datatypes=free"],
            20,
        );
        if out.status.success() {
            let v = parse_json(&out, label);
            assert_eq!(
                v["consistent"].as_bool(),
                Some(false),
                "{label} must never return unsound consistent=true: {v}"
            );
        } else {
            assert_eq!(out.status.code(), Some(3), "{label}: {:?}", out.status);
        }
    }

    // Same-property disjoint DataPropertyRanges stay rc=0, consistent=false.
    let same_prop_disj = r#"Prefix(:=<http://example.org/h5same#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/h5same>
  Declaration(DataProperty(:p))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  DataPropertyRange(:p xsd:integer)
  DataPropertyRange(:p xsd:string)
  DataPropertyAssertion(:p :a "2020-01-01"^^xsd:date)
  DataPropertyAssertion(:p :b "2020-01-01"^^xsd:date)
)"#;
    let out_same = run_km_classify(
        "r6_same_prop_disj_ranges",
        same_prop_disj,
        &["--lenient", "--unknown-datatypes=free"],
        20,
    );
    assert!(out_same.status.success(), "stderr={}", String::from_utf8_lossy(&out_same.stderr));
    let v_same = parse_json(&out_same, "r6_same_prop_disj_ranges");
    assert_eq!(v_same["consistent"].as_bool(), Some(false), "{v_same}");
}

/// Round-6 BLOCKER #3 (`HDMPONTO --lenient --realize` shape):
/// When `O \ R` is consistent and `O` refuses due to an unsupported SWRL
/// built-in atom under `--lenient --realize`, KM must return rc=3 immediately
/// without launching a post-refusal Case-(a) `idle rules fallback`.
#[test]
fn r6_blocker3_no_post_refusal_case_a_fallback() {
    let ofn = r#"Prefix(:=<http://example.org/r6b3#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/r6b3>
  Declaration(Class(:A))
  Declaration(Class(:B))
  Declaration(DataProperty(:age))
  Declaration(NamedIndividual(:a))
  ClassAssertion(:A :a)
  DataPropertyAssertion(:age :a "42"^^xsd:integer)
  DLSafeRule(
    Body(ClassAtom(:A Variable(:x)) DataPropertyAtom(:age Variable(:x) Variable(:v))
         BuiltInAtom(<http://example.org/bi#customGreaterThan> Variable(:v) "18"^^xsd:integer))
    Head(ClassAtom(:B Variable(:x)))
  )
)"#;
    let out = run_km_classify_with_env(
        "r6_b3_realize_refusal",
        ofn,
        &["--lenient", "--unknown-datatypes=free", "--realize"],
        &[("KM_TIMING", "1")],
        20,
    );
    assert_eq!(out.status.code(), Some(3), "expected clean rc=3 refusal");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        !stderr.contains("idle rules fallback"),
        "post-refusal Case-(a) fallback must be removed: {stderr}"
    );
}

/// Agent a66 soundness regression: all `a65/issues/older_0{1,2,3}*.ofn`
/// witnesses, `owl:topDataProperty` / `owl:bottomDataProperty` guards, and
/// single-occurrence unknown literals under `FunctionalDataProperty` must
/// produce zero wrong answers across all free modes (`classify`, `--lenient`,
/// `--realize`, `--values`).
#[test]
fn a66_free_datatypes_older_01_02_03_and_gate_soundness() {
    let unsat_cases: &[(&str, &str)] = &[
        (
            "a66_older_01a",
            r#"Prefix(:=<http://example.org/a65#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Ontology(<http://example.org/a65>
  Declaration(DataProperty(:p))
  Declaration(DataProperty(:q))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  DataPropertyRange(:p DataOneOf("1"^^xsd:integer))
  DataPropertyAssertion(:p :a "2020-01-01"^^xsd:date)
  DataPropertyAssertion(:q :b "2020-01-01"^^xsd:date)
  NegativeDataPropertyAssertion(:q :b "1"^^xsd:integer)
)"#,
        ),
        (
            "a66_older_02",
            r#"Prefix(:=<http://example.org/a65#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Ontology(<http://example.org/a65>
  Declaration(DataProperty(:p))
  Declaration(DataProperty(:q))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  DataPropertyRange(:p DataUnionOf(xsd:integer DataOneOf("foo"^^xsd:string)))
  DataPropertyRange(:p xsd:string)
  DataPropertyRange(:q DataOneOf("bar"^^xsd:string))
  DataPropertyAssertion(:p :a "2020-01-01"^^xsd:date)
  DataPropertyAssertion(:q :b "2020-01-01"^^xsd:date)
)"#,
        ),
        (
            "a66_older_03a",
            r#"Prefix(:=<http://example.org/a65#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Ontology(<http://example.org/a65>
  Declaration(DataProperty(:p))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  ClassAssertion(ObjectComplementOf(DataMinCardinality(2 :p rdfs:Literal)) :a)
  ClassAssertion(ObjectComplementOf(DataMinCardinality(2 :p rdfs:Literal)) :b)
  DataPropertyAssertion(:p :a "2020-01-01"^^xsd:date)
  DataPropertyAssertion(:p :b "2020-01-01"^^xsd:date)
  DataPropertyAssertion(:p :a "1"^^xsd:integer)
  DataPropertyAssertion(:p :b "2"^^xsd:integer)
)"#,
        ),
        (
            "a66_older_03b",
            r#"Prefix(:=<http://example.org/a65#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Ontology(<http://example.org/a65>
  Declaration(Datatype(:myDt))
  Declaration(DataProperty(:p))
  Declaration(DataProperty(:q))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  ClassAssertion(ObjectComplementOf(DataMinCardinality(2 :p rdfs:Literal)) :a)
  DataPropertyAssertion(:p :a "v1"^^:myDt)
  DataPropertyAssertion(:p :a "v2"^^:myDt)
  DataPropertyAssertion(:q :b "v1"^^:myDt)
  NegativeDataPropertyAssertion(:q :b "v2"^^:myDt)
)"#,
        ),
        (
            "a66_bottom_sub_shared",
            r#"Prefix(:=<http://example.org/a66#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a66>
  Declaration(DataProperty(:p))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  SubDataPropertyOf(:p owl:bottomDataProperty)
  DataPropertyAssertion(:p :a "2020-01-01"^^xsd:date)
  DataPropertyAssertion(:p :b "2020-01-01"^^xsd:date)
)"#,
        ),
        (
            "a66_finite_range_bool_exhaust",
            r#"Prefix(:=<http://example.org/a66#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a66>
  Declaration(DataProperty(:p))
  Declaration(DataProperty(:q))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  DataPropertyRange(:p xsd:boolean)
  DataPropertyAssertion(:p :a "2020-01-01"^^xsd:date)
  DataPropertyAssertion(:q :b "2020-01-01"^^xsd:date)
  NegativeDataPropertyAssertion(:q :b "true"^^xsd:boolean)
  NegativeDataPropertyAssertion(:q :b "false"^^xsd:boolean)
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
            let label = format!("{cname}_{mname}");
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

    // older_01b: entails :B <= :C in every W7 model; must either entail :B <= :C or refuse rc=3.
    let older_01b = r#"Prefix(:=<http://example.org/a65#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a65>
  Declaration(Class(:B))
  Declaration(Class(:C))
  Declaration(DataProperty(:p))
  Declaration(DataProperty(:q))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  DataPropertyRange(:p DataOneOf("1"^^xsd:integer))
  DataPropertyAssertion(:p :a "2020-01-01"^^xsd:date)
  DataPropertyAssertion(:q :b "2020-01-01"^^xsd:date)
  SubClassOf(:B ObjectOneOf(:b))
  SubClassOf(DataHasValue(:q "1"^^xsd:integer) :C)
)"#;
    for &(mname, args) in modes {
        let label = format!("a66_older_01b_{mname}");
        let out = run_km_classify(&label, older_01b, args, 20);
        if out.status.success() {
            let (cons, _unsat, subs) = normalized_answer(&out, &label);
            assert!(cons, "{label}: expected consistent");
            assert!(
                subs.contains(&(":B".to_string(), ":C".to_string())),
                "{label}: incomplete answer missing (:B, :C): {subs:?}"
            );
        } else {
            assert_eq!(out.status.code(), Some(3), "{label}: {:?}", out.status);
        }
    }

    // Rule A exactness (a65/blocker_01a): distinct single-occurrence unknown
    // literals under FunctionalDataProperty + OWL 2 literal keep exact base parity.
    let b01a = r#"Prefix(:=<http://example.org/a65#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a65>
  Declaration(DataProperty(:p))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  Declaration(NamedIndividual(:c))
  FunctionalDataProperty(:p)
  DataPropertyAssertion(:p :a "2020-01-01"^^xsd:date)
  DataPropertyAssertion(:p :b "2020-01-02"^^xsd:date)
  DataPropertyAssertion(:p :c "1"^^xsd:integer)
)"#;
    let out_b01a = run_km_classify(
        "a66_ruleA_b01a",
        b01a,
        &["--lenient", "--unknown-datatypes=free"],
        20,
    );
    assert!(
        out_b01a.status.success(),
        "Rule A must preserve base parity: stderr={}",
        String::from_utf8_lossy(&out_b01a.stderr)
    );
    let v_b01a = parse_json(&out_b01a, "a66_ruleA_b01a");
    assert_eq!(v_b01a["consistent"].as_bool(), Some(true), "{v_b01a}");
}

/// Agent a66 round-2 regression (a67 blockers B1, B2 and minor M2):
/// removing textual `.replace("rdfs:Literal", rdfs)` and raw `text.contains`
/// keeps `"rdfs:Literal"^^xsd:string`, `# <rdfs:Literal>`, and full IRIs
/// containing `rdfs:Literal` verbatim across all modes.
#[test]
fn a66_r2_rdfs_literal_substrings_and_full_iris() {
    let exact_cases: &[(&str, &str, bool, &[&str])] = &[
        (
            "a67_b01a",
            r#"Prefix(:=<http://example.org/a67#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a67/b01a>
  Declaration(Class(<rdfs:Literal>))
  Declaration(DataProperty(:p))
  Declaration(NamedIndividual(:a))
  DataPropertyRange(:p DataUnionOf(xsd:integer xsd:int DataOneOf("rdfs:Literal"^^xsd:string)))
  DataPropertyAssertion(:p :a "rdfs:Literal"^^xsd:string)
)"#,
            true,
            &[],
        ),
        (
            "a67_b01b",
            r#"Prefix(:=<http://example.org/a67#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a67/b01b>
  # Note: mentions <rdfs:Literal> in a comment!
  Declaration(DataProperty(:p))
  Declaration(NamedIndividual(:a))
  DataPropertyRange(:p DataUnionOf(xsd:integer xsd:int DataOneOf("rdfs:Literal"^^xsd:string)))
  DataPropertyAssertion(:p :a "rdfs:Literal"^^xsd:string)
)"#,
            true,
            &[],
        ),
        (
            "a67_b01c",
            r#"Prefix(:=<http://example.org/a67#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a67/b01c>
  Declaration(Class(<rdfs:Literal>))
  Declaration(DataProperty(:p))
  Declaration(NamedIndividual(:a))
  DataPropertyRange(:p DataUnionOf(xsd:integer xsd:int DataOneOf("rdfs:Literal"^^xsd:string)))
  DataPropertyAssertion(:p :a "<http://www.w3.org/2000/01/rdf-schema#Literal>"^^xsd:string)
)"#,
            false,
            &[],
        ),
        (
            "a67_b01d",
            r#"Prefix(:=<http://example.org/a67#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a67/b01d>
  Declaration(Class(<rdfs:Literal>))
  Declaration(Class(:B))
  Declaration(DataProperty(:p))
  SubClassOf(:B DataAllValuesFrom(:p DataUnionOf(xsd:integer xsd:int DataOneOf("rdfs:Literal"^^xsd:string))))
  SubClassOf(:B DataHasValue(:p "rdfs:Literal"^^xsd:string))
)"#,
            true,
            &[],
        ),
        (
            "a67_b01e",
            r#"Prefix(:=<http://example.org/a67#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a67/b01e>
  Declaration(Class(<rdfs:Literal>))
  Declaration(Class(:B))
  Declaration(DataProperty(:p))
  SubClassOf(:B DataAllValuesFrom(:p DataUnionOf(xsd:integer xsd:int DataOneOf("rdfs:Literal"^^xsd:string))))
  SubClassOf(:B DataHasValue(:p "<http://www.w3.org/2000/01/rdf-schema#Literal>"^^xsd:string))
)"#,
            true,
            &[":B"],
        ),
        (
            "a67_omitted_rdfs_and_custom_xsd_union",
            r#"Prefix(:=<http://example.org/a67#>)
Prefix(myxsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a67/myxsd>
  Declaration(Class(<rdfs:Literal>))
  Declaration(DataProperty(:p))
  Declaration(NamedIndividual(:a))
  DataPropertyRange(:p DataUnionOf(myxsd:integer myxsd:int DataOneOf("rdfs:Literal"^^myxsd:string)))
  DataPropertyAssertion(:p :a "rdfs:Literal"^^myxsd:string)
)"#,
            true,
            &[],
        ),
        (
            "a67_prefix_aliased_verbatim_rdfs_literal",
            r#"Prefix(:=<http://example.org/a67#>)
Prefix(a:=<rdfs:>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a67/aliased_verbatim>
  Declaration(Class(a:Literal))
  Declaration(DataProperty(:p))
  Declaration(NamedIndividual(:a))
  DataPropertyRange(:p DataUnionOf(xsd:integer xsd:int DataOneOf("rdfs:Literal"^^xsd:string)))
  DataPropertyAssertion(:p :a "rdfs:Literal"^^xsd:string)
)"#,
            true,
            &[],
        ),
    ];

    let all_modes: &[(&str, &[&str])] = &[
        ("len_cls", &["--lenient", "--unknown-datatypes=free"]),
        ("free_cls", &["--unknown-datatypes=free"]),
        ("len_real", &["--lenient", "--unknown-datatypes=free", "--realize"]),
        ("len_vals", &["--lenient", "--unknown-datatypes=free", "--realize", "--values"]),
    ];

    for &(cname, ofn, exp_cons, exp_unsat) in exact_cases {
        for &(mname, args) in all_modes {
            let label = format!("{cname}_{mname}");
            let out = run_km_classify(&label, ofn, args, 20);
            assert!(
                out.status.success(),
                "{label} failed: status={:?} stderr={}",
                out.status,
                String::from_utf8_lossy(&out.stderr)
            );
            let (cons, unsat, _) = normalized_answer(&out, &label);
            assert_eq!(cons, exp_cons, "{label} wrong consistency");
            let expected: BTreeSet<String> = exp_unsat.iter().map(|s| (*s).to_string()).collect();
            assert_eq!(unsat, expected, "{label} wrong unsat");
        }
    }

    // B2a, B2b, and full-IRI property containing `rdfs:Literal` (both comment
    // and logical <rdfs:Literal> triggers): must answer exact truth in lenient
    // mode (never rc=2 parse error) and exact truth or rc=3 in all other modes.
    let b2_cases: &[(&str, &str, bool)] = &[
        (
            "a67_b02a_comment",
            r#"Prefix(:=<http://example.org/a67#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a67/b02a>
  # comment <rdfs:Literal>
  Declaration(DataProperty(:p))
  NegativeDataPropertyAssertion(:p <http://example.org/rdfs:Literal> "2020-01-01"^^xsd:date)
)"#,
            true,
        ),
        (
            "a67_b02a_decl",
            r#"Prefix(:=<http://example.org/a67#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a67/b02ad>
  Declaration(Class(<rdfs:Literal>))
  Declaration(DataProperty(:p))
  NegativeDataPropertyAssertion(:p <http://example.org/rdfs:Literal> "2020-01-01"^^xsd:date)
)"#,
            true,
        ),
        (
            "a67_b02b_ind",
            r#"Prefix(:=<http://example.org/a67#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a67/b02b>
  Declaration(Class(<rdfs:Literal>))
  Declaration(Class(:C))
  Declaration(DataProperty(:p))
  Declaration(NamedIndividual(<http://example.org/rdfs:Literal>))
  SubClassOf(DataSomeValuesFrom(:p rdfs:Literal) :C)
  ClassAssertion(ObjectComplementOf(:C) <http://example.org/rdfs:Literal>)
  DataPropertyAssertion(:p <http://example.org/rdfs:Literal> "2020-01-01"^^xsd:date)
)"#,
            false,
        ),
        (
            "a67_b02c_prop",
            r#"Prefix(:=<http://example.org/a67#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a67/b02c>
  Declaration(Class(<rdfs:Literal>))
  Declaration(Class(:C))
  Declaration(DataProperty(<http://example.org/rdfs:Literal>))
  Declaration(NamedIndividual(:a))
  SubClassOf(DataSomeValuesFrom(<http://example.org/rdfs:Literal> rdfs:Literal) :C)
  ClassAssertion(ObjectComplementOf(:C) :a)
  DataPropertyAssertion(<http://example.org/rdfs:Literal> :a "2020-01-01"^^xsd:date)
)"#,
            false,
        ),
    ];

    for &(cname, ofn, exp_cons) in b2_cases {
        for &(mname, args) in all_modes {
            let label = format!("{cname}_{mname}");
            let out = run_km_classify(&label, ofn, args, 20);
            if out.status.success() {
                let v = parse_json(&out, &label);
                assert_eq!(v["consistent"].as_bool(), Some(exp_cons), "{label}: {v}");
                assert!(v["approximate"].is_null(), "{label}: {v}");
            } else {
                assert!(
                    mname != "len_cls" && out.status.code() == Some(3),
                    "{label} unexpected failure: status={:?} stderr={}",
                    out.status,
                    String::from_utf8_lossy(&out.stderr)
                );
            }
        }
    }
}
