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
        .env("KM_JSON_GRAPH_EDGES", "1")
        .env("KM_THREADS", "1")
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

fn sitbac_witness_ofn(include_object_clash_rule: bool, dormant_body_class: bool) -> String {
    let mut lines = vec![
        "Prefix(:=<http://example.org/sitw#>)".to_string(),
        "Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)".to_string(),
        "Ontology(<http://example.org/sitw>".to_string(),
        "Declaration(Class(:Sit))".to_string(),
        "Declaration(Class(:Dormant))".to_string(),
        "Declaration(Class(:Good))".to_string(),
        "Declaration(Class(:Bad))".to_string(),
        "Declaration(Class(:Many))".to_string(),
        "Declaration(Class(:SubMany))".to_string(),
        "Declaration(ObjectProperty(:r))".to_string(),
        "Declaration(ObjectProperty(:h))".to_string(),
        "Declaration(DataProperty(:dt))".to_string(),
        "Declaration(NamedIndividual(:s0))".to_string(),
        "DisjointClasses(:Good :Bad)".to_string(),
        "ClassAssertion(:Sit :s0)".to_string(),
        "ClassAssertion(:Good :s0)".to_string(),
        "FunctionalDataProperty(:dt)".to_string(),
        "DataPropertyAssertion(:dt :s0 \"2008-03-27\"^^xsd:date)".to_string(),
        "SubClassOf(:SubMany :Many)".to_string(),
        "SubClassOf(:Many ObjectMaxCardinality(4 :h))".to_string(),
        "ClassAssertion(:Many :s0)".to_string(),
    ];
    for i in 0..16 {
        lines.push(format!("Declaration(NamedIndividual(:m{i}))"));
        lines.push(format!("ClassAssertion(:Sit :m{i})"));
        lines.push(format!("ObjectPropertyAssertion(:h :s0 :m{i})"));
        lines.push(format!("SubClassOf(:Many ObjectHasValue(:h :m{i}))"));
        lines.push(format!(
            "DataPropertyAssertion(:dt :m{i} \"2008-03-27\"^^xsd:date)"
        ));
    }
    lines.push("ObjectPropertyAssertion(:r :s0 :m0)".to_string());
    if include_object_clash_rule {
        lines.push(
            "DLSafeRule(Body(ClassAtom(:Sit Variable(:x)) ObjectPropertyAtom(:r Variable(:x) Variable(:y))) Head(ClassAtom(:Bad Variable(:x))))"
                .to_string(),
        );
    }
    let body_cls = if dormant_body_class { ":Dormant" } else { ":Sit" };
    lines.push(format!(
        "DLSafeRule(Body(ClassAtom({body_cls} Variable(:x)) ObjectPropertyAtom(:r Variable(:x) Variable(:y)) DataPropertyAtom(:dt Variable(:x) Variable(:v))) Head(ClassAtom(:Bad Variable(:x))))"
    ));
    if !dormant_body_class {
        lines.push(
            "DLSafeRule(Body(ClassAtom(:Sit Variable(:x)) ObjectPropertyAtom(:r Variable(:x) Variable(:y)) BuiltInAtom(<http://example.org/bi#custom> Variable(:x) Variable(:y))) Head(ClassAtom(:Bad Variable(:x))))"
                .to_string(),
        );
    }
    lines.push(")".to_string());
    lines.join("\n") + "\n"
}

#[test]
fn sitbac_asserted_rules_inconsistent_witness_under_lenient() {
    let ofn = sitbac_witness_ofn(true, false);
    let out = run_km_classify(
        "sitbac_inconsistent",
        &ofn,
        &["--lenient", "--unknown-datatypes=free"],
        30,
    );
    let (consistent, unsat, subs) = normalized_answer(&out, "sitbac_inconsistent");
    assert!(!consistent, "expected inconsistent ontology");
    assert!(unsat.is_empty());
    assert!(subs.is_empty());
}

#[test]
fn sitbac_asserted_rules_consistent_witness_under_lenient() {
    let ofn = sitbac_witness_ofn(false, false);
    let out = run_km_classify(
        "sitbac_consistent",
        &ofn,
        &["--lenient", "--unknown-datatypes=free"],
        30,
    );
    let (consistent, unsat, subs) = normalized_answer(&out, "sitbac_consistent");
    assert!(consistent);
    assert!(unsat.is_empty(), "unexpected unsat: {unsat:?}");
    let expected: BTreeSet<(String, String)> = [(":SubMany".to_string(), ":Many".to_string())]
        .into_iter()
        .collect();
    assert_eq!(subs, expected);
}

#[test]
fn idle_rule_sandwich_with_foreign_date_avoids_cb_cardinality_blowup() {
    let ofn = sitbac_witness_ofn(false, true);
    let out = run_km_classify(
        "sitbac_idle_date",
        &ofn,
        &["--lenient", "--unknown-datatypes=free"],
        30,
    );
    let (consistent, unsat, subs) = normalized_answer(&out, "sitbac_idle_date");
    assert!(consistent);
    assert!(unsat.is_empty(), "unexpected unsat: {unsat:?}");
    let expected: BTreeSet<(String, String)> = [(":SubMany".to_string(), ":Many".to_string())]
        .into_iter()
        .collect();
    assert_eq!(subs, expected);
}
