//! Independent adversarial review tests for release 2.1.1b+ fixes:
//! - F8 (`faa6b5102`): value-singleton blocking/caching exclusion and eager merge drain
//! - F9 (`7cd726e00`): fast at-least/at-most clash check and pairwise-distinct clique clash
//! - F10 (`84be83bdb`): isolated data-property cardinality threshold-class rewrite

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
    let dir = std::env::temp_dir().join(format!("km-rel211-a80-{}", std::process::id()));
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
    if !extra_args.contains(&"--realize") && !extra_args.contains(&"--data-properties") {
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
    assert_no_internal_leaks(&v, name);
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
    if let Some(arr) = v["subsumptions"].as_array() {
        for pair in arr {
            let a = pair[0].as_str().expect("sub");
            let b = pair[1].as_str().expect("sup");
            if a != b && !is_top_or_bot(a) && !is_top_or_bot(b) && !unsat.contains(a) && !unsat.contains(b) {
                adj.entry(a.to_string()).or_default().push(b.to_string());
                nodes.insert(a.to_string());
                nodes.insert(b.to_string());
            }
        }
    } else if let Some(map) = v["subsumptions"].as_object() {
        for (a, bs) in map {
            if is_top_or_bot(a) || unsat.contains(a) {
                continue;
            }
            for b_val in bs.as_array().expect("sup list") {
                let b = b_val.as_str().expect("sup");
                if a != b && !is_top_or_bot(b) && !unsat.contains(b) {
                    adj.entry(a.clone()).or_default().push(b.to_string());
                    nodes.insert(a.clone());
                    nodes.insert(b.to_string());
                }
            }
        }
    }
    let mut subs = BTreeSet::new();
    for start in &nodes {
        let mut seen = HashSet::new();
        let mut stack = vec![start.clone()];
        while let Some(cur) = stack.pop() {
            if let Some(nexts) = adj.get(&cur) {
                for nxt in nexts {
                    if seen.insert(nxt.clone()) {
                        stack.push(nxt.clone());
                    }
                }
            }
        }
        seen.remove(start);
        for sup in seen {
            subs.insert((start.clone(), sup));
        }
    }
    (true, unsat, subs)
}

fn normalized_types(out: &Output, name: &str) -> (bool, BTreeSet<(String, String)>) {
    assert!(
        out.status.success(),
        "{name} failed (status={:?}):\n{}",
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
    let v: serde_json::Value =
        serde_json::from_slice(&out.stdout).expect("parse realization JSON");
    assert_no_internal_leaks(&v, name);
    let consistent = v["consistent"].as_bool().expect("consistent bool");
    let mut types = BTreeSet::new();
    if consistent {
        if let Some(map) = v["types"].as_object() {
            for (ind, clss) in map {
                for c in clss.as_array().expect("types list") {
                    let cs = c.as_str().expect("class str");
                    if !is_top_or_bot(cs) {
                        types.insert((ind.clone(), cs.to_string()));
                    }
                }
            }
        } else if let Some(arr) = v["types"].as_array() {
            for pair in arr {
                let i = pair[0].as_str().expect("ind");
                let c = pair[1].as_str().expect("cls");
                if !is_top_or_bot(c) {
                    types.insert((i.to_string(), c.to_string()));
                }
            }
        }
    }
    (consistent, types)
}

fn assert_no_internal_leaks(v: &serde_json::Value, name: &str) {
    let text = v.to_string();
    assert!(
        !text.contains("urn:km:internal:") && !text.contains("__dt__"),
        "{name} leaked internal IRI in output: {text}"
    );
}

#[test]
fn f8_non_f2_value_singleton_blocking_witnesses() {
    // Non-F2 witnesses that ALREADY returned wrong consistent=true in KM 2.1.0
    // (before F2 10bde8bfe): R <= D with |D|=inf and finite |R|=2, forcing
    // Thing <= >=3 :p.D on 2 values so node1 anywhere-blocked distinct siblings.
    let e02_int12_max2 = r#"Prefix(:=<http://example.org/a80f8#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a80f8/e02>
  Declaration(Class(:A))
  Declaration(Class(:B))
  Declaration(ObjectProperty(:r))
  Declaration(DataProperty(:p))
  DataPropertyRange(:p DatatypeRestriction(xsd:integer xsd:minInclusive "1"^^xsd:integer xsd:maxInclusive "2"^^xsd:integer))
  SubClassOf(:B DataSomeValuesFrom(:p xsd:string))
  EquivalentClasses(:A DataMaxCardinality(2 :p xsd:integer))
  SubClassOf(:A ObjectSomeValuesFrom(:r :B))
  FunctionalObjectProperty(:r)
)
"#;
    let e06_oneof12_max2 = r#"Prefix(:=<http://example.org/a80f8#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a80f8/e06>
  Declaration(Class(:A))
  Declaration(Class(:B))
  Declaration(ObjectProperty(:r))
  Declaration(DataProperty(:p))
  DataPropertyRange(:p DataOneOf("1"^^xsd:integer "2"^^xsd:integer))
  SubClassOf(:B DataSomeValuesFrom(:p xsd:string))
  EquivalentClasses(:A DataMaxCardinality(2 :p xsd:integer))
  SubClassOf(:A ObjectSomeValuesFrom(:r :B))
  FunctionalObjectProperty(:r)
)
"#;
    for &(wname, ofn) in &[
        ("f8_e02_int12_max2", e02_int12_max2),
        ("f8_e06_oneof12_max2", e06_oneof12_max2),
    ] {
        for &(mode, args, env) in &[
            ("auto_strict", &[][..], &[][..]),
            ("auto_lenient", &["--lenient", "--unknown-datatypes=free"][..], &[][..]),
            ("ht_bridge", &["--lenient", "--unknown-datatypes=free"][..], &[("KM_ROUTE", "ht_bridge")][..]),
            ("production_all1", &["--lenient", "--unknown-datatypes=free"][..], &[("KM_ROUTE", "production_all1")][..]),
        ] {
            let label = format!("{wname}_{mode}");
            let out = run_km_classify_with_env(&label, ofn, args, env, 15);
            let (cons, _, _) = normalized_answer(&out, &label);
            assert!(!cons, "{label} must be inconsistent");
        }
    }
}

#[test]
fn f8_value_singleton_holes_and_termination() {
    // Audit checks: leaf_only ancestor caching, indirect-blocked value-singleton,
    // inverse-role late value-singleton, sub-properties sharing a value-singleton,
    // float/double -0.0 vs +0.0 distinctness vs decimal equality, DDB backtrack,
    // and cyclic transitive+inverse termination.
    let ofn = r#"Prefix(:=<http://example.org/a80f8h#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a80f8h/audit>
  Declaration(Class(:Leaf))
  Declaration(Class(:Bad))
  Declaration(Class(:LeafParentUnsat))
  Declaration(Class(:Cycle))
  Declaration(Class(:CycleStartUnsat))
  Declaration(Class(:KickUnsat))
  Declaration(Class(:InvStartUnsat))
  Declaration(Class(:InvMidUnsat))
  Declaration(Class(:InvEnd))
  Declaration(Class(:SubPropMin2Unsat))
  Declaration(Class(:SubPropMax1Sat))
  Declaration(Class(:FltZeroMin2Sat))
  Declaration(Class(:FltZeroMin3Unsat))
  Declaration(Class(:DecZeroMin2Unsat))
  Declaration(Class(:DdbSat))
  Declaration(Class(:DdbBranch))
  Declaration(Class(:DdbForcedUnsat))
  Declaration(Class(:TransCycleA))
  Declaration(Class(:TransCycleB))
  Declaration(ObjectProperty(:r))
  Declaration(ObjectProperty(:ri))
  Declaration(ObjectProperty(:s))
  Declaration(ObjectProperty(:tr))
  Declaration(ObjectProperty(:tri))
  Declaration(DataProperty(:p))
  Declaration(DataProperty(:p1))
  Declaration(DataProperty(:p2))
  Declaration(DataProperty(:q))
  Declaration(DataProperty(:pf))
  Declaration(DataProperty(:pd))

  InverseObjectProperties(:r :ri)
  TransitiveObjectProperty(:tr)
  InverseObjectProperties(:tr :tri)
  SubDataPropertyOf(:p1 :q)
  SubDataPropertyOf(:p2 :q)
  DataPropertyRange(:p xsd:positiveInteger)
  DataPropertyRange(:q xsd:positiveInteger)
  DataPropertyRange(:pf xsd:float)
  DataPropertyRange(:pd xsd:decimal)

  SubClassOf(:Leaf ObjectAllValuesFrom(:s :Bad))
  SubClassOf(:LeafParentUnsat ObjectSomeValuesFrom(:r :Leaf))
  SubClassOf(:LeafParentUnsat ObjectAllValuesFrom(:r DataMinCardinality(2 :p DatatypeRestriction(xsd:decimal xsd:minInclusive "0.5"^^xsd:decimal xsd:maxInclusive "1.8"^^xsd:decimal))))

  SubClassOf(:Cycle ObjectSomeValuesFrom(:r :Cycle))
  SubClassOf(:Cycle DataSomeValuesFrom(:p DatatypeRestriction(xsd:decimal xsd:minInclusive "0.5"^^xsd:decimal xsd:maxInclusive "1.8"^^xsd:decimal)))
  SubClassOf(:CycleStartUnsat ObjectIntersectionOf(:Cycle ObjectSomeValuesFrom(:r :KickUnsat)))
  SubClassOf(:KickUnsat DataMinCardinality(2 :p DatatypeRestriction(xsd:decimal xsd:minInclusive "0.5"^^xsd:decimal xsd:maxInclusive "1.8"^^xsd:decimal)))

  SubClassOf(:InvStartUnsat ObjectSomeValuesFrom(:r :InvMidUnsat))
  SubClassOf(:InvMidUnsat ObjectSomeValuesFrom(:r :InvEnd))
  SubClassOf(:InvEnd ObjectAllValuesFrom(:ri DataMinCardinality(2 :p DatatypeRestriction(xsd:decimal xsd:minInclusive "0.5"^^xsd:decimal xsd:maxInclusive "1.8"^^xsd:decimal))))
  SubClassOf(:InvMidUnsat DataSomeValuesFrom(:p DatatypeRestriction(xsd:decimal xsd:minInclusive "0.5"^^xsd:decimal xsd:maxInclusive "1.8"^^xsd:decimal)))

  SubClassOf(:SubPropMin2Unsat ObjectIntersectionOf(DataHasValue(:p1 "1"^^xsd:integer) DataHasValue(:p2 "01"^^xsd:integer) DataMinCardinality(2 :q DataOneOf("1"^^xsd:integer))))
  SubClassOf(:SubPropMax1Sat ObjectIntersectionOf(DataHasValue(:p1 "1"^^xsd:integer) DataHasValue(:p2 "1.0"^^xsd:decimal) DataMaxCardinality(1 :q xsd:decimal)))

  SubClassOf(:FltZeroMin2Sat DataMinCardinality(2 :pf DataOneOf("-0.0"^^xsd:float "+0.0"^^xsd:float)))
  SubClassOf(:FltZeroMin3Unsat DataMinCardinality(3 :pf DataOneOf("-0.0"^^xsd:float "+0.0"^^xsd:float)))
  SubClassOf(:DecZeroMin2Unsat DataMinCardinality(2 :pd DataOneOf("-0.0"^^xsd:decimal "+0.0"^^xsd:decimal "0"^^xsd:integer)))

  SubClassOf(:DdbSat ObjectUnionOf(
    DataMinCardinality(2 :p DatatypeRestriction(xsd:decimal xsd:minInclusive "0.5"^^xsd:decimal xsd:maxInclusive "1.8"^^xsd:decimal))
    :DdbBranch))
  SubClassOf(:DdbBranch DataSomeValuesFrom(:p DatatypeRestriction(xsd:decimal xsd:minInclusive "0.5"^^xsd:decimal xsd:maxInclusive "1.8"^^xsd:decimal)))
  SubClassOf(:DdbForcedUnsat ObjectIntersectionOf(:DdbSat ObjectComplementOf(:DdbBranch)))

  SubClassOf(:TransCycleA ObjectIntersectionOf(ObjectSomeValuesFrom(:tr :TransCycleB) DataHasValue(:p "1"^^xsd:integer)))
  SubClassOf(:TransCycleB ObjectIntersectionOf(ObjectSomeValuesFrom(:tr :TransCycleA) DataHasValue(:p "2"^^xsd:integer) ObjectAllValuesFrom(:tri :TransCycleA)))
)
"#;
    for &(label, env) in &[
        ("f8_holes_auto", &[][..]),
        ("f8_holes_ht_bridge", &[("KM_ROUTE", "ht_bridge")][..]),
    ] {
        let out = run_km_classify_with_env(
            label,
            ofn,
            &["--lenient", "--unknown-datatypes=free"],
            env,
            15,
        );
        let (cons, unsat, _) = normalized_answer(&out, label);
        assert!(cons, "{label} must be consistent");
        assert_eq!(
            unsat,
            BTreeSet::from([
                ":LeafParentUnsat".to_string(),
                ":CycleStartUnsat".to_string(),
                ":KickUnsat".to_string(),
                ":InvStartUnsat".to_string(),
                ":InvMidUnsat".to_string(),
                ":SubPropMin2Unsat".to_string(),
                ":FltZeroMin3Unsat".to_string(),
                ":DecZeroMin2Unsat".to_string(),
                ":DdbForcedUnsat".to_string(),
            ]),
            "{label} unexpected unsat set"
        );
    }
}

#[test]
fn f9_fast_clash_role_hierarchy_inverse_and_neg_all() {
    // Directly kills F9 mutants:
    //  - M_F9_01 (flipped ht_role_subsumes): >=3 :sup.C & <=2 :sub.C is SAT
    //  - M_F9_02 (dropped !link.negated): >=3 :ri.C & <=2 :s.C (with r^-=ri, r<=s) is SAT
    //  - M_F9_03 (dropped unqualified_only): ~All(r, C) & <=0 r.C is SAT, ~All(r, C) & <=0 r is UNSAT
    // Plus ObjectHasSelf, transitive super-roles, and role chains.
    let ofn = r#"Prefix(:=<http://example.org/a80f9#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/a80f9/fast_clash>
  Declaration(Class(:C))
  Declaration(Class(:D))
  Declaration(Class(:AllRC))
  Declaration(Class(:SupMinSubMaxSat))
  Declaration(Class(:SubMinSupMaxUnsat))
  Declaration(Class(:InvMinSupMaxSat))
  Declaration(Class(:SubMinInvSupMaxSat))
  Declaration(Class(:InvSubMinInvSupMaxUnsat))
  Declaration(Class(:NegAllQualZeroSat))
  Declaration(Class(:NegAllUnqualZeroUnsat))
  Declaration(Class(:SelfZeroUnsat))
  Declaration(Class(:SelfOtherZeroSat))
  Declaration(Class(:TransSubClashUnsat))
  Declaration(ObjectProperty(:r))
  Declaration(ObjectProperty(:ri))
  Declaration(ObjectProperty(:s))
  Declaration(ObjectProperty(:si))
  Declaration(ObjectProperty(:t))

  InverseObjectProperties(:r :ri)
  InverseObjectProperties(:s :si)
  SubObjectPropertyOf(:r :s)
  SubObjectPropertyOf(:s :t)
  TransitiveObjectProperty(:t)
  DisjointClasses(:C :D)

  EquivalentClasses(:AllRC ObjectAllValuesFrom(:r :C))

  SubClassOf(:SupMinSubMaxSat ObjectIntersectionOf(
    ObjectMinCardinality(3 :s :C)
    ObjectMaxCardinality(2 :r :C)))
  SubClassOf(:SubMinSupMaxUnsat ObjectIntersectionOf(
    ObjectMinCardinality(3 :r :C)
    ObjectMaxCardinality(2 :s :C)))

  SubClassOf(:InvMinSupMaxSat ObjectIntersectionOf(
    ObjectMinCardinality(3 :ri :C)
    ObjectMaxCardinality(2 :s :C)))
  SubClassOf(:SubMinInvSupMaxSat ObjectIntersectionOf(
    ObjectMinCardinality(3 :r :C)
    ObjectMaxCardinality(2 :si :C)))
  SubClassOf(:InvSubMinInvSupMaxUnsat ObjectIntersectionOf(
    ObjectMinCardinality(3 :ri :C)
    ObjectMaxCardinality(2 :si :C)))

  SubClassOf(:NegAllQualZeroSat ObjectIntersectionOf(
    ObjectComplementOf(:AllRC)
    ObjectMaxCardinality(0 :r :C)))
  SubClassOf(:NegAllUnqualZeroUnsat ObjectIntersectionOf(
    ObjectComplementOf(:AllRC)
    ObjectMaxCardinality(0 :r)))

  SubClassOf(:SelfZeroUnsat ObjectIntersectionOf(
    ObjectHasSelf(:r)
    :C
    ObjectMaxCardinality(0 :s :C)))
  SubClassOf(:SelfOtherZeroSat ObjectIntersectionOf(
    ObjectHasSelf(:r)
    :D
    ObjectMaxCardinality(0 :s :C)))

  SubClassOf(:TransSubClashUnsat ObjectIntersectionOf(
    ObjectMinCardinality(4 :r :C)
    ObjectMaxCardinality(3 :s :C)
    ObjectAllValuesFrom(:t :C)))
)
"#;
    for &(label, env) in &[
        ("f9_fast_clash_auto", &[][..]),
        ("f9_fast_clash_ht_bridge", &[("KM_ROUTE", "ht_bridge")][..]),
    ] {
        let out = run_km_classify_with_env(
            label,
            ofn,
            &["--lenient", "--unknown-datatypes=free"],
            env,
            15,
        );
        let (cons, unsat, _) = normalized_answer(&out, label);
        assert!(cons, "{label} must be consistent");
        assert_eq!(
            unsat,
            BTreeSet::from([
                ":SubMinSupMaxUnsat".to_string(),
                ":InvSubMinInvSupMaxUnsat".to_string(),
                ":NegAllUnqualZeroUnsat".to_string(),
                ":SelfZeroUnsat".to_string(),
                ":TransSubClashUnsat".to_string(),
            ]),
            "{label} unexpected unsat set"
        );
    }
}

#[test]
fn f9_partial_clique_soundness_and_off_by_one() {
    // Kills M_F9_06 (cardinality vs cardinality+1 clique threshold):
    // 3 r-successors with <=2 r and only a 2-clique {x1, x2} is SAT (merge x3=x1).
    let partial_clique_sat = r#"Prefix(:=<http://example.org/a80f9c#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/a80f9c/partial_sat>
  Declaration(Class(:A))
  Declaration(Class(:B))
  Declaration(Class(:C))
  Declaration(ObjectProperty(:r))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:x1))
  Declaration(NamedIndividual(:x2))
  Declaration(NamedIndividual(:x3))
  Declaration(NamedIndividual(:x4))
  ObjectPropertyAssertion(:r :a :x1)
  ObjectPropertyAssertion(:r :a :x2)
  ObjectPropertyAssertion(:r :a :x3)
  ObjectPropertyAssertion(:r :a :x4)
  ClassAssertion(:C :x1)
  ClassAssertion(:C :x2)
  ClassAssertion(:C :x3)
  ClassAssertion(ObjectMaxCardinality(2 :r) :a)
  DifferentIndividuals(:x1 :x2)
  SameIndividual(:x3 :x4)
  DisjointClasses(:A :B)
  ClassAssertion(:A :x1)
  ClassAssertion(:B :x2)
)
"#;
    for &(label, env) in &[
        ("f9_clique_sat_auto", &[][..]),
        ("f9_clique_sat_ht_bridge", &[("KM_ROUTE", "ht_bridge")][..]),
    ] {
        let out = run_km_classify_with_env(
            label,
            partial_clique_sat,
            &["--lenient", "--unknown-datatypes=free"],
            env,
            15,
        );
        let (cons, unsat, _) = normalized_answer(&out, label);
        assert!(cons, "{label} must be consistent (only a 2-clique under <=2 r)");
        assert!(unsat.is_empty(), "{label} no class is unsat");
    }
    // Also verify sound realization: x4 inherits :C from SameIndividual(x3, x4),
    // and neither x3 nor x4 is falsely entailed to be in :A or :B (x3=x1 and x3=x2 both valid).
    let real_out = run_km_classify_with_env(
        "f9_clique_sat_realize",
        partial_clique_sat,
        &["--lenient", "--unknown-datatypes=free", "--realize"],
        &[],
        15,
    );
    let (rcons, types) = normalized_types(&real_out, "f9_clique_sat_realize");
    assert!(rcons);
    assert!(types.contains(&(":x4".to_string(), ":C".to_string())));
    assert!(!types.contains(&(":x3".to_string(), ":A".to_string())));
    assert!(!types.contains(&(":x3".to_string(), ":B".to_string())));
    assert!(!types.contains(&(":x4".to_string(), ":A".to_string())));
    assert!(!types.contains(&(":x4".to_string(), ":B".to_string())));

    // Exact (k+1)-clique under <=k r MUST clash as inconsistent (auto route).
    let full_clique_unsat = r#"Prefix(:=<http://example.org/a80f9c#>)
Ontology(<http://example.org/a80f9c/clique_unsat>
  Declaration(Class(:C))
  Declaration(ObjectProperty(:r))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:x1))
  Declaration(NamedIndividual(:x2))
  Declaration(NamedIndividual(:x3))
  ObjectPropertyAssertion(:r :a :x1)
  ObjectPropertyAssertion(:r :a :x2)
  ObjectPropertyAssertion(:r :a :x3)
  ClassAssertion(:C :x1)
  ClassAssertion(:C :x2)
  ClassAssertion(:C :x3)
  ClassAssertion(ObjectMaxCardinality(2 :r) :a)
  DifferentIndividuals(:x1 :x2 :x3)
)
"#;
    let out = run_km_classify_with_env(
        "f9_clique_unsat_auto",
        full_clique_unsat,
        &["--lenient", "--unknown-datatypes=free"],
        &[],
        15,
    );
    let (cons, _, _) = normalized_answer(&out, "f9_clique_unsat_auto");
    assert!(!cons, "3 pairwise-distinct r-successors under <=2 r must be inconsistent");

    // Pure-TBox partial-clique vs full-clique directly in ht_bridge (hits ht_apply_atmost_merge):
    //  - :Partial2CliqueSat has >=2 r.A & Some(r, C) & <=2 r (2-clique {y1,y2}, y3 merges with y1 -> SAT!)
    //    Kills M_F9_06 (which looks for a clique of size `cardinality` instead of `cardinality + 1`).
    //  - :Full3CliqueUnsat has >=2 r.A & Some(r, B) & Disjoint(A, B) & <=2 r (3-clique -> UNSAT!).
    let tbox_clique_ofn = r#"Prefix(:=<http://example.org/a80f9t#>)
Ontology(<http://example.org/a80f9t/tbox_clique>
  Declaration(Class(:A))
  Declaration(Class(:B))
  Declaration(Class(:C))
  Declaration(Class(:Partial2CliqueSat))
  Declaration(Class(:Full3CliqueUnsat))
  Declaration(ObjectProperty(:r))
  DisjointClasses(:A :B)
  SubClassOf(:Partial2CliqueSat ObjectIntersectionOf(
    ObjectMinCardinality(2 :r :A)
    ObjectSomeValuesFrom(:r :C)
    ObjectMaxCardinality(2 :r)))
  SubClassOf(:Full3CliqueUnsat ObjectIntersectionOf(
    ObjectMinCardinality(2 :r :A)
    ObjectSomeValuesFrom(:r :B)
    ObjectMaxCardinality(2 :r)))
)
"#;
    let out = run_km_classify_with_env(
        "f9_tbox_clique_ht_bridge",
        tbox_clique_ofn,
        &["--lenient", "--unknown-datatypes=free"],
        &[("KM_ROUTE", "ht_bridge")],
        15,
    );
    let (cons, unsat, _) = normalized_answer(&out, "f9_tbox_clique_ht_bridge");
    assert!(cons);
    assert_eq!(unsat, BTreeSet::from([":Full3CliqueUnsat".to_string()]));

    // SameIndividual merge bringing together >=10 r.C and <=9 r.C must clash rapidly.
    let merged_hint_clash = r#"Prefix(:=<http://example.org/a80f9m#>)
Ontology(<http://example.org/a80f9m/merged_hint>
  Declaration(Class(:C))
  Declaration(ObjectProperty(:r))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  ClassAssertion(ObjectMinCardinality(10 :r :C) :a)
  ClassAssertion(ObjectMaxCardinality(9 :r :C) :b)
  SameIndividual(:a :b)
)
"#;
    let out = run_km_classify_with_env(
        "f9_merged_hint_clash",
        merged_hint_clash,
        &["--lenient", "--unknown-datatypes=free"],
        &[],
        10,
    );
    let (cons, _, _) = normalized_answer(&out, "f9_merged_hint_clash");
    assert!(!cons, "merged >=10 r.C and <=9 r.C must be inconsistent");
}

#[test]
fn f10_isolated_cardinality_guards_and_mutant_killers() {
    // 1. Kills M_F10_02 (k_assert guard): has_trigger=true via Min(2), K=2 distinct
    //    asserted values merged via SameIndividual clash with Max(1).
    let k_assert_ofn = r#"Prefix(:=<http://example.org/a80f10#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a80f10/k_assert>
  Declaration(Class(:Trigger))
  Declaration(Class(:AtMostOne))
  Declaration(DataProperty(:p))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  DataPropertyRange(:p xsd:string)
  SubClassOf(:Trigger DataMinCardinality(2 :p xsd:string))
  SubClassOf(:AtMostOne DataMaxCardinality(1 :p xsd:string))
  ClassAssertion(:AtMostOne :a)
  SameIndividual(:a :b)
  DataPropertyAssertion(:p :a "v1"^^xsd:string)
  DataPropertyAssertion(:p :b "v2"^^xsd:string)
)
"#;
    let out = run_km_classify_with_env(
        "f10_k_assert_trigger",
        k_assert_ofn,
        &["--lenient", "--unknown-datatypes=free"],
        &[],
        15,
    );
    let (cons, _, _) = normalized_answer(&out, "f10_k_assert_trigger");
    assert!(!cons, "K=2 asserted strings merged via SameIndividual must violate Max(1)");

    // 2. Kills M_F10_03 (strict_sub + AllValues reject): R=decimal, A=integer,
    //    AllValues(:p integer) & Some(:p decimal) & Max(0 :p integer) is UNSAT.
    let strict_sub_all_ofn = r#"Prefix(:=<http://example.org/a80f10#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a80f10/strict_sub_all>
  Declaration(Class(:Trigger))
  Declaration(Class(:AllIntAndDecUnsat))
  Declaration(DataProperty(:p))
  DataPropertyRange(:p xsd:decimal)
  SubClassOf(:Trigger DataMinCardinality(2 :p xsd:integer))
  SubClassOf(:AllIntAndDecUnsat ObjectIntersectionOf(
    DataAllValuesFrom(:p xsd:integer)
    DataSomeValuesFrom(:p xsd:decimal)
    DataMaxCardinality(0 :p xsd:integer)))
)
"#;
    let out = run_km_classify_with_env(
        "f10_strict_sub_allvalues",
        strict_sub_all_ofn,
        &["--lenient", "--unknown-datatypes=free"],
        &[],
        15,
    );
    let (cons, unsat, _) = normalized_answer(&out, "f10_strict_sub_allvalues");
    assert!(cons);
    assert_eq!(unsat, BTreeSet::from([":AllIntAndDecUnsat".to_string()]));

    // 3. Kills M_F10_04 (strict_sub + FullRange Min>=2 reject): R=decimal, A=integer,
    //    Min(2 :p decimal) & Max(0 :p integer) is SAT (e.g. 1.5 and 2.5).
    let strict_sub_full_min2_ofn = r#"Prefix(:=<http://example.org/a80f10#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a80f10/strict_sub_min2>
  Declaration(Class(:Trigger))
  Declaration(Class(:Dec2Int0Sat))
  Declaration(DataProperty(:p))
  DataPropertyRange(:p xsd:decimal)
  SubClassOf(:Trigger DataMinCardinality(3 :p xsd:integer))
  SubClassOf(:Dec2Int0Sat ObjectIntersectionOf(
    DataMinCardinality(2 :p xsd:decimal)
    DataMaxCardinality(0 :p xsd:integer)))
)
"#;
    let out = run_km_classify_with_env(
        "f10_strict_sub_full_min2",
        strict_sub_full_min2_ofn,
        &["--lenient", "--unknown-datatypes=free"],
        &[],
        15,
    );
    let (cons, unsat, _) = normalized_answer(&out, "f10_strict_sub_full_min2");
    assert!(cons);
    assert!(unsat.is_empty(), ":Dec2Int0Sat must be satisfiable, got unsat={unsat:?}");

    // 4. Kills M_F10_05 (literal_in_range check): assertion outside R must clash.
    let bad_lit_ofn = r#"Prefix(:=<http://example.org/a80f10#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a80f10/bad_lit>
  Declaration(Class(:Trigger))
  Declaration(DataProperty(:p))
  Declaration(NamedIndividual(:a))
  DataPropertyRange(:p xsd:integer)
  SubClassOf(:Trigger DataMinCardinality(2 :p xsd:integer))
  DataPropertyAssertion(:p :a "oops"^^xsd:string)
)
"#;
    let out = run_km_classify_with_env(
        "f10_bad_lit_range",
        bad_lit_ofn,
        &["--lenient", "--unknown-datatypes=free"],
        &[],
        15,
    );
    let (cons, _, _) = normalized_answer(&out, "f10_bad_lit_range");
    assert!(!cons, "string assertion under xsd:integer range must be inconsistent");

    // 5. Kills M_F10_06 (non-A assertion uses has_any_cls, not ge_1):
    //    R=decimal, A=integer, assertion 1.5 (outside A) + Max(0 :p integer) is CONSISTENT.
    let non_a_assert_ofn = r#"Prefix(:=<http://example.org/a80f10#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a80f10/non_a_assert>
  Declaration(Class(:Trigger))
  Declaration(DataProperty(:p))
  Declaration(NamedIndividual(:a))
  DataPropertyRange(:p xsd:decimal)
  SubClassOf(:Trigger DataMinCardinality(2 :p xsd:integer))
  DataPropertyAssertion(:p :a "1.5"^^xsd:decimal)
  ClassAssertion(DataMaxCardinality(0 :p xsd:integer) :a)
)
"#;
    let out = run_km_classify_with_env(
        "f10_non_a_assert",
        non_a_assert_ofn,
        &["--lenient", "--unknown-datatypes=free"],
        &[],
        15,
    );
    let (cons, unsat, _) = normalized_answer(&out, "f10_non_a_assert");
    assert!(cons, "1.5 decimal assertion with Max(0 :p integer) must be consistent");
    assert!(unsat.is_empty());

    // 6. Kills M_F10_07 (multi-range tightest check): disjoint ranges integer & string
    //    have empty intersection; also decimal & integer has tightest range integer.
    let multi_range_ofn = r#"Prefix(:=<http://example.org/a80f10#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a80f10/multi_range>
  Declaration(Class(:EmptyRangeMin2Unsat))
  Declaration(Class(:TightIntClashUnsat))
  Declaration(Class(:TightIntSat))
  Declaration(DataProperty(:p))
  Declaration(DataProperty(:q))
  DataPropertyRange(:p xsd:integer)
  DataPropertyRange(:p xsd:string)
  SubClassOf(:EmptyRangeMin2Unsat DataMinCardinality(2 :p xsd:integer))
  DataPropertyRange(:q xsd:decimal)
  DataPropertyRange(:q xsd:integer)
  SubClassOf(:TightIntSat DataMinCardinality(2 :q xsd:integer))
  SubClassOf(:TightIntClashUnsat ObjectIntersectionOf(
    DataMinCardinality(2 :q xsd:decimal)
    DataMaxCardinality(1 :q xsd:integer)))
)
"#;
    let out = run_km_classify_with_env(
        "f10_multi_range",
        multi_range_ofn,
        &["--lenient", "--unknown-datatypes=free"],
        &[],
        15,
    );
    let (cons, unsat, _) = normalized_answer(&out, "f10_multi_range");
    assert!(cons);
    assert_eq!(
        unsat,
        BTreeSet::from([
            ":EmptyRangeMin2Unsat".to_string(),
            ":TightIntClashUnsat".to_string(),
        ])
    );

    // 7. Kills M_F10_08 (killed property check): FunctionalDataProperty(:p) kills :p,
    //    so Min(2 :p xsd:integer) MUST remain UNSAT.
    let killed_func_ofn = r#"Prefix(:=<http://example.org/a80f10#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a80f10/killed_func>
  Declaration(Class(:Min2FuncUnsat))
  Declaration(DataProperty(:p))
  FunctionalDataProperty(:p)
  DataPropertyRange(:p xsd:integer)
  SubClassOf(:Min2FuncUnsat DataMinCardinality(2 :p xsd:integer))
)
"#;
    let out = run_km_classify_with_env(
        "f10_killed_func",
        killed_func_ofn,
        &["--lenient", "--unknown-datatypes=free"],
        &[],
        15,
    );
    let (cons, unsat, _) = normalized_answer(&out, "f10_killed_func");
    assert!(cons);
    assert_eq!(unsat, BTreeSet::from([":Min2FuncUnsat".to_string()]));
}

#[test]
fn f10_realize_strict_punning_swrl_and_no_leaks() {
    // 1. Strict mode MUST reject illegal DataProperty/ObjectProperty and
    //    DataProperty/AnnotationProperty punning even when F10 would otherwise apply.
    let pun_obj_data = r#"Prefix(:=<http://example.org/a80pun#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a80pun/obj>
  Declaration(Class(:A))
  Declaration(DataProperty(:p))
  Declaration(ObjectProperty(:p))
  DataPropertyRange(:p xsd:integer)
  SubClassOf(:A DataMinCardinality(2 :p xsd:integer))
)
"#;
    let pun_ann_data = r#"Prefix(:=<http://example.org/a80pun#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a80pun/ann>
  Declaration(Class(:A))
  Declaration(DataProperty(:p))
  Declaration(AnnotationProperty(:p))
  DataPropertyRange(:p xsd:integer)
  SubClassOf(:A DataMinCardinality(2 :p xsd:integer))
)
"#;
    for &(label, ofn) in &[("f10_pun_obj", pun_obj_data), ("f10_pun_ann", pun_ann_data)] {
        let out = run_km_classify_with_env(label, ofn, &[], &[], 15);
        assert_eq!(
            out.status.code(),
            Some(2),
            "{label} strict mode must reject illegal punning with rc=2, got {:?}\n{}",
            out.status,
            String::from_utf8_lossy(&out.stderr)
        );
    }

    // 2. Realization + DLSafeRule ClassAtom(DataMinCardinality) must agree with
    //    KM_NO_IDLE_DATA_PROPERTIES=1 and leak zero internal threshold classes.
    let swrl_real_ofn = r#"Prefix(:=<http://example.org/a80swrl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a80swrl/card_rule>
  Declaration(Class(:Dom))
  Declaration(Class(:Fired))
  Declaration(DataProperty(:p))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  DataPropertyDomain(:p :Dom)
  DataPropertyRange(:p xsd:integer)
  ClassAssertion(DataMinCardinality(3 :p xsd:integer) :a)
  DataPropertyAssertion(:p :b "7"^^xsd:integer)
  DLSafeRule(
    Body(ClassAtom(DataMinCardinality(2 :p xsd:integer) Variable(:x)))
    Head(ClassAtom(:Fired Variable(:x))))
)
"#;
    let out_f10 = run_km_classify_with_env(
        "f10_swrl_real_on",
        swrl_real_ofn,
        &["--lenient", "--unknown-datatypes=free", "--realize"],
        &[],
        15,
    );
    let out_off = run_km_classify_with_env(
        "f10_swrl_real_off",
        swrl_real_ofn,
        &["--lenient", "--unknown-datatypes=free", "--realize"],
        &[("KM_NO_IDLE_DATA_PROPERTIES", "1")],
        15,
    );
    let (c1, t1) = normalized_types(&out_f10, "f10_swrl_real_on");
    let (c2, t2) = normalized_types(&out_off, "f10_swrl_real_off");
    assert!(c1 && c2);
    assert_eq!(t1, t2, "F10 realization must match KM_NO_IDLE_DATA_PROPERTIES=1");
    assert!(t1.contains(&(":a".to_string(), ":Dom".to_string())));
    assert!(t1.contains(&(":a".to_string(), ":Fired".to_string())));
    assert!(t1.contains(&(":b".to_string(), ":Dom".to_string())));
    assert!(!t1.contains(&(":b".to_string(), ":Fired".to_string())));
}
