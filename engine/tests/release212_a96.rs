//! Regression tests for release 2.1.2 SITBAC and GEO fixes (agent a96).
//!
//! Covers:
//! 1. Rule-free W7 `free_datatypes` inside `idle_rules` + step-7 W7 preservation
//!    after dropping unevaluable SWRL built-in rules (SITBAC pattern + clash traps).
//! 2. Exact conservative head-role rule elimination in `idle_rules` (GEO BFO/RO
//!    pattern + non-conservative soundness traps).

use std::collections::BTreeSet;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

static COUNTER: AtomicU64 = AtomicU64::new(0);

fn classify_with_env(source: &str, extra_args: &[&str], extra_env: &[(&str, &str)]) -> Output {
    let seq = COUNTER.fetch_add(1, Ordering::Relaxed);
    let stamp = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let input = std::env::temp_dir().join(format!(
        "km-rel212-a96-{}-{stamp}-{seq}.ofn",
        std::process::id()
    ));
    std::fs::write(&input, source).unwrap();
    let mut command = Command::new(env!("CARGO_BIN_EXE_km"));
    for (key, _) in std::env::vars() {
        if key.starts_with("KM_") {
            command.env_remove(key);
        }
    }
    command
        .env("KM_THREADS", "1")
        .env("KM_JSON_GRAPH_EDGES", "1");
    for (key, value) in extra_env {
        command.env(key, value);
    }
    command
        .args(["classify", "--route", "auto"])
        .args(extra_args)
        .arg(&input);
    let result = command.output().unwrap();
    let _ = std::fs::remove_file(input);
    result
}

fn parse_json(output: &Output) -> serde_json::Value {
    serde_json::from_slice(&output.stdout).unwrap_or_else(|err| {
        panic!(
            "invalid JSON ({err}): stdout={} stderr={}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr),
        )
    })
}

fn sub_set(v: &serde_json::Value) -> BTreeSet<(String, String)> {
    v["subsumptions"]
        .as_array()
        .unwrap()
        .iter()
        .map(|pair| {
            (
                pair[0].as_str().unwrap().to_string(),
                pair[1].as_str().unwrap().to_string(),
            )
        })
        .collect()
}

#[test]
fn sitbac_pattern_idle_builtin_and_inconsistent_pure_rule_with_free_dates() {
    let shared_core = r#"Prefix(:=<http://example.org/a96s#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Prefix(swrlb:=<http://www.w3.org/2003/11/swrlb#>)
Ontology(<http://example.org/a96s>
  Declaration(Class(:Sit))
  Declaration(Class(:Req))
  Declaration(Class(:Dormant))
  Declaration(Class(:Bad))
  Declaration(ObjectProperty(:hasRel))
  Declaration(ObjectProperty(:hasReq))
  Declaration(DataProperty(:hasDate))
  Declaration(NamedIndividual(:s1))
  Declaration(NamedIndividual(:d1))
  Declaration(NamedIndividual(:d2))
  Declaration(NamedIndividual(:r1))
  Declaration(NamedIndividual(:r2))
  Declaration(NamedIndividual(:r3))
  Declaration(NamedIndividual(:r4))
  FunctionalDataProperty(:hasDate)
  DataPropertyDomain(:hasDate :Req)
  DataPropertyRange(:hasDate xsd:date)
  SubClassOf(:Sit ObjectExactCardinality(4 :hasRel))
  SubClassOf(:Bad ObjectOneOf(:r1 :r2))
  ClassAssertion(:Sit :s1)
  ClassAssertion(:Req :d1)
  ObjectPropertyAssertion(:hasReq :s1 :d1)
  ObjectPropertyAssertion(:hasRel :s1 :r1)
  ObjectPropertyAssertion(:hasRel :s1 :r2)
  ObjectPropertyAssertion(:hasRel :s1 :r3)
  ObjectPropertyAssertion(:hasRel :s1 :r4)
  DifferentIndividuals(:r1 :r2 :r3 :r4)
  DataPropertyAssertion(:hasDate :d1 "2008-03-27"^^xsd:date)
  DataPropertyAssertion(:hasDate :d2 "2008-03-27"^^xsd:date)
  DLSafeRule(Body(ClassAtom(:Dormant Variable(:x)) DataPropertyAtom(:hasDate Variable(:x) Variable(:v)) BuiltInAtom(<http://example.org/bi#custom> Variable(:v))) Head(ClassAtom(:Bad Variable(:x))))
"#;
    // 1. Consistent when only the dormant built-in rule is present (solved in Attempt 1 via rule-free W7).
    let idle_src = format!("{shared_core})\n");
    let out1 = classify_with_env(&idle_src, &["--lenient", "--unknown-datatypes=free"], &[]);
    assert!(out1.status.success(), "{}", String::from_utf8_lossy(&out1.stderr));
    let v1 = parse_json(&out1);
    assert_eq!(v1["consistent"], true, "{v1}");
    assert_eq!(v1["dropped"], 0, "{v1}");

    // 2. Inconsistent when a pure DL-safe rule fires via DataPropertyDomain of the xsd:date assertion.
    let unsat_src = format!(
        "{shared_core}  DLSafeRule(Body(ClassAtom(:Sit Variable(:s)) ObjectPropertyAtom(:hasReq Variable(:s) Variable(:d)) ClassAtom(:Req Variable(:d))) Head(ClassAtom(owl:Nothing Variable(:s))))\n)\n"
    );
    let out2 = classify_with_env(&unsat_src, &["--lenient", "--unknown-datatypes=free"], &[]);
    assert!(out2.status.success(), "{}", String::from_utf8_lossy(&out2.stderr));
    let v2 = parse_json(&out2);
    assert_eq!(v2["consistent"], false, "{v2}");
    assert_eq!(v2["dropped"], 0, "{v2}");

    // 3. Rule-free W7 inside idle_rules must preserve xsd:date assertions (never drop clashes).
    let clash_src = r#"Prefix(:=<http://example.org/a96c#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a96c>
  Declaration(Class(:Dormant))
  Declaration(Class(:B))
  Declaration(DataProperty(:hasDate))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  FunctionalDataProperty(:hasDate)
  DataPropertyRange(:hasDate xsd:date)
  SubClassOf(DataSomeValuesFrom(:hasDate rdfs:Literal) owl:Nothing)
  SubClassOf(:B ObjectOneOf(:a :b))
  DataPropertyAssertion(:hasDate :a "2008-03-27"^^xsd:date)
  DataPropertyAssertion(:hasDate :b "2008-03-27"^^xsd:date)
  DLSafeRule(Body(ClassAtom(:Dormant Variable(:x)) DataPropertyAtom(:hasDate Variable(:x) Variable(:v)) BuiltInAtom(<http://example.org/bi#custom> Variable(:v))) Head(ClassAtom(:B Variable(:x))))
)"#;
    let out3 = classify_with_env(clash_src, &["--lenient", "--unknown-datatypes=free"], &[]);
    assert!(out3.status.success(), "{}", String::from_utf8_lossy(&out3.stderr));
    let v3 = parse_json(&out3);
    assert_eq!(v3["consistent"], false, "{v3}");
}

#[test]
fn geo_pattern_conservative_head_role_elimination_and_soundness_traps() {
    let base = r#"Prefix(:=<http://example.org/a96g#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/a96g>
  Declaration(Class(:Quality))
  Declaration(Class(:SubQual))
  Declaration(Class(:Role))
  Declaration(Class(:Bearer))
  Declaration(Class(:Other))
  Declaration(Class(:Inferred))
  Declaration(ObjectProperty(:has_char))
  Declaration(ObjectProperty(:char_of))
  Declaration(ObjectProperty(:hq))
  Declaration(ObjectProperty(:qof))
  Declaration(ObjectProperty(:hr))
  Declaration(NamedIndividual(:e0))
  Declaration(NamedIndividual(:d0))
  InverseObjectProperties(:char_of :has_char)
  InverseObjectProperties(:qof :hq)
  SubObjectPropertyOf(:hq :has_char)
  SubObjectPropertyOf(:qof :char_of)
  ObjectPropertyRange(:hq :Quality)
  SubClassOf(:SubQual :Quality)
  ObjectPropertyAssertion(:has_char :e0 :d0)
  ClassAssertion(:SubQual :d0)
  DLSafeRule(Body(ObjectPropertyAtom(:has_char Variable(:e) Variable(:d)) ClassAtom(:Quality Variable(:d))) Head(ObjectPropertyAtom(:hq Variable(:e) Variable(:d))))
"#;
    // 1. GEO pattern: R_hq is conservative (fires on e0, d0), R_hr is idle.
    let ok_src = format!(
        "{base}  SubObjectPropertyOf(:hr :has_char)\n  ObjectPropertyDomain(:hr :Bearer)\n  ObjectPropertyRange(:hr :Role)\n  DLSafeRule(Body(ObjectPropertyAtom(:has_char Variable(:e) Variable(:d)) ClassAtom(:Role Variable(:d))) Head(ObjectPropertyAtom(:hr Variable(:e) Variable(:d))))\n)\n"
    );
    let out_ok = classify_with_env(&ok_src, &["--lenient", "--unknown-datatypes=free"], &[]);
    assert!(out_ok.status.success(), "{}", String::from_utf8_lossy(&out_ok.stderr));
    let v_ok = parse_json(&out_ok);
    assert_eq!(v_ok["consistent"], true, "{v_ok}");
    assert!(sub_set(&v_ok).contains(&(":SubQual".into(), ":Quality".into())));

    // 2. Trap: existential on inverse `qof` MUST NOT be bypassed — entails `:Other <= :Inferred`.
    let trap_entail = format!(
        "{base}  EquivalentClasses(:Other ObjectOneOf(:d0))\n  SubClassOf(ObjectSomeValuesFrom(:qof owl:Thing) :Inferred)\n)\n"
    );
    let out_ent = classify_with_env(&trap_entail, &["--lenient", "--unknown-datatypes=free"], &[]);
    assert!(out_ent.status.success(), "{}", String::from_utf8_lossy(&out_ent.stderr));
    let v_ent = parse_json(&out_ent);
    assert_eq!(v_ent["consistent"], true, "{v_ent}");
    assert!(
        sub_set(&v_ent).contains(&(":Other".into(), ":Inferred".into())),
        "non-conservative inverse role use must fire rule: {v_ent}"
    );

    // 3. Trap: `SubObjectPropertyOf(:hq :qof)` (symmetry) clashes with `:Bearer(:e0)` disjoint from `:Quality`.
    let trap_sym = format!(
        "{base}  SubObjectPropertyOf(:hq :qof)\n  DisjointClasses(:Quality :Bearer)\n  ClassAssertion(:Bearer :e0)\n)\n"
    );
    let out_sym = classify_with_env(&trap_sym, &["--lenient", "--unknown-datatypes=free"], &[]);
    assert!(out_sym.status.success(), "{}", String::from_utf8_lossy(&out_sym.stderr));
    let v_sym = parse_json(&out_sym);
    assert_eq!(v_sym["consistent"], false, "{v_sym}");
}
