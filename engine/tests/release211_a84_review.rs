//! Adversarial review regression, boundary, mutant-killing, and blocker tests
//! for release 2.1.1 fixes F16 (`0f8e3e651`), F17 (`c77848d85`), and F18
//! (`475e125dc`) rebased onto `v2.1.1` (`df7788951`) (agent a84).
//!
//! - Passing tests verify F16 repair-merge fixpoint re-closure, F17 Lemma 1
//!   exactness and fail-closed boundaries, and F18's nominal-free Product-Model
//!   TBox path, 256-step fail-closed cap, single-variable `UnitProp` probe
//!   (kills `M_F18_09`), and non-nominal-free guard boundaries.
//! - Red-to-green F18 blocker tests assert exact OWL 2 Direct Semantics
//!   (independently verified by HermiT 1.4.5.519, JFact, and Konclude 1138)
//!   and FAIL on unpatched `628fe9f9b`, demonstrating both:
//!   1. Direct soundness regressions from base `v2.1.1` (`df7788951`) and
//!      released `2.1.0` where F18's linear-time `UnitProp` admits `ht_bridge`
//!      while ignoring `ReflexiveObjectProperty` global self-loops (`bridge.rs:8904`),
//!      turning exact `consistent=true` answers into false inconsistency or
//!      unsound unsatisfiable classes;
//!   2. Minimal 5-axiom strict OWL 2 DL partial-fix witnesses where changed KM
//!      still returns false inconsistency (`consistent=false`).

use std::collections::{BTreeSet, HashMap, HashSet};
use std::process::{Command, Output, Stdio};
use std::time::{Duration, Instant};

const OWL_THING_NAMES: &[&str] = &["http://www.w3.org/2002/07/owl#Thing", "owl:Thing"];
const OWL_NOTHING_NAMES: &[&str] = &["http://www.w3.org/2002/07/owl#Nothing", "owl:Nothing"];

fn is_top_or_bot(s: &str) -> bool {
    OWL_THING_NAMES.contains(&s) || OWL_NOTHING_NAMES.contains(&s)
}

fn run_km_classify_env(
    name: &str,
    ofn: &str,
    extra_args: &[&str],
    extra_env: &[(&str, &str)],
    timeout_secs: u64,
) -> Output {
    let dir = std::env::temp_dir().join(format!("km-rel211-a84-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("create test temp dir");
    let path = dir.join(format!("{name}.ofn"));
    let out_path = dir.join(format!("{name}.out"));
    let err_path = dir.join(format!("{name}.err"));
    std::fs::write(&path, ofn).expect("write test ontology");
    let out_file = std::fs::File::create(&out_path).expect("create stdout temp file");
    let err_file = std::fs::File::create(&err_path).expect("create stderr temp file");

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
        .stdout(Stdio::from(out_file))
        .stderr(Stdio::from(err_file));
    let has_realize_flag = extra_args
        .iter()
        .any(|a| matches!(*a, "--realize" | "--values" | "--data-properties" | "--properties"));
    if !has_realize_flag {
        cmd.env("KM_JSON_GRAPH_EDGES", "1");
    }
    for (k, v) in extra_env {
        cmd.env(k, v);
    }

    let mut child = cmd.spawn().expect("spawn km classify");
    let deadline = Instant::now() + Duration::from_secs(timeout_secs);
    let status = loop {
        match child.try_wait().expect("poll km classify") {
            Some(status) => break status,
            None if Instant::now() >= deadline => {
                let _ = child.kill();
                let _ = child.wait();
                let _ = std::fs::remove_file(&path);
                let _ = std::fs::remove_file(&out_path);
                let _ = std::fs::remove_file(&err_path);
                panic!("km classify on `{name}` exceeded {timeout_secs}s");
            }
            None => std::thread::sleep(Duration::from_millis(25)),
        }
    };
    let stdout = std::fs::read(&out_path).unwrap_or_default();
    let stderr = std::fs::read(&err_path).unwrap_or_default();
    let _ = std::fs::remove_file(&path);
    let _ = std::fs::remove_file(&out_path);
    let _ = std::fs::remove_file(&err_path);
    Output { status, stdout, stderr }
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

fn parse_instances(stdout: &[u8]) -> BTreeSet<(String, String)> {
    let v: serde_json::Value = serde_json::from_slice(stdout).expect("parse km JSON output");
    let mut out = BTreeSet::new();
    let arr = v["types"].as_array().or_else(|| v["instances"].as_array());
    if let Some(arr) = arr {
        for pair in arr {
            if let Some(items) = pair.as_array() {
                if items.len() == 2 {
                    if let (Some(ind), Some(cls)) = (items[0].as_str(), items[1].as_str()) {
                        if !is_top_or_bot(cls) {
                            out.insert((ind.to_owned(), cls.to_owned()));
                        }
                    }
                }
            }
        }
    }
    out
}

// ============================================================================
// F16 (`0f8e3e651`): elcomplete.rs repair-merge reconciliation & re-closure
// ============================================================================

/// B3 witness (`B3_F4_02_0443_lit_strict`) verified across strict, lenient,
/// `elc_cert`, `production_all`, and `cb_plain16` routes.
#[test]
fn f16_b3_strict_and_lenient_across_routes() {
    let ofn = r#"
Prefix(:=<http://example.org/a84f16#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a84f16>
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
    let cases: &[(&str, &[&str], &[(&str, &str)])] = &[
        ("strict_auto", &[], &[]),
        ("lenient_auto", &["--lenient", "--unknown-datatypes=free"], &[]),
        ("elc_cert", &[], &[("KM_ROUTE", "elc_cert")]),
        ("production_all", &[], &[("KM_ROUTE", "production_all")]),
        ("cb_plain16", &[], &[("KM_ROUTE", "cb_plain16")]),
    ];
    for (tag, args, env) in cases {
        let out = run_km_classify_env(&format!("f16_b3_{tag}"), ofn, args, env, 30);
        if *tag == "elc_cert" && out.status.code() == Some(3) {
            // Deferral from elc_cert is always sound; if it answers rc=0, it must be complete.
            continue;
        }
        assert!(
            out.status.success(),
            "{tag}: expected rc=0, got {:?}\nstderr:\n{}",
            out.status.code(),
            String::from_utf8_lossy(&out.stderr)
        );
        let (cons, unsat, subs) = parse_closure(&out.stdout);
        assert!(cons, "{tag}: must be consistent");
        assert_eq!(unsat, BTreeSet::from([":B".to_string()]), "{tag}: unsat={unsat:?}");
        assert!(
            subs.contains(&(":A".to_string(), ":D".to_string()))
                && subs.contains(&(":C".to_string(), ":D".to_string())),
            "{tag}: missing :A<=:D or :C<=:D, got subs={subs:?}"
        );
    }
}

/// F16 stress: cascading functional object-property merges, role chains through
/// merged nodes, and self-loop merge termination.
#[test]
fn f16_cascading_merges_role_chains_and_self_loop_termination() {
    let ofn = r#"
Prefix(:=<http://example.org/a84f16c#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/a84f16c>
  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C))
  Declaration(Class(:D)) Declaration(Class(:E)) Declaration(Class(:F))
  Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s)) Declaration(ObjectProperty(:t))
  FunctionalObjectProperty(:r)
  FunctionalObjectProperty(:s)
  SubObjectPropertyOf(ObjectPropertyChain(:r :s) :t)
  SubClassOf(:A ObjectSomeValuesFrom(:r :B))
  SubClassOf(:A ObjectSomeValuesFrom(:r :C))
  SubClassOf(:B ObjectSomeValuesFrom(:s :D))
  SubClassOf(:C ObjectSomeValuesFrom(:s :E))
  SubClassOf(ObjectIntersectionOf(:D :E) :F)
  SubClassOf(ObjectSomeValuesFrom(:t :F) :A)
  SubClassOf(:E ObjectSomeValuesFrom(:r :E))
  SubClassOf(:D ObjectSomeValuesFrom(:r :F))
  SubClassOf(ObjectSomeValuesFrom(:t :E) :F)
)
"#;
    let out = run_km_classify_env("f16_cascade_chain", ofn, &[], &[], 30);
    assert!(out.status.success(), "stderr={}", String::from_utf8_lossy(&out.stderr));
    let (cons, unsat, subs) = parse_closure(&out.stdout);
    assert!(cons);
    assert!(unsat.is_empty(), "unsat={unsat:?}");
    // Because :r is functional, :B and :C merge on :A's :r-successor;
    // then :s is functional so :D and :E merge, giving :D⊓:E ⊑ :F and :t-chain -> :A <= :F.
    assert!(
        subs.contains(&(":A".to_string(), ":F".to_string())),
        "expected :A <= :F via functional merge + role chain; got subs={subs:?}"
    );
}

/// F16 nominal merge + `--realize`: merged node labels propagate completely to
/// named individual types without internal-name leaks.
#[test]
fn f16_nominal_merge_and_realize_exact() {
    let ofn = r#"
Prefix(:=<http://example.org/a84f16n#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/a84f16n>
  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C)) Declaration(Class(:D))
  Declaration(ObjectProperty(:r))
  Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b)) Declaration(NamedIndividual(:c))
  FunctionalObjectProperty(:r)
  ObjectPropertyAssertion(:r :a :b)
  ObjectPropertyAssertion(:r :a :c)
  ClassAssertion(:A :b)
  ClassAssertion(:B :c)
  SubClassOf(ObjectIntersectionOf(:A :B) :C)
  SubClassOf(ObjectSomeValuesFrom(:r :C) :D)
)
"#;
    let out = run_km_classify_env("f16_nom_realize", ofn, &["--realize"], &[], 30);
    assert!(out.status.success(), "stderr={}", String::from_utf8_lossy(&out.stderr));
    let txt = String::from_utf8_lossy(&out.stdout);
    assert!(!txt.contains("urn:km:internal:"), "internal class leaked: {txt}");
    let insts = parse_instances(&out.stdout);
    assert!(insts.contains(&(":b".to_string(), ":C".to_string())), "missing (:b,:C) in {insts:?}");
    assert!(insts.contains(&(":c".to_string(), ":C".to_string())), "missing (:c,:C) in {insts:?}");
    assert!(insts.contains(&(":a".to_string(), ":D".to_string())), "missing (:a,:D) in {insts:?}");
}

// ============================================================================
// F17 (`c77848d85`): free_datatypes.rs Lemma 1 (range-implied unary fillers)
// ============================================================================

/// F17 Lemma 1: all 5 unary data restriction kinds across both polarities,
/// RBox inheritance (`:sub ⊑ :mid ≡ :sup`), and strict mode refusal (`rc=2`).
#[test]
fn f17_lemma1_all_five_unary_restrictions_and_rbox_chain() {
    let ofn = r#"
Prefix(:=<http://example.org/a84f17#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a84f17>
  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C))
  Declaration(Class(:D)) Declaration(Class(:E))
  Declaration(DataProperty(:sub)) Declaration(DataProperty(:mid))
  Declaration(DataProperty(:sup))
  SubDataPropertyOf(:sub :mid)
  EquivalentDataProperties(:mid :sup)
  DataPropertyRange(:sup :uDate)

  SubClassOf(:A DataExactCardinality(1 :sub :uDate))
  SubClassOf(DataSomeValuesFrom(:sup :uDate) :B)
  SubClassOf(:C DataMaxCardinality(0 :sup :uDate))
  SubClassOf(:C :A)
  SubClassOf(DataMinCardinality(1 :sub :uDate) :D)
  EquivalentClasses(:E DataAllValuesFrom(:sub :uDate))
)
"#;
    // Strict mode MUST reject unknown datatype :uDate with rc=2.
    let strict = run_km_classify_env("f17_all5_strict", ofn, &[], &[], 30);
    assert_eq!(strict.status.code(), Some(2), "strict mode must reject :uDate");

    let len = run_km_classify_env(
        "f17_all5_len",
        ofn,
        &["--lenient", "--unknown-datatypes=free"],
        &[],
        30,
    );
    assert!(len.status.success(), "stderr={}", String::from_utf8_lossy(&len.stderr));
    let (cons, unsat, subs) = parse_closure(&len.stdout);
    assert!(cons);
    assert_eq!(unsat, BTreeSet::from([":C".to_string()]), "unsat={unsat:?}");
    assert!(subs.contains(&(":A".to_string(), ":B".to_string())), "missing :A<=:B in {subs:?}");
    assert!(subs.contains(&(":A".to_string(), ":D".to_string())), "missing :A<=:D in {subs:?}");
    assert!(subs.contains(&(":A".to_string(), ":E".to_string())), "missing :A<=:E in {subs:?}");
}

/// F17 fail-closed boundaries & known-datatype immunity:
/// reversed RBox direction, `DataComplementOf`, facet `DatatypeRestriction`,
/// `DatatypeDefinition`, `DLSafeRule(DataRangeAtom)`, and known OWL 2 datatype
/// (`xsd:integer` must never be rewritten to `rdfs:Literal`).
#[test]
fn f17_lemma1_fail_closed_boundaries_and_known_datatypes() {
    // 1. Known datatype xsd:integer with DataPropertyRange(:p xsd:integer) and
    //    DataExactCardinality(1 :p xsd:integer) alongside xsd:string must NEVER
    //    rewrite xsd:integer to rdfs:Literal (disjointness with xsd:string preserved).
    let known_ofn = r#"
Prefix(:=<http://example.org/a84f17k#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a84f17k>
  Declaration(Class(:A))
  Declaration(DataProperty(:p))
  DataPropertyRange(:p xsd:integer)
  SubClassOf(:A DataExactCardinality(1 :p xsd:integer))
  SubClassOf(:A DataSomeValuesFrom(:p xsd:string))
)
"#;
    let out = run_km_classify_env(
        "f17_known_dt",
        known_ofn,
        &["--lenient", "--unknown-datatypes=free"],
        &[],
        30,
    );
    assert!(out.status.success(), "stderr={}", String::from_utf8_lossy(&out.stderr));
    let (cons, unsat, _) = parse_closure(&out.stdout);
    assert!(cons);
    assert_eq!(
        unsat,
        BTreeSet::from([":A".to_string()]),
        "known xsd:integer disjoint from xsd:string must make :A unsat; got {unsat:?}"
    );

    // 2. Reversed SubDataPropertyOf direction: DataPropertyRange(:sub :u) does NOT
    //    imply :sup's filler :u! Must preserve exact W7 semantics (matching no-rewrite).
    let rev_ofn = r#"
Prefix(:=<http://example.org/a84f17r#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a84f17r>
  Declaration(Class(:A)) Declaration(Class(:B))
  Declaration(DataProperty(:sub)) Declaration(DataProperty(:sup))
  SubDataPropertyOf(:sub :sup)
  DataPropertyRange(:sub :u)
  SubClassOf(:A DataMaxCardinality(1 :sup :u))
  SubClassOf(DataMaxCardinality(1 :sup rdfs:Literal) :B)
)
"#;
    let out = run_km_classify_env(
        "f17_rev_rbox",
        rev_ofn,
        &["--lenient", "--unknown-datatypes=free"],
        &[("KM_TIMING", "1")],
        30,
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        !stderr.contains("range occurrence(s) read as rdfs:Literal"),
        "reversed RBox range must NOT rewrite :u to rdfs:Literal; stderr={stderr}"
    );
    if out.status.success() {
        let (cons, _, subs) = parse_closure(&out.stdout);
        assert!(cons);
        assert!(
            !subs.contains(&(":A".to_string(), ":B".to_string())),
            "unsound :A<=:B inferred from sub-property range!"
        );
    }

    // 3. DatatypeDefinition(:d xsd:integer) is NOT an unknown datatype and must not be
    //    rewritten to rdfs:Literal even with DataPropertyRange(:p :d).
    let def_ofn = r#"
Prefix(:=<http://example.org/a84f17d#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a84f17d>
  Declaration(Class(:A))
  Declaration(Datatype(:d))
  Declaration(DataProperty(:p))
  DatatypeDefinition(:d xsd:integer)
  DataPropertyRange(:p :d)
  SubClassOf(:A DataExactCardinality(1 :p :d))
  SubClassOf(:A DataSomeValuesFrom(:p xsd:string))
)
"#;
    let out = run_km_classify_env(
        "f17_dtdef",
        def_ofn,
        &["--lenient", "--unknown-datatypes=free"],
        &[],
        30,
    );
    assert!(out.status.success(), "stderr={}", String::from_utf8_lossy(&out.stderr));
    let (cons, unsat, _) = parse_closure(&out.stdout);
    assert!(cons);
    assert_eq!(
        unsat,
        BTreeSet::from([":A".to_string()]),
        "DatatypeDefinition(:d xsd:integer) must stay disjoint from xsd:string"
    );
}

// ============================================================================
// F18 (`475e125dc`): passing boundary tests & mutant killers
// ============================================================================

/// F18 Product-Model Theorem: pure nominal-free, ABox-free, top-role-free,
/// rule-free TBox with `FunctionalDataProperty`, `ReflexiveObjectProperty`,
/// and datatype-bearing `EquivalentClasses` is admitted by `KM_ROUTE=ht_bridge`
/// and matches `auto` exactly.
#[test]
fn f18_product_model_nominal_free_tboxes_exact() {
    let ofn = r#"
Prefix(:=<http://example.org/a84f18nf#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a84f18nf>
  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C)) Declaration(Class(:D))
  Declaration(ObjectProperty(:r))
  Declaration(DataProperty(:p)) Declaration(DataProperty(:q)) Declaration(DataProperty(:q2))
  SubDataPropertyOf(:q :q2)
  ReflexiveObjectProperty(:r)
  FunctionalDataProperty(:p)
  EquivalentClasses(:A DataMaxCardinality(2 :p xsd:int))
  SubClassOf(:A ObjectSomeValuesFrom(:r :B))
  SubClassOf(:C DataMinCardinality(2 :q xsd:int))
  SubClassOf(:D DataSomeValuesFrom(:q xsd:int))
)
"#;
    for (tag, env) in [
        ("auto", &[][..]),
        ("ht_bridge", &[("KM_ROUTE", "ht_bridge")][..]),
        ("cb_plain16", &[("KM_ROUTE", "cb_plain16")][..]),
    ] {
        let out = run_km_classify_env(&format!("f18_nf_{tag}"), ofn, &[], env, 30);
        if tag == "cb_plain16" && out.status.code() == Some(3) {
            continue;
        }
        assert!(out.status.success(), "{tag} stderr={}", String::from_utf8_lossy(&out.stderr));
        let (cons, unsat, subs) = parse_closure(&out.stdout);
        assert!(cons, "{tag}: must be consistent");
        assert!(unsat.is_empty(), "{tag}: unexpected unsat {unsat:?}");
        assert!(
            subs.contains(&(":B".to_string(), ":A".to_string()))
                && subs.contains(&(":C".to_string(), ":A".to_string()))
                && subs.contains(&(":D".to_string(), ":A".to_string())),
            "{tag}: :A === owl:Thing (functional :p => <=2 :p.int) must subsume :B, :C, :D, got {subs:?}"
        );
    }
}

/// F18 256-step bounded fallback MUST fail closed (`rc=3` on `KM_ROUTE=ht_bridge`,
/// never guess!) when unforced disjunctions exceed the 256-step budget, while
/// `auto` solves cleanly via CB with the exact OWL 2 answer.
#[test]
fn f18_unitprop_256_step_budget_fails_closed() {
    let mut decls = vec![
        "Declaration(Class(:A))".to_string(),
        "Declaration(Class(:C))".to_string(),
        "Declaration(DataProperty(:p))".to_string(),
        "Declaration(DataProperty(:q))".to_string(),
        "Declaration(DataProperty(:q2))".to_string(),
        "Declaration(NamedIndividual(:a))".to_string(),
    ];
    let mut axioms = Vec::new();
    // 10 unforced disjunctions with `false` branch rejected at the end -> 2^10 = 1024 > 256 steps.
    for i in 0..10 {
        decls.push(format!("Declaration(Class(:U{i}))"));
        decls.push(format!("Declaration(Class(:V{i}))"));
        axioms.push(format!("SubClassOf(owl:Thing ObjectUnionOf(:U{i} :V{i}))"));
    }
    // Contradiction at the end requiring a nominal to be satisfied (unsatisfiable on blank node).
    axioms.push("SubDataPropertyOf(:q :q2)".to_string());
    axioms.push("FunctionalDataProperty(:p)".to_string());
    axioms.push("EquivalentClasses(:A DataMaxCardinality(2 :p xsd:int))".to_string());
    axioms.push("SubClassOf(:A ObjectOneOf(:a))".to_string());
    axioms.push("SubClassOf(:C DataMinCardinality(2 :q xsd:int))".to_string());
    axioms.push("ClassAssertion(:C :a)".to_string());

    let ofn = format!(
        "Prefix(:=<http://example.org/a84cap#>)\n\
         Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n\
         Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n\
         Ontology(<http://example.org/a84cap>\n  {}\n  {}\n)\n",
        decls.join("\n  "),
        axioms.join("\n  ")
    );

    let bridge = run_km_classify_env(
        "f18_cap_bridge",
        &ofn,
        &[],
        &[("KM_ROUTE", "ht_bridge")],
        30,
    );
    assert_eq!(
        bridge.status.code(),
        Some(3),
        "ht_bridge must defer (rc=3) when blank witness fails or exceeds budget; got {:?}, stdout={}",
        bridge.status.code(),
        String::from_utf8_lossy(&bridge.stdout)
    );

    let auto = run_km_classify_env("f18_cap_auto", &ofn, &[], &[], 30);
    assert!(auto.status.success(), "stderr={}", String::from_utf8_lossy(&auto.stderr));
    let (cons, unsat, _) = parse_closure(&auto.stdout);
    assert!(cons, "auto must solve consistently via CB");
    assert!(unsat.is_empty(), "expected no unsat classes, got {unsat:?}");
}

/// Kills surviving non-equivalent mutant `M_F18_09_drop_unitprop_single_var_probe`
/// (`bridge.rs`: `if count == 1` inside `UnitProp::propagate`).
/// Uses 150 single-variable self-implications `¬:X_i ⊑ :X_i` (forcing `:X_i = true`
/// in 0 search steps via `count == 1`). Without `count == 1`, `UnitProp` stalls
/// and the 256-step fallback tries `false` then `true` on each `:X_i`, exceeding
/// 256 steps (300 > 256) and deferring `KM_ROUTE=ht_bridge` with `rc=3`.
#[test]
fn f18_unitprop_single_var_probe_kills_m_f18_09() {
    let mut decls = vec![
        "Declaration(Class(:C))".to_string(),
        "Declaration(DataProperty(:q))".to_string(),
        "Declaration(DataProperty(:q2))".to_string(),
        "Declaration(NamedIndividual(:a))".to_string(),
    ];
    let mut axioms = Vec::new();
    for i in 0..150 {
        decls.push(format!("Declaration(Class(:X{i}))"));
        axioms.push(format!("SubClassOf(ObjectComplementOf(:X{i}) :X{i})"));
    }
    axioms.push("SubDataPropertyOf(:q :q2)".to_string());
    axioms.push("SubClassOf(:C DataMinCardinality(2 :q xsd:int))".to_string());
    axioms.push("ClassAssertion(:C :a)".to_string());

    let ofn = format!(
        "Prefix(:=<http://example.org/a84m09#>)\n\
         Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n\
         Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n\
         Ontology(<http://example.org/a84m09>\n  {}\n  {}\n)\n",
        decls.join("\n  "),
        axioms.join("\n  ")
    );
    let out = run_km_classify_env(
        "f18_m09_bridge",
        &ofn,
        &[],
        &[("KM_ROUTE", "ht_bridge")],
        30,
    );
    assert!(
        out.status.success(),
        "UnitProp single-var probe must solve 150 ¬X_i⊑X_i in 0 search steps on ht_bridge (kills M_F18_09); got rc={:?}, stderr={}",
        out.status.code(),
        String::from_utf8_lossy(&out.stderr)
    );
    let (cons, unsat, _) = parse_closure(&out.stdout);
    assert!(cons);
    assert!(unsat.is_empty(), "unexpected unsat {unsat:?}");
}

/// Boundary tests for `is_pure_nominal_free_tbox` guard clauses: ABox
/// `ClassAssertion` without `ObjectOneOf`, `SameIndividual` without `ObjectOneOf`,
/// and `owl:topObjectProperty` must NOT be treated as pure nominal-free TBoxes
/// when a datatype-bearing axiom forces an unsatisfied blank-data-node consequence.
#[test]
fn f18_non_nominal_free_guards_abox_and_top_object_prop() {
    let cases = [
        (
            "abox_class_assertion_only",
            "Declaration(Class(:D)) Declaration(ObjectProperty(:r)) Declaration(NamedIndividual(:a)) \
             SubDataPropertyOf(:q :q2) FunctionalDataProperty(:p) \
             EquivalentClasses(:A DataMaxCardinality(2 :p xsd:int)) \
             SubClassOf(:A ObjectSomeValuesFrom(:r :D)) \
             SubClassOf(:C DataMinCardinality(2 :q xsd:int)) \
             ClassAssertion(:C :a)",
        ),
        (
            "same_individual_only",
            "Declaration(Class(:D)) Declaration(ObjectProperty(:r)) \
             Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b)) \
             SubDataPropertyOf(:q :q2) FunctionalDataProperty(:p) \
             EquivalentClasses(:A DataMaxCardinality(2 :p xsd:int)) \
             SubClassOf(:A ObjectSomeValuesFrom(:r :D)) \
             SubClassOf(:C DataMinCardinality(2 :q xsd:int)) \
             SameIndividual(:a :b)",
        ),
        (
            "top_object_property",
            "Declaration(Class(:D)) Declaration(ObjectProperty(:r)) \
             SubDataPropertyOf(:q :q2) FunctionalDataProperty(:p) \
             EquivalentClasses(:A DataMaxCardinality(2 :p xsd:int)) \
             SubClassOf(:A ObjectSomeValuesFrom(:r :D)) \
             SubClassOf(:C DataMinCardinality(2 :q xsd:int)) \
             SubClassOf(:D ObjectSomeValuesFrom(owl:topObjectProperty :A))",
        ),
    ];
    for (tag, body) in cases {
        let ofn = format!(
            "Prefix(:=<http://example.org/a84g#>) \
             Prefix(owl:=<http://www.w3.org/2002/07/owl#>) \
             Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>) \
             Ontology(<http://example.org/a84g> \
               Declaration(Class(:A)) Declaration(Class(:C)) \
               Declaration(DataProperty(:p)) Declaration(DataProperty(:q)) Declaration(DataProperty(:q2)) \
               {body})"
        );
        // Raw ht_bridge MUST defer (rc=3) because !is_pure_nominal_free_tbox and
        // blank data node forces :A=true => ∃:r.:D=true (impossible on blank node).
        let bridge = run_km_classify_env(
            &format!("f18_guard_{tag}_bridge"),
            &ofn,
            &[],
            &[("KM_ROUTE", "ht_bridge")],
            30,
        );
        assert_eq!(
            bridge.status.code(),
            Some(3),
            "{tag}: ht_bridge must defer (rc=3) when non-nominal-free guard fires; got {:?}, stderr={}",
            bridge.status.code(),
            String::from_utf8_lossy(&bridge.stderr)
        );
        // Auto mode solves cleanly via CB.
        let auto = run_km_classify_env(&format!("f18_guard_{tag}_auto"), &ofn, &[], &[], 30);
        assert!(auto.status.success(), "{tag} auto stderr={}", String::from_utf8_lossy(&auto.stderr));
        let (cons, unsat, _) = parse_closure(&auto.stdout);
        assert!(cons, "{tag}: must be consistent");
        assert!(unsat.is_empty(), "{tag}: unexpected unsat {unsat:?}");
    }
}

// ============================================================================
// F18 (`475e125dc`) CONFIRMED BLOCKER WITNESSES (red-to-green; exact OWL 2 DL)
// ============================================================================

fn build_unitprop_reflexive_regression_ofn(
    k: usize,
    with_class_assertion: bool,
    trap_kind: &str,
) -> String {
    let mut decls = vec![
        "Declaration(Class(:Bad))".to_string(),
        "Declaration(Class(:C))".to_string(),
        "Declaration(ObjectProperty(:r))".to_string(),
        "Declaration(DataProperty(:q))".to_string(),
        "Declaration(DataProperty(:q2))".to_string(),
        "Declaration(NamedIndividual(:a))".to_string(),
    ];
    if trap_kind == "dtequiv" {
        decls.push("Declaration(Class(:A))".to_string());
        decls.push("Declaration(DataProperty(:p))".to_string());
    }
    if trap_kind == "forall" {
        decls.push("Declaration(Class(:B))".to_string());
    }
    for i in 0..k {
        decls.push(format!("Declaration(Class(:X{i}))"));
        decls.push(format!("Declaration(Class(:Y{i}))"));
    }
    let mut axioms = Vec::new();
    // Place k disjunctions FIRST so base v2.1.1's 200k-step blank_witness_search
    // exhausts its budget and defers to CB (returning exact consistent=true),
    // while F18's UnitProp resolves all X_i=true, Y_i=false in 0 search steps
    // while ignoring ReflexiveObjectProperty(:r)!
    for i in 0..k {
        axioms.push(format!("SubClassOf(owl:Thing ObjectUnionOf(:X{i} :Y{i}))"));
    }
    for i in 0..k {
        axioms.push(format!("SubClassOf(:Y{i} :Bad)"));
    }
    axioms.push("SubClassOf(:Bad owl:Nothing)".to_string());
    axioms.push("SubDataPropertyOf(:q :q2)".to_string());
    axioms.push("ReflexiveObjectProperty(:r)".to_string());
    match trap_kind {
        "hasself" => {
            axioms.push(
                "SubClassOf(ObjectIntersectionOf(:X0 ObjectHasSelf(:r)) ObjectOneOf(:a))"
                    .to_string(),
            );
        }
        "some" => {
            axioms.push(
                "SubClassOf(ObjectIntersectionOf(:X0 ObjectSomeValuesFrom(:r owl:Thing)) ObjectOneOf(:a))"
                    .to_string(),
            );
        }
        "forall" => {
            axioms.push("SubClassOf(:X0 ObjectAllValuesFrom(:r :B))".to_string());
            axioms.push("SubClassOf(:B ObjectOneOf(:a))".to_string());
        }
        "dtequiv" => {
            axioms.push("FunctionalDataProperty(:p)".to_string());
            axioms.push("EquivalentClasses(:A DataMaxCardinality(2 :p xsd:int))".to_string());
            axioms.push(
                "SubClassOf(ObjectIntersectionOf(:A ObjectHasSelf(:r)) ObjectOneOf(:a))"
                    .to_string(),
            );
        }
        _ => unreachable!(),
    }
    axioms.push("SubClassOf(:C DataMinCardinality(2 :q xsd:int))".to_string());
    if with_class_assertion {
        axioms.push("ClassAssertion(:C :a)".to_string());
    }
    format!(
        "Prefix(:=<http://example.org/a84reg#>)\n\
         Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n\
         Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n\
         Ontology(<http://example.org/a84reg>\n  {}\n  {}\n)\n",
        decls.join("\n  "),
        axioms.join("\n  ")
    )
}

/// F18 BLOCKER #1A (DIRECT SOUNDNESS REGRESSION FROM BASE v2.1.1 AND 2.1.0):
/// Strict OWL 2 DL ontologies where:
/// - Model: Delta_I = {a}, X_i^I = C^I = (A^I = B^I) = {a}, Bad^I = Y_i^I = empty,
///   r^I = {(a, a)}, q^I = q2^I = {(a, 1), (a, 2)}, p^I = empty.
/// - HermiT 1.4.5.519, JFact, Konclude 1138, released KM 2.1.0, and base v2.1.1
///   (`df7788951` non-PGO and PGO): `consistent=true`, `unsat={:Bad, :Y0..:Y17}`.
/// - Unpatched F18 (`475e125dc` / `628fe9f9b`): WRONG `rc=0 consistent=false`
///   across strict, lenient, `--realize`, `KM_ROUTE=ht_bridge`, and debug build!
#[test]
fn f18_blocker_direct_regression_unitprop_reflexive_false_inconsistency() {
    let mut expected_unsat: BTreeSet<String> = (0..18).map(|i| format!(":Y{i}")).collect();
    expected_unsat.insert(":Bad".to_string());

    for trap in ["hasself", "some", "forall", "dtequiv"] {
        let ofn = build_unitprop_reflexive_regression_ofn(18, true, trap);
        for (mode, args) in [
            ("strict", &[][..]),
            ("lenient", &["--lenient", "--unknown-datatypes=free"][..]),
            ("realize", &["--realize"][..]),
        ] {
            let out = run_km_classify_env(
                &format!("f18_reg_incons_{trap}_{mode}"),
                &ofn,
                args,
                &[],
                30,
            );
            assert!(
                out.status.success(),
                "{trap}/{mode} stderr={}",
                String::from_utf8_lossy(&out.stderr)
            );
            let (cons, unsat, _) = parse_closure(&out.stdout);
            assert!(
                cons,
                "F18 BLOCKER REGRESSION ({trap}/{mode}): satisfiable strict OWL 2 DL ontology \
                 (solved exactly by base v2.1.1 & 2.1.0) wrongly reported inconsistent!"
            );
            assert_eq!(
                unsat, expected_unsat,
                "F18 BLOCKER REGRESSION ({trap}/{mode}): wrong unsat set {unsat:?}"
            );
        }
    }
}

/// F18 BLOCKER #1B (DIRECT SOUNDNESS REGRESSION FROM BASE v2.1.1 AND 2.1.0 —
/// UNSOUND UNSATISFIABLE CLASS `:C`):
/// Same witnesses without `ClassAssertion(:C :a)`.
/// - HermiT 1.4.5.519, JFact, Konclude 1138, KM 2.1.0, and base v2.1.1:
///   `consistent=true`, `:C` is satisfiable (`unsat={:Bad, :Y0..:Y17}`).
/// - Unpatched F18 (`475e125dc` / `628fe9f9b`): WRONG `rc=0` with `:C` in `unsat`!
#[test]
fn f18_blocker_direct_regression_unitprop_reflexive_unsound_unsat_class() {
    let mut expected_unsat: BTreeSet<String> = (0..18).map(|i| format!(":Y{i}")).collect();
    expected_unsat.insert(":Bad".to_string());

    for trap in ["hasself", "dtequiv"] {
        let ofn = build_unitprop_reflexive_regression_ofn(18, false, trap);
        for (mode, args) in [
            ("strict", &[][..]),
            ("lenient", &["--lenient", "--unknown-datatypes=free"][..]),
        ] {
            let out = run_km_classify_env(
                &format!("f18_reg_unsatC_{trap}_{mode}"),
                &ofn,
                args,
                &[],
                30,
            );
            assert!(
                out.status.success(),
                "{trap}/{mode} stderr={}",
                String::from_utf8_lossy(&out.stderr)
            );
            let (cons, unsat, _) = parse_closure(&out.stdout);
            assert!(cons, "F18 BLOCKER REGRESSION ({trap}/{mode}): must be consistent");
            assert!(
                !unsat.contains(":C"),
                "F18 BLOCKER REGRESSION ({trap}/{mode}): satisfiable class :C wrongly reported unsat!"
            );
            assert_eq!(
                unsat, expected_unsat,
                "F18 BLOCKER REGRESSION ({trap}/{mode}): wrong unsat set {unsat:?}"
            );
        }
    }
}

/// F18 BLOCKER #2 (PARTIAL-FIX GAP — 6 MINIMAL 5–6 AXIOM STRICT OWL 2 DL WITNESSES):
/// Because `bridge.rs:8869-8908` strips `__data__(x)` from `ReflexiveObjectProperty(:r)`
/// and installs `ObjectHasSelf(:r)` globally on every completion node (including data
/// nodes), while `blank_data_node_holds` / `blank_witness_unit_prop_then_bounded_search`
/// assume data nodes have zero edges, all 6 minimal strict OWL 2 DL ontologies below
/// return WRONG `rc=0 consistent=false` on unpatched `628fe9f9b` (HermiT 1.4.5.519,
/// JFact, and Konclude 1138 all return `consistent=true, unsat=[]`).
#[test]
fn f18_blocker_partial_fix_minimal_reflexive_nominal_false_inconsistency() {
    let cases = [
        (
            "refl_domain_nom",
            "Declaration(Class(:C)) Declaration(ObjectProperty(:r)) \
             Declaration(DataProperty(:q)) Declaration(DataProperty(:q2)) \
             Declaration(NamedIndividual(:a)) \
             SubDataPropertyOf(:q :q2) \
             ReflexiveObjectProperty(:r) \
             ObjectPropertyDomain(:r ObjectOneOf(:a)) \
             SubClassOf(:C DataMinCardinality(2 :q xsd:int)) \
             ClassAssertion(:C :a)",
        ),
        (
            "refl_range_nom",
            "Declaration(Class(:C)) Declaration(ObjectProperty(:r)) \
             Declaration(DataProperty(:q)) Declaration(DataProperty(:q2)) \
             Declaration(NamedIndividual(:a)) \
             SubDataPropertyOf(:q :q2) \
             ReflexiveObjectProperty(:r) \
             ObjectPropertyRange(:r ObjectOneOf(:a)) \
             SubClassOf(:C DataMinCardinality(2 :q xsd:int)) \
             ClassAssertion(:C :a)",
        ),
        (
            "refl_hasself_nom",
            "Declaration(Class(:A)) Declaration(Class(:C)) Declaration(ObjectProperty(:r)) \
             Declaration(DataProperty(:p)) Declaration(DataProperty(:q)) Declaration(DataProperty(:q2)) \
             Declaration(NamedIndividual(:a)) \
             SubDataPropertyOf(:q :q2) ReflexiveObjectProperty(:r) FunctionalDataProperty(:p) \
             EquivalentClasses(:A DataMaxCardinality(2 :p xsd:int)) \
             SubClassOf(ObjectIntersectionOf(:A ObjectHasSelf(:r)) ObjectOneOf(:a)) \
             SubClassOf(:C DataMinCardinality(2 :q xsd:int)) ClassAssertion(:C :a)",
        ),
        (
            "refl_some_nom",
            "Declaration(Class(:A)) Declaration(Class(:C)) Declaration(ObjectProperty(:r)) \
             Declaration(DataProperty(:p)) Declaration(DataProperty(:q)) Declaration(DataProperty(:q2)) \
             Declaration(NamedIndividual(:a)) \
             SubDataPropertyOf(:q :q2) ReflexiveObjectProperty(:r) FunctionalDataProperty(:p) \
             EquivalentClasses(:A DataMaxCardinality(2 :p xsd:int)) \
             SubClassOf(ObjectIntersectionOf(:A ObjectSomeValuesFrom(:r owl:Thing)) ObjectOneOf(:a)) \
             SubClassOf(:C DataMinCardinality(2 :q xsd:int)) ClassAssertion(:C :a)",
        ),
        (
            "refl_max0_nom",
            "Declaration(Class(:A)) Declaration(Class(:C)) Declaration(ObjectProperty(:r)) \
             Declaration(DataProperty(:p)) Declaration(DataProperty(:q)) Declaration(DataProperty(:q2)) \
             Declaration(NamedIndividual(:a)) \
             SubDataPropertyOf(:q :q2) ReflexiveObjectProperty(:r) FunctionalDataProperty(:p) \
             EquivalentClasses(:A DataMaxCardinality(2 :p xsd:int)) \
             SubClassOf(ObjectIntersectionOf(:A ObjectComplementOf(ObjectMaxCardinality(0 :r owl:Thing))) ObjectOneOf(:a)) \
             SubClassOf(:C DataMinCardinality(2 :q xsd:int)) ClassAssertion(:C :a)",
        ),
        (
            "refl_forall_nom",
            "Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C)) Declaration(ObjectProperty(:r)) \
             Declaration(DataProperty(:p)) Declaration(DataProperty(:q)) Declaration(DataProperty(:q2)) \
             Declaration(NamedIndividual(:a)) \
             SubDataPropertyOf(:q :q2) ReflexiveObjectProperty(:r) FunctionalDataProperty(:p) \
             EquivalentClasses(:A DataMaxCardinality(2 :p xsd:int)) \
             SubClassOf(:A ObjectAllValuesFrom(:r :B)) \
             SubClassOf(:B ObjectOneOf(:a)) \
             SubClassOf(:C DataMinCardinality(2 :q xsd:int)) ClassAssertion(:C :a)",
        ),
    ];
    for (tag, body) in cases {
        let ofn = format!(
            "Prefix(:=<http://example.org/a84p#>) \
             Prefix(owl:=<http://www.w3.org/2002/07/owl#>) \
             Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>) \
             Ontology(<http://example.org/a84p> {body})"
        );
        let out = run_km_classify_env(&format!("f18_partial_{tag}"), &ofn, &[], &[], 30);
        assert!(out.status.success(), "{tag} stderr={}", String::from_utf8_lossy(&out.stderr));
        let (cons, unsat, _) = parse_closure(&out.stdout);
        assert!(
            cons,
            "F18 PARTIAL-FIX BLOCKER ({tag}): satisfiable strict OWL 2 DL ontology \
             wrongly reported inconsistent!"
        );
        assert!(unsat.is_empty(), "F18 PARTIAL-FIX BLOCKER ({tag}): unexpected unsat {unsat:?}");
    }
}
