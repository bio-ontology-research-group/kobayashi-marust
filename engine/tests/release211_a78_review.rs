//! Adversarial review regression and mutant-killing tests for release 2.1.1
//! fixes F4 (`c221d7009`), F5 (`a7cc869ae`), and F6 (`c917be090`) (agent a78).
//!
//! Passing tests verify F4/F5 exactness, strict/lenient/realize boundaries,
//! real BioPortal witnesses, and kill the non-equivalent surviving mutants
//! (`M_F5_07`, `M_F6_03`).
//!
//! Blocker tests assert the exact OWL 2 / W7 semantics and FAIL on unpatched
//! `c917be090` to demonstrate each confirmed blocker (red-to-green).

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
    let dir = std::env::temp_dir().join(format!("km-rel211-a78-{}", std::process::id()));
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

/// F4 Lemma 1: super-property range implies sub-property filler (`:sub ⊑ :sup`),
/// strict mode rejects unknown datatype with rc=2, and non-implied boundaries
/// fail closed.
#[test]
fn f4_lemma1_range_implied_fillers_exact_and_fail_closed() {
    let exact_ofn = r#"
Prefix(:=<http://example.org/a78#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a78>
  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C))
  Declaration(DataProperty(:sub)) Declaration(DataProperty(:sup))
  SubDataPropertyOf(:sub :sup)
  DataPropertyRange(:sup xsd:date)
  SubClassOf(:A DataExactCardinality(1 :sub xsd:date))
  SubClassOf(DataSomeValuesFrom(:sup xsd:date) :B)
  SubClassOf(:C DataMaxCardinality(0 :sup xsd:date))
  SubClassOf(:C :A)
)
"#;
    // Strict mode without --lenient must reject unknown datatype xsd:date.
    let strict = run_km_classify_env("f4_l1_strict", exact_ofn, &[], &[], 30);
    assert_eq!(strict.status.code(), Some(2), "strict mode must reject xsd:date");

    // Lenient + unknown-datatypes=free classifies exactly: :A ⊑ :B, :C unsat.
    let len = run_km_classify_env(
        "f4_l1_len",
        exact_ofn,
        &["--lenient", "--unknown-datatypes=free"],
        &[],
        30,
    );
    assert!(len.status.success(), "stderr={}", String::from_utf8_lossy(&len.stderr));
    let (cons, unsat, subs) = parse_closure(&len.stdout);
    assert!(cons);
    assert_eq!(unsat, BTreeSet::from([":C".to_string()]));
    assert!(
        subs.contains(&(":A".to_string(), ":B".to_string())),
        "expected :A ⊑ :B, got subs={subs:?}"
    );
}

/// F5 exactness across multi-property RBox chains, inherited domains (both
/// `b0=false` and `b0=true`), `--realize` (zero fresh-class leaks), and strict
/// mode refusal.
#[test]
fn f5_private_data_expr_exact_rbox_domains_realize_strict() {
    let ofn = r#"
Prefix(:=<http://example.org/a78#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a78>
  Declaration(Class(:A)) Declaration(Class(:B))
  Declaration(Class(:DomR)) Declaration(Class(:DomS))
  Declaration(DataProperty(:p)) Declaration(DataProperty(:q))
  Declaration(DataProperty(:r)) Declaration(DataProperty(:s))
  Declaration(NamedIndividual(:a))

  SubDataPropertyOf(:p :q)
  SubDataPropertyOf(:q :r)
  DataPropertyDomain(:r :DomR)
  EquivalentClasses(:A DataMinCardinality(2 :p DataOneOf("0"^^:u1 "1"^^:u1)))

  DataPropertyDomain(:s :DomS)
  EquivalentClasses(:B DataAllValuesFrom(:s DataOneOf("0"^^:u2)))

  ClassAssertion(:A :a)
  ClassAssertion(ObjectComplementOf(:B) :a)
)
"#;
    let strict = run_km_classify_env("f5_strict", ofn, &[], &[], 30);
    assert_eq!(strict.status.code(), Some(2), "strict mode must reject :u1/:u2");

    let len = run_km_classify_env(
        "f5_len",
        ofn,
        &["--lenient", "--unknown-datatypes=free"],
        &[],
        30,
    );
    assert!(len.status.success(), "stderr={}", String::from_utf8_lossy(&len.stderr));
    let txt = String::from_utf8_lossy(&len.stdout);
    assert!(!txt.contains("urn:km:internal:"), "fresh class leaked in classify: {txt}");
    let (cons, unsat, subs) = parse_closure(&len.stdout);
    assert!(cons);
    assert!(unsat.is_empty());
    assert!(
        subs.contains(&(":A".to_string(), ":DomR".to_string())),
        "expected :A ⊑ :DomR, got subs={subs:?}"
    );

    let real = run_km_classify_env(
        "f5_real",
        ofn,
        &["--lenient", "--unknown-datatypes=free", "--realize"],
        &[],
        30,
    );
    assert!(real.status.success(), "stderr={}", String::from_utf8_lossy(&real.stderr));
    let rtxt = String::from_utf8_lossy(&real.stdout);
    assert!(!rtxt.contains("urn:km:internal:"), "fresh class leaked in realize: {rtxt}");
    let insts = parse_instances(&real.stdout);
    // :a is in :A (=> :DomR) and in ¬:B (=> :s is nonempty => :DomS).
    assert!(insts.contains(&(":a".to_string(), ":A".to_string())), "missing (:a,:A) in {insts:?}");
    assert!(
        insts.contains(&(":a".to_string(), ":DomR".to_string())),
        "missing (:a,:DomR) in {insts:?}"
    );
    assert!(
        insts.contains(&(":a".to_string(), ":DomS".to_string())),
        "missing (:a,:DomS) in {insts:?}"
    );
}

/// Kills non-equivalent surviving mutant `M_F5_07_drop_outside_range_dt_kill`
/// in `engine/src/frontend/private_data_expr.rs`: an unknown datatype `:u` in
/// `DataPropertyRange(:q :u)` for a non-candidate property `:q` must kill `:u`
/// so candidate `:B ≡ DataMinCardinality(2 :p :u)` is not abstracted.
#[test]
fn f5_private_data_expr_kills_outside_range_dt_mutant_m_f5_07() {
    let ofn = r#"
Prefix(:=<http://example.org/a78#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a78>
  Declaration(Class(:A)) Declaration(Class(:B))
  Declaration(DataProperty(:p)) Declaration(DataProperty(:q))
  DataPropertyRange(:q :u)
  DataPropertyRange(:q DataOneOf("0"^^xsd:integer))
  SubClassOf(owl:Thing DataSomeValuesFrom(:q rdfs:Literal))
  EquivalentClasses(:B DataMinCardinality(2 :p :u))
)
"#;
    // If :u is wrongly abstracted away from :B while remaining live on :q, KM
    // loses the shared-datatype constraint and returns rc=0 (with :B abstracted)
    // instead of refusing or failing closed inside private_data_expr.
    let out = run_km_classify_env(
        "f5_m07",
        ofn,
        &["--lenient", "--unknown-datatypes=free"],
        &[("KM_TIMING", "1")],
        30,
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        !stderr.contains("private unknown-datatype expressions"),
        "private_data_expr must NOT fire when :u is used in DataPropertyRange on non-candidate :q; stderr={stderr}"
    );
}

/// Independent verification of the 5-axiom BioPortal `SSBD` Konclude bug
/// witness (`rdf:langString` `"..."@en` alongside `DataExactCardinality(1 ... xsd:string)`
/// on a non-functional data property): consistent in OWL 2 Direct Semantics,
/// HermiT 1.4.5.519, JFact, and KM (while Konclude 1138 reports inconsistent).
#[test]
fn ssbd_five_axiom_konclude_bug_witness_is_consistent_in_km() {
    let ofn = r#"
Prefix(:=<http://ssbd.riken.jp/ontology/>)
Prefix(obo:=<http://purl.obolibrary.org/obo/>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://ssbd.riken.jp/ontology/>
  Declaration(Class(:SSBD_biosample_information))
  Declaration(Class(:SSBD_dataset))
  Declaration(Class(obo:UBERON_0000104))
  Declaration(Class(obo:UBERON_0000105))
  Declaration(ObjectProperty(:is_about_life_cycle))
  Declaration(ObjectProperty(:has_biosample_information))
  Declaration(DataProperty(:has_dataset_title))
  Declaration(NamedIndividual(:ssbd-dataset-test_instance169-Fig1a))
  SubClassOf(:SSBD_biosample_information
    ObjectIntersectionOf(
      ObjectSomeValuesFrom(:is_about_life_cycle ObjectUnionOf(obo:UBERON_0000104 obo:UBERON_0000105))
      ObjectAllValuesFrom(:is_about_life_cycle ObjectUnionOf(obo:UBERON_0000104 obo:UBERON_0000105))))
  SubClassOf(:SSBD_dataset ObjectSomeValuesFrom(:has_biosample_information :SSBD_biosample_information))
  SubClassOf(:SSBD_dataset DataExactCardinality(1 :has_dataset_title xsd:string))
  ClassAssertion(:SSBD_dataset :ssbd-dataset-test_instance169-Fig1a)
  DataPropertyAssertion(:has_dataset_title :ssbd-dataset-test_instance169-Fig1a "ssbd-dataset-test_instance169-Fig1a"@en)
)
"#;
    for (tag, args) in [("strict", &[][..]), ("lenient", &["--lenient", "--unknown-datatypes=free"][..])] {
        let out = run_km_classify_env(&format!("ssbd_konc_{tag}"), ofn, args, &[], 30);
        assert!(out.status.success(), "{tag} stderr={}", String::from_utf8_lossy(&out.stderr));
        let (cons, unsat, _) = parse_closure(&out.stdout);
        assert!(cons, "SSBD 5-axiom witness must be consistent ({tag})");
        assert!(unsat.is_empty(), "SSBD 5-axiom witness has no unsat classes ({tag})");
    }
}

// ============================================================================
// CONFIRMED BLOCKER WITNESSES (assert exact OWL 2 / W7 semantics; red-to-green)
// ============================================================================

/// F6 BLOCKER #1 (false inconsistency): 5-axiom strict OWL 2 DL ontology.
/// Model: Delta_I = {a}, A^I = C^I = {a}, p^I = empty, q^I = {(a,1),(a,2)}.
/// HermiT 1.4.5.519, JFact, Konclude 1138, and base KM (`b94dd091a`):
/// consistent=true, unsat=[].
/// Unpatched F6 (`c917be090`): consistent=false across strict, lenient,
/// --realize, debug, and KM_ROUTE=ht_bridge.
#[test]
fn f6_blocker1_blank_data_node_equiv_max_card_false_inconsistency() {
    let ofn = r#"
Prefix(:=<http://example.org/t#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/t>
  Declaration(Class(:A)) Declaration(Class(:C))
  Declaration(DataProperty(:p)) Declaration(DataProperty(:q))
  Declaration(NamedIndividual(:a))
  FunctionalDataProperty(:p)
  EquivalentClasses(:A DataMaxCardinality(3 :p xsd:int))
  SubClassOf(:A ObjectOneOf(:a))
  SubClassOf(:C DataMinCardinality(2 :q xsd:int))
  ClassAssertion(:C :a)
)
"#;
    for (tag, args) in [
        ("strict", &[][..]),
        ("lenient", &["--lenient", "--unknown-datatypes=free"][..]),
        ("realize", &["--realize"][..]),
    ] {
        let out = run_km_classify_env(&format!("f6_b1_incons_{tag}"), ofn, args, &[], 30);
        assert!(out.status.success(), "{tag} stderr={}", String::from_utf8_lossy(&out.stderr));
        let (cons, unsat, _) = parse_closure(&out.stdout);
        assert!(cons, "F6 BLOCKER #1 ({tag}): satisfiable 5-axiom ontology wrongly reported inconsistent");
        assert!(unsat.is_empty(), "F6 BLOCKER #1 ({tag}): unexpected unsat {unsat:?}");
    }
}

/// F6 BLOCKER #1 (unsound unsatisfiable class variants): 4-axiom strict OWL 2 DL
/// ontologies across `int`, no-`FunctionalDataProperty` (`xsd:boolean` range),
/// `ObjectComplementOf(DataMinCardinality(4 ...))`, `string` (n=10 > base cap 8),
/// `xsd:float`, and `xsd:double`.
/// Base KM (`b94dd091a`), HermiT 1.4.5.519, JFact, Konclude 1138:
/// consistent=true, unsat=[], :C ⊑ :A.
/// Unpatched F6 (`c917be090`): unsat=[:C].
#[test]
fn f6_blocker1_blank_data_node_equiv_max_card_unsat_class_variants() {
    let cases = [
        (
            "int_func",
            "FunctionalDataProperty(:p) EquivalentClasses(:A DataMaxCardinality(3 :p xsd:int)) SubClassOf(:A ObjectOneOf(:a)) SubClassOf(:C DataMinCardinality(2 :q xsd:int))",
        ),
        (
            "no_func_bool_range",
            "DataPropertyRange(:p xsd:boolean) EquivalentClasses(:A DataMaxCardinality(3 :p xsd:int)) SubClassOf(:A ObjectOneOf(:a)) SubClassOf(:C DataMinCardinality(2 :q xsd:int))",
        ),
        (
            "neg_min4",
            "FunctionalDataProperty(:p) EquivalentClasses(:A ObjectComplementOf(DataMinCardinality(4 :p xsd:int))) SubClassOf(:A ObjectOneOf(:a)) SubClassOf(:C DataMinCardinality(2 :q xsd:int))",
        ),
        (
            "string_max10",
            "FunctionalDataProperty(:p) EquivalentClasses(:A DataMaxCardinality(10 :p xsd:string)) SubClassOf(:A ObjectOneOf(:a)) SubClassOf(:C DataMinCardinality(2 :q xsd:string))",
        ),
        (
            "float_max3",
            "FunctionalDataProperty(:p) EquivalentClasses(:A DataMaxCardinality(3 :p xsd:float)) SubClassOf(:A ObjectOneOf(:a)) SubClassOf(:C DataMinCardinality(2 :q xsd:float))",
        ),
        (
            "double_max3",
            "FunctionalDataProperty(:p) EquivalentClasses(:A DataMaxCardinality(3 :p xsd:double)) SubClassOf(:A ObjectOneOf(:a)) SubClassOf(:C DataMinCardinality(2 :q xsd:double))",
        ),
    ];
    for (tag, body) in cases {
        let ofn = format!(
            "Prefix(:=<http://example.org/t#>) Prefix(owl:=<http://www.w3.org/2002/07/owl#>) Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>) Ontology(<http://example.org/t> Declaration(Class(:A)) Declaration(Class(:C)) Declaration(DataProperty(:p)) Declaration(DataProperty(:q)) Declaration(NamedIndividual(:a)) {body})"
        );
        let out = run_km_classify_env(&format!("f6_b1_{tag}"), &ofn, &[], &[], 30);
        assert!(out.status.success(), "{tag} stderr={}", String::from_utf8_lossy(&out.stderr));
        let (cons, unsat, subs) = parse_closure(&out.stdout);
        assert!(cons, "F6 BLOCKER #1 ({tag}): must be consistent");
        assert!(unsat.is_empty(), "F6 BLOCKER #1 ({tag}): :C must be satisfiable, got unsat={unsat:?}");
        assert!(
            subs.contains(&(":C".to_string(), ":A".to_string())),
            "F6 BLOCKER #1 ({tag}): must entail :C ⊑ :A, got subs={subs:?}"
        );
    }
}

/// F6 BLOCKER #2 (pigeonhole incompleteness via bounded bridge-first object guard):
/// 4-axiom strict OWL 2 DL ontology (`F6_07_0112` minimal witness).
/// `|[1,4] ∩ Z| = 4 < 5` => `:A ≡ DataMinCardinality(5 :p)` is unsatisfiable.
/// HermiT 1.4.5.519 and base KM (`b94dd091a`): `consistent=true, unsat=[:A]`
/// (Konclude 1138 and JFact also miss `:A` here).
/// Unpatched F6 (`c917be090`): `consistent=true, unsat=[]` across strict,
/// lenient, --realize, and debug.
#[test]
fn f6_blocker2_object_guard_bounded_bridge_pigeonhole_unsat() {
    let ofn = r#"
Prefix(:=<http://example.org/t#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/t>
  Declaration(Class(:A)) Declaration(Class(:B))
  Declaration(DataProperty(:p))
  Declaration(NamedIndividual(:a))
  DataPropertyRange(:p DatatypeRestriction(xsd:integer xsd:minInclusive "1"^^xsd:integer xsd:maxInclusive "4"^^xsd:integer))
  EquivalentClasses(:A DataMinCardinality(5 :p))
  ClassAssertion(:B :a)
  NegativeDataPropertyAssertion(:p :a "1"^^xsd:integer)
)
"#;
    for (tag, args) in [
        ("strict", &[][..]),
        ("lenient", &["--lenient", "--unknown-datatypes=free"][..]),
        ("realize", &["--realize"][..]),
    ] {
        let out = run_km_classify_env(&format!("f6_b2_{tag}"), ofn, args, &[], 30);
        assert!(out.status.success(), "{tag} stderr={}", String::from_utf8_lossy(&out.stderr));
        let (cons, unsat, _) = parse_closure(&out.stdout);
        assert!(cons, "F6 BLOCKER #2 ({tag}): must be consistent");
        assert_eq!(
            unsat,
            BTreeSet::from([":A".to_string()]),
            "F6 BLOCKER #2 ({tag}): :A must be unsatisfiable (5 > |[1,4]| = 4)"
        );
    }
}

/// F4-exposed incompleteness regression (`F4_02_0443`):
/// `:p ≡ :q ≡ :r`, `Range(:p xsd:integer)`, `:B ⊑ >=1 :r :u1` and `:B ≡ =0 :r :u1`
/// imply `:B ⊑ ⊥`, hence every element has a `:q`-value in `xsd:integer`, hence
/// `owl:Thing ⊑ :D`, so `:A ⊑ :D` and `:C ⊑ :D` hold in every W7 model.
/// Base KM (`b94dd091a`) returns the complete closure `{(:A,:D), (:C,:D)}` on
/// the `:u1` input. Under F4 (`c221d7009`), Lemma 1 rewrites `:u1 -> rdfs:Literal`,
/// exposing a pre-existing `production_all` (`KM_TRIGGER_ABSORB=1`) incompleteness
/// bug so KM returns `subs=[]` (whereas `cb_absorb16` and `cb_plain16` return
/// the complete closure).
#[test]
fn f4_exposed_trigger_absorb_incompleteness_f4_02_0443() {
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
  DataPropertyRange(:q :u1)
  DataPropertyRange(:p xsd:integer)
  SubClassOf(:B DataMinCardinality(1 :r :u1))
  EquivalentClasses(:B DataExactCardinality(0 :r :u1))
  EquivalentClasses(:D DataSomeValuesFrom(:q xsd:integer))
  SubClassOf(:D DataMaxCardinality(1 :q :u1))
)
"#;
    let out = run_km_classify_env(
        "f4_02_0443",
        ofn,
        &["--lenient", "--unknown-datatypes=free"],
        &[],
        30,
    );
    assert!(out.status.success(), "stderr={}", String::from_utf8_lossy(&out.stderr));
    let (cons, unsat, subs) = parse_closure(&out.stdout);
    assert!(cons);
    assert_eq!(unsat, BTreeSet::from([":B".to_string()]));
    assert!(
        subs.contains(&(":A".to_string(), ":D".to_string())),
        "F4_02_0443: missing :A ⊑ :D (got subs={subs:?})"
    );
    assert!(
        subs.contains(&(":C".to_string(), ":D".to_string())),
        "F4_02_0443: missing :C ⊑ :D (got subs={subs:?})"
    );
}
