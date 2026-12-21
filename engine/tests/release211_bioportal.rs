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
    run_km_classify_env(name, ofn, extra_args, &[], timeout_secs)
}

fn run_km_classify_env(
    name: &str,
    ofn: &str,
    extra_args: &[&str],
    extra_env: &[(&str, &str)],
    timeout_secs: u64,
) -> Output {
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

/// Strict OWL 2 DL witnesses for the blank-data-node soundness bug still
/// present on released `v2.1.1` (`df7788951` and `km-2.1.1c-pgo`) without F6:
/// `exact_atomic_datatype_bridge_fragment` previously skipped datatype-bearing
/// axioms in its blank-data-node guard, so `EquivalentClasses(:A ...)` whose
/// RHS holds vacuously on a blank data node (`DataMaxCardinality(2 :p xsd:int)`,
/// `DataMaxCardinality(5 :p xsd:string)`, `DataAllValuesFrom(:p xsd:int)`)
/// combined with `SubClassOf(:A ObjectOneOf(:a))` and a non-isolated data
/// property `:q` produced false inconsistency (`consistent=false`) or an
/// unsound unsatisfiable class `:C`.
#[test]
fn bridge_blank_data_node_datatype_equiv_soundness_witness() {
    let incons_cases = [
        (
            "max2_int",
            "FunctionalDataProperty(:p) EquivalentClasses(:A DataMaxCardinality(2 :p xsd:int)) SubClassOf(:A ObjectOneOf(:a)) SubClassOf(:C DataMinCardinality(2 :q xsd:int)) ClassAssertion(:C :a)",
        ),
        (
            "str5",
            "FunctionalDataProperty(:p) EquivalentClasses(:A DataMaxCardinality(5 :p xsd:string)) SubClassOf(:A ObjectOneOf(:a)) SubClassOf(:C DataMinCardinality(2 :q xsd:string)) ClassAssertion(:C :a)",
        ),
        (
            "forall_int",
            "DataPropertyRange(:p xsd:int) EquivalentClasses(:A DataAllValuesFrom(:p xsd:int)) SubClassOf(:A ObjectOneOf(:a)) SubClassOf(:C DataMinCardinality(2 :q xsd:int)) ClassAssertion(:C :a)",
        ),
    ];
    for (tag, body) in incons_cases {
        let ofn = format!(
            "Prefix(:=<http://example.org/b1#>) Prefix(owl:=<http://www.w3.org/2002/07/owl#>) Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>) Ontology(<http://example.org/b1> Declaration(Class(:A)) Declaration(Class(:C)) Declaration(DataProperty(:p)) Declaration(DataProperty(:q)) Declaration(DataProperty(:q2)) Declaration(NamedIndividual(:a)) SubDataPropertyOf(:q :q2) {body})"
        );
        let out = run_km_classify(&format!("b1_v211_{tag}"), &ofn, &[], 30);
        assert!(
            out.status.success(),
            "{tag}: expected rc=0, stderr={}",
            String::from_utf8_lossy(&out.stderr)
        );
        let (consistent, unsat, closure) = parse_closure(&out.stdout);
        assert!(consistent, "{tag}: satisfiable strict OWL 2 DL ontology wrongly reported inconsistent");
        assert!(unsat.is_empty(), "{tag}: unexpected unsat {unsat:?}");
        assert!(
            closure.contains(&(":A".to_string(), ":C".to_string()))
                && closure.contains(&(":C".to_string(), ":A".to_string())),
            "{tag}: expected :A === :C, got {closure:?}"
        );
    }

    let unsat_c_ofn = r#"
Prefix(:=<http://example.org/b1#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/b1>
  Declaration(Class(:A)) Declaration(Class(:C))
  Declaration(DataProperty(:p)) Declaration(DataProperty(:q)) Declaration(DataProperty(:q2))
  Declaration(NamedIndividual(:a))
  SubDataPropertyOf(:q :q2)
  FunctionalDataProperty(:p)
  EquivalentClasses(:A DataMaxCardinality(2 :p xsd:int))
  SubClassOf(:A ObjectOneOf(:a))
  SubClassOf(:C DataMinCardinality(2 :q xsd:int))
)
"#;
    let out = run_km_classify("b1_v211_max2_unsatC", unsat_c_ofn, &[], 30);
    assert!(
        out.status.success(),
        "max2_unsatC: expected rc=0, stderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
    let (consistent, unsat, closure) = parse_closure(&out.stdout);
    assert!(consistent, "max2_unsatC: must be consistent");
    assert!(unsat.is_empty(), "max2_unsatC: :C must be satisfiable, got {unsat:?}");
    assert!(
        closure.contains(&(":C".to_string(), ":A".to_string())),
        "max2_unsatC: expected :C <= :A, got {closure:?}"
    );
}

/// Strict OWL 2 DL regression witnesses from the full `tin.clauses` data-node
/// audit (F18 rework):
/// - atomic `ObjectPropertyDomain` / `ObjectPropertyRange` (carried in
///   `tin.role_domains` / `tin.role_ranges`, not `tin.source_axioms`) on a
///   reflexive role or a super-role via `SubObjectPropertyOf`,
///   `InverseObjectProperties`, or `ObjectPropertyChain`;
/// - complex datatype subclass LHS combining `ObjectHasSelf` on a reflexive
///   role with `DataMaxCardinality`;
/// - isolated universal-role hub probe filler leak (`EquivalentClasses(:F
///   DataMaxCardinality(0 :p xsd:int))` + `EquivalentClasses(:P
///   ObjectSomeValuesFrom(owl:topObjectProperty :F))`);
/// - positive reflexive + nominal + datatype ontology with no nominal clash
///   stays admissible on `KM_ROUTE=ht_bridge`.
#[test]
fn bridge_data_node_clause_audit_reflexive_rbox_and_hub_soundness() {
    let exact_consistent_cases = [
        (
            "refl_atomic_domain_nom",
            "Declaration(Class(:C)) Declaration(Class(:D)) Declaration(ObjectProperty(:r)) \
             Declaration(DataProperty(:q)) Declaration(DataProperty(:q2)) Declaration(NamedIndividual(:a)) \
             SubDataPropertyOf(:q :q2) ReflexiveObjectProperty(:r) \
             ObjectPropertyDomain(:r :D) SubClassOf(:D ObjectOneOf(:a)) \
             SubClassOf(:C DataMinCardinality(2 :q xsd:int)) ClassAssertion(:C :a)",
        ),
        (
            "refl_atomic_range_nom",
            "Declaration(Class(:C)) Declaration(Class(:D)) Declaration(ObjectProperty(:r)) \
             Declaration(DataProperty(:q)) Declaration(DataProperty(:q2)) Declaration(NamedIndividual(:a)) \
             SubDataPropertyOf(:q :q2) ReflexiveObjectProperty(:r) \
             ObjectPropertyRange(:r :D) SubClassOf(:D ObjectOneOf(:a)) \
             SubClassOf(:C DataMinCardinality(2 :q xsd:int)) ClassAssertion(:C :a)",
        ),
        (
            "refl_subprop_domain_nom",
            "Declaration(Class(:C)) Declaration(Class(:D)) \
             Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s)) \
             Declaration(DataProperty(:q)) Declaration(DataProperty(:q2)) Declaration(NamedIndividual(:a)) \
             SubDataPropertyOf(:q :q2) ReflexiveObjectProperty(:r) SubObjectPropertyOf(:r :s) \
             ObjectPropertyDomain(:s :D) SubClassOf(:D ObjectOneOf(:a)) \
             SubClassOf(:C DataMinCardinality(2 :q xsd:int)) ClassAssertion(:C :a)",
        ),
        (
            "refl_invprop_domain_nom",
            "Declaration(Class(:C)) Declaration(Class(:D)) \
             Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s)) \
             Declaration(DataProperty(:q)) Declaration(DataProperty(:q2)) Declaration(NamedIndividual(:a)) \
             SubDataPropertyOf(:q :q2) ReflexiveObjectProperty(:r) InverseObjectProperties(:r :s) \
             ObjectPropertyDomain(:s :D) SubClassOf(:D ObjectOneOf(:a)) \
             SubClassOf(:C DataMinCardinality(2 :q xsd:int)) ClassAssertion(:C :a)",
        ),
        (
            "refl_chain_domain_nom",
            "Declaration(Class(:C)) Declaration(Class(:D)) \
             Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s)) \
             Declaration(DataProperty(:q)) Declaration(DataProperty(:q2)) Declaration(NamedIndividual(:a)) \
             SubDataPropertyOf(:q :q2) ReflexiveObjectProperty(:r) \
             SubObjectPropertyOf(ObjectPropertyChain(:r :r) :s) \
             ObjectPropertyDomain(:s :D) SubClassOf(:D ObjectOneOf(:a)) \
             SubClassOf(:C DataMinCardinality(2 :q xsd:int)) ClassAssertion(:C :a)",
        ),
        (
            "refl_complex_dt_lhs_nom",
            "Declaration(Class(:C)) Declaration(ObjectProperty(:r)) \
             Declaration(DataProperty(:p)) Declaration(DataProperty(:q)) Declaration(DataProperty(:q2)) \
             Declaration(NamedIndividual(:a)) \
             SubDataPropertyOf(:q :q2) ReflexiveObjectProperty(:r) FunctionalDataProperty(:p) \
             SubClassOf(ObjectIntersectionOf(ObjectHasSelf(:r) DataMaxCardinality(2 :p xsd:int)) ObjectOneOf(:a)) \
             SubClassOf(:C DataMinCardinality(2 :q xsd:int)) ClassAssertion(:C :a)",
        ),
        (
            "hub_filler_dt_leak_incons",
            "Declaration(Class(:C)) Declaration(Class(:F)) Declaration(Class(:P)) \
             Declaration(DataProperty(:p)) Declaration(DataProperty(:q)) Declaration(DataProperty(:q2)) \
             Declaration(NamedIndividual(:a)) \
             SubDataPropertyOf(:q :q2) \
             EquivalentClasses(:F DataMaxCardinality(0 :p xsd:int)) \
             EquivalentClasses(:P ObjectSomeValuesFrom(owl:topObjectProperty :F)) \
             SubClassOf(:C DataMinCardinality(2 :q xsd:int)) \
             ClassAssertion(:C :a) ClassAssertion(ObjectComplementOf(:P) :a)",
        ),
    ];
    for (tag, body) in exact_consistent_cases {
        let ofn = format!(
            "Prefix(:=<http://example.org/aud#>) \
             Prefix(owl:=<http://www.w3.org/2002/07/owl#>) \
             Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>) \
             Ontology(<http://example.org/aud> {body})"
        );
        let out = run_km_classify(&format!("audit_{tag}"), &ofn, &[], 30);
        assert!(
            out.status.success(),
            "{tag}: expected rc=0, stderr={}",
            String::from_utf8_lossy(&out.stderr)
        );
        let (consistent, unsat, _) = parse_closure(&out.stdout);
        assert!(consistent, "{tag}: satisfiable strict OWL 2 DL ontology wrongly reported inconsistent");
        if tag == "hub_filler_dt_leak_incons" {
            // `not :P(:a)` with `:P == exists(owl:topObjectProperty, :F)` entails
            // `:F == owl:Nothing` and `:P == owl:Nothing`, while the ontology
            // remains consistent (`:C` is still satisfiable at `:a`).
            let expected: std::collections::BTreeSet<String> =
                [":F".to_string(), ":P".to_string()].into_iter().collect();
            assert_eq!(unsat, expected, "{tag}: unexpected unsat set");
        } else {
            assert!(unsat.is_empty(), "{tag}: unexpected unsat {unsat:?}");
        }
    }

    // Universal-role hub filler leak without ClassAssertion(not :P, :a):
    // :C <= :P MUST NOT be entailed (countermodel: Delta_I={a}, p^I={(a,1)}, F^I=empty, P^I=empty).
    let hub_sub_ofn = r#"
Prefix(:=<http://example.org/aud#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/aud>
  Declaration(Class(:C)) Declaration(Class(:F)) Declaration(Class(:P))
  Declaration(DataProperty(:p)) Declaration(DataProperty(:q)) Declaration(DataProperty(:q2))
  Declaration(NamedIndividual(:a))
  SubDataPropertyOf(:q :q2)
  EquivalentClasses(:F DataMaxCardinality(0 :p xsd:int))
  EquivalentClasses(:P ObjectSomeValuesFrom(owl:topObjectProperty :F))
  SubClassOf(:C DataMinCardinality(2 :q xsd:int))
  ClassAssertion(:C :a)
)
"#;
    let out = run_km_classify("audit_hub_filler_no_sub", hub_sub_ofn, &[], 30);
    assert!(out.status.success(), "stderr={}", String::from_utf8_lossy(&out.stderr));
    let (consistent, unsat, closure) = parse_closure(&out.stdout);
    assert!(consistent);
    assert!(unsat.is_empty(), "unexpected unsat {unsat:?}");
    assert!(
        !closure.contains(&(":C".to_string(), ":P".to_string())),
        "unsound :C <= :P inferred via data-node universal-role hub filler leak; closure={closure:?}"
    );

    // Positive reflexive + nominal + datatype ontology (ARCONTOLOGY shape, no
    // nominal clash on data nodes) stays admissible directly on `KM_ROUTE=ht_bridge`.
    let refl_ok_ofn = r#"
Prefix(:=<http://example.org/audok#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/audok>
  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C))
  Declaration(ObjectProperty(:hasPart))
  Declaration(DataProperty(:q)) Declaration(DataProperty(:q2))
  Declaration(NamedIndividual(:a))
  SubDataPropertyOf(:q :q2)
  ReflexiveObjectProperty(:hasPart)
  SubClassOf(:A ObjectAllValuesFrom(:hasPart :B))
  SubClassOf(:C DataMinCardinality(2 :q xsd:int))
  ClassAssertion(:C :a)
)
"#;
    let out = run_km_classify_env(
        "audit_refl_ok_bridge",
        refl_ok_ofn,
        &[],
        &[("KM_ROUTE", "ht_bridge")],
        30,
    );
    assert!(
        out.status.success(),
        "safe reflexive+nominal+datatype ontology should stay admissible on ht_bridge; stderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
    let (consistent, unsat, closure) = parse_closure(&out.stdout);
    assert!(consistent);
    assert!(unsat.is_empty(), "unexpected unsat {unsat:?}");
    assert!(
        closure.contains(&(":A".to_string(), ":B".to_string())),
        "expected :A <= :B via ReflexiveObjectProperty(:hasPart) + :A <= forall(:hasPart, :B); got {closure:?}"
    );

    // ORE `ore_ont_10517` shape: 300 unrelated SubClassOf axioms placed BEFORE
    // a reflexive sub-property whose super-property has a disjunctive domain.
    // `violated_df_only` search must find the witness in ~10 steps instead of
    // exhausting the 256-step budget on the 300 unrelated axioms.
    let mut decls = Vec::new();
    let mut axs = Vec::new();
    decls.push("Declaration(Class(:URoot))".to_string());
    for i in 0..300 {
        decls.push(format!("Declaration(Class(:U{i}))"));
        axs.push(format!("SubClassOf(:U{i} :URoot)"));
    }
    for d in ["D0", "D1", "D2", "Super", "Feature", "C"] {
        decls.push(format!("Declaration(Class(:{d}))"));
    }
    axs.push("SubObjectPropertyOf(:r :s)".to_string());
    axs.push("ReflexiveObjectProperty(:r)".to_string());
    axs.push("ObjectPropertyRange(:r :Feature)".to_string());
    axs.push("ObjectPropertyDomain(:s ObjectUnionOf(:D0 :D1 :D2))".to_string());
    axs.push("SubClassOf(:D2 :Super)".to_string());
    axs.push("SubDataPropertyOf(:q :q2)".to_string());
    axs.push("SubClassOf(:C DataMinCardinality(2 :q xsd:int))".to_string());
    axs.push("ClassAssertion(:C :a)".to_string());
    let ore10517_ofn = format!(
        "Prefix(:=<http://example.org/ore10517#>)\n\
         Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n\
         Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n\
         Ontology(<http://example.org/ore10517>\n\
           Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s))\n\
           Declaration(DataProperty(:q)) Declaration(DataProperty(:q2))\n\
           Declaration(NamedIndividual(:a))\n  {}\n  {}\n)\n",
        decls.join("\n  "),
        axs.join("\n  ")
    );
    let out = run_km_classify_env(
        "audit_ore10517_shape_bridge",
        &ore10517_ofn,
        &[],
        &[("KM_ROUTE", "ht_bridge")],
        30,
    );
    assert!(
        out.status.success(),
        "ore_ont_10517 shape (400 unrelated axioms + reflexive disjunctive domain) must stay on ht_bridge; stderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
    let (consistent, unsat, _) = parse_closure(&out.stdout);
    assert!(consistent);
    assert!(unsat.is_empty(), "unexpected unsat {unsat:?}");
}



