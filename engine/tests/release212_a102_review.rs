//! Independent adversarial review tests for release 2.1.2 (agent a102)
//! reviewing `7ebc75187..a1fa18d89` (agent a94: IEEE-754 monotone threshold
//! encoding and linear `DifferentIndividuals` seeding / ABox cache indexing).
//!
//! Covers every corner case in the review brief and kills all 25 non-equivalent
//! mutants across `ieee_thresholds.rs`, `datatypes.rs`, `literal_profiles.rs`,
//! and `konclude_ht/bridge.rs`.

use std::collections::{BTreeSet, HashMap, HashSet};
use std::process::{Command, Output, Stdio};
use std::time::{Duration, Instant};

use kobayashi_marust::frontend::ofn_to_clauses;
use kobayashi_marust::frontend::syntax::{Concept as SourceConcept, Role as SourceRole};
use kobayashi_marust::konclude_ht::bridge::{bridge_tinput, datatype_bridge_route_exact};
use kobayashi_marust::konclude_ht::completion::context::CalculationAlgorithmContextBase;
use kobayashi_marust::konclude_ht::model::{concept::Concept as HtConcept, op};
use kobayashi_marust::orchestrate::cb_to_ht::{
    attach_data_roles, convert as cb_convert, install_nominal_abox, HAtom, HtClause, TInput,
};

static ENV_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());

fn with_env<R>(vars: &[(&str, &str)], f: impl FnOnce() -> R) -> R {
    let _guard = ENV_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let prev: Vec<(&str, Option<std::ffi::OsString>)> = vars
        .iter()
        .map(|&(k, _)| (k, std::env::var_os(k)))
        .collect();
    for &(k, v) in vars {
        std::env::set_var(k, v);
    }
    let out = f();
    for (k, v) in prev {
        match v {
            Some(old) => std::env::set_var(k, old),
            None => std::env::remove_var(k),
        }
    }
    out
}

fn build_bridge_input(ofn: &str, extra_env: &[(&str, &str)]) -> TInput {
    let mut vars: Vec<(&str, &str)> = vec![("KM_TRIGGER_ABSORB", "1")];
    vars.extend_from_slice(extra_env);
    with_env(&vars, || {
        let res = ofn_to_clauses(ofn).expect("ofn_to_clauses");
        let named: HashSet<String> = res.named.iter().cloned().collect();
        let mut tin = cb_convert(
            &res.clauses,
            Some(&res.rbox),
            &named,
            &res.cardinalities,
            &res.definers,
            &res.source_axioms,
            false,
            &[],
            false,
        );
        assert!(
            install_nominal_abox(&mut tin, &res.nominal_abox),
            "install_nominal_abox failed"
        );
        attach_data_roles(&mut tin, &res.data_roles);
        tin
    })
}

const OWL_THING_NAMES: &[&str] = &["http://www.w3.org/2002/07/owl#Thing", "owl:Thing"];
const OWL_NOTHING_NAMES: &[&str] = &["http://www.w3.org/2002/07/owl#Nothing", "owl:Nothing"];

const HDR: &str = "\
Prefix(:=<http://example.org/a102#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a102/test>
  Declaration(Class(:A))
  Declaration(Class(:B))
  Declaration(Class(:C))
  Declaration(Class(:D))
  Declaration(Class(:E))
  Declaration(Class(:F))
  Declaration(DataProperty(:p))
  Declaration(DataProperty(:q))
  Declaration(DataProperty(:p3))
  Declaration(ObjectProperty(:r))
  Declaration(ObjectProperty(:s))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  Declaration(NamedIndividual(:c))
  Declaration(NamedIndividual(:d))
";

fn wrap(body: &str) -> String {
    format!("{HDR}{body}\n)\n")
}

fn is_top_or_bot(s: &str) -> bool {
    OWL_THING_NAMES.contains(&s) || OWL_NOTHING_NAMES.contains(&s)
}

fn short_name(iri: &str) -> String {
    let s = iri.trim().trim_start_matches('<').trim_end_matches('>');
    if let Some(rest) = s.strip_prefix("http://example.org/a102#") {
        format!(":{rest}")
    } else {
        s.to_string()
    }
}

fn run_km(name: &str, ofn: &str, extra_args: &[&str], extra_env: &[(&str, &str)]) -> Output {
    let dir = std::env::temp_dir().join(format!("km-rel212-a102-{}", std::process::id()));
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
    let lines_or_ext = extra_args
        .iter()
        .any(|a| *a == "--lines" || *a == "--realize" || *a == "--values" || *a == "--different" || *a == "--data-properties");
    if !lines_or_ext {
        cmd.env("KM_JSON_GRAPH_EDGES", "1");
    }
    for &(k, v) in extra_env {
        cmd.env(k, v);
    }

    let mut child = cmd.spawn().expect("spawn km classify");
    let deadline = Instant::now() + Duration::from_secs(45);
    loop {
        match child.try_wait().expect("poll km classify") {
            Some(_) => break,
            None if Instant::now() >= deadline => {
                let _ = child.kill();
                let _ = child.wait();
                panic!("km classify on `{name}` exceeded 45s");
            }
            None => std::thread::sleep(Duration::from_millis(20)),
        }
    }
    child.wait_with_output().expect("collect km output")
}

fn parse_ans(out: &Output, label: &str) -> (bool, BTreeSet<String>, BTreeSet<(String, String)>) {
    assert!(
        out.status.success(),
        "{label} failed ({:?}):\nstdout: {}\nstderr: {}",
        out.status,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let raw = String::from_utf8_lossy(&out.stdout);
    assert!(
        !raw.contains("urn:km:internal:") && !raw.contains("__dt__"),
        "{label} leaked internal IRI:\n{raw}"
    );
    let v: serde_json::Value =
        serde_json::from_slice(&out.stdout).expect("parse km classify json");
    let cons = v["consistent"].as_bool().expect("consistent bool");
    let unsat: BTreeSet<String> = v["unsatisfiable"]
        .as_array()
        .map(|arr| {
            arr.iter()
                .filter_map(|x| x.as_str())
                .filter(|s| !is_top_or_bot(s))
                .map(short_name)
                .collect()
        })
        .unwrap_or_default();
    let mut adj: HashMap<String, HashSet<String>> = HashMap::new();
    if let Some(arr) = v["subsumptions"].as_array() {
        for pair in arr {
            if let Some(p) = pair.as_array() {
                if p.len() == 2 {
                    if let (Some(a), Some(b)) = (p[0].as_str(), p[1].as_str()) {
                        if !is_top_or_bot(a) && !is_top_or_bot(b) && a != b {
                            adj.entry(short_name(a))
                                .or_default()
                                .insert(short_name(b));
                        }
                    }
                }
            }
        }
    }
    let mut subs = BTreeSet::new();
    for src in adj.keys() {
        if unsat.contains(src) {
            continue;
        }
        let mut seen = HashSet::new();
        let mut stack: Vec<String> = adj.get(src).into_iter().flatten().cloned().collect();
        while let Some(cur) = stack.pop() {
            if cur == *src || !seen.insert(cur.clone()) {
                continue;
            }
            subs.insert((src.clone(), cur.clone()));
            if let Some(next) = adj.get(&cur) {
                for n in next {
                    if !seen.contains(n) {
                        stack.push(n.clone());
                    }
                }
            }
        }
    }
    (cons, unsat, subs)
}

fn check_routes(
    name: &str,
    ofn: &str,
    routes: &[(&str, &[(&str, &str)])],
    check: impl Fn(&str, bool, &BTreeSet<String>, &BTreeSet<(String, String)>),
) {
    let mut reference = None;
    for &(tag, env) in routes {
        let lbl = format!("{name}_{tag}");
        let out = run_km(&lbl, ofn, &[], env);
        let ans = parse_ans(&out, &lbl);
        check(&lbl, ans.0, &ans.1, &ans.2);
        if let Some(ref prev) = reference {
            assert_eq!(prev, &ans, "{lbl} disagreed with earlier route");
        } else {
            reference = Some(ans);
        }
    }
}

const THREE_ROUTES: &[(&str, &[(&str, &str)])] = &[
    ("auto", &[]),
    ("ht_bridge", &[("KM_ROUTE", "ht_bridge")]),
    ("cb_plain1", &[("KM_ROUTE", "cb_plain1")]),
];

/// Kills M05 (downward sub-role closure of functional roles) and M06 (never fold
/// non-functional data existentials in `WidthPlan::rewrite_concept`).
#[test]
fn ieee_thresholds_functional_subrole_closure_and_non_functional_non_folding() {
    // Non-functional :p MUST allow an individual to hold values in BOTH [1,2] and [3,4].
    let non_func = wrap(
        r#"
  DataPropertyRange(:p xsd:float)
  SubClassOf(:A ObjectIntersectionOf(
    DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive "1.0"^^xsd:float xsd:maxInclusive "2.0"^^xsd:float))
    DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive "3.0"^^xsd:float xsd:maxInclusive "4.0"^^xsd:float))
  ))
  EquivalentClasses(:B DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive "1.0"^^xsd:float xsd:maxInclusive "2.0"^^xsd:float)))
"#,
    );
    check_routes("non_func_and", &non_func, THREE_ROUTES, |lbl, cons, unsat, subs| {
        assert!(cons, "{lbl}");
        assert!(!unsat.contains(":A"), "{lbl}: non-functional conjunction must stay SAT: {unsat:?}");
        assert!(subs.contains(&(":A".into(), ":B".into())), "{lbl}");
    });

    // SubDataPropertyOf(:p :q) + FunctionalDataProperty(:q) => :p is functional;
    // frontend folds `∃p.[1,2] ⊓ ∃p.[3,4]` directly into Bottom before threshold expansion.
    let sub_func = wrap(
        r#"
  SubDataPropertyOf(:p :q)
  FunctionalDataProperty(:q)
  SubClassOf(:A ObjectIntersectionOf(
    DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive "1.0"^^xsd:float xsd:maxInclusive "2.0"^^xsd:float))
    DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive "3.0"^^xsd:float xsd:maxInclusive "4.0"^^xsd:float))
  ))
  EquivalentClasses(:B DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive "1.0"^^xsd:float xsd:maxInclusive "2.0"^^xsd:float)))
  SubClassOf(:C DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive "3.0"^^xsd:float xsd:maxInclusive "4.0"^^xsd:float)))
"#,
    );
    check_routes("sub_func_fold", &sub_func, THREE_ROUTES, |lbl, cons, unsat, _| {
        assert!(cons && unsat.contains(":A") && !unsat.contains(":B") && !unsat.contains(":C"), "{lbl}: {unsat:?}");
    });
    let front = with_env(&[("KM_TRIGGER_ABSORB", "1")], || {
        ofn_to_clauses(&sub_func).expect("frontend for sub_func")
    });
    let a_rhs_is_bottom = front.source_axioms.iter().any(|ax| {
        matches!(
            (&ax.left, &ax.right),
            (SourceConcept::Name(lhs), SourceConcept::Bottom) if lhs == "A"
        )
    });
    assert!(
        a_rhs_is_bottom,
        "functional sub-role closure must fold `:A ⊑ ∃p.[1,2] ⊓ ∃p.[3,4]` into `:A ⊑ ⊥`; source_axioms={:?}",
        front.source_axioms
    );
}

/// Kills M15 (Float32 vs Float64 chain disjointness), M18 (IEEE chain vs non-IEEE
/// partition disjointness), M20 (transitive reachability over multi-hop Hasse chain),
/// and M21 (transitive disjoint ancestors in `DatatypeRelationIndex::separated`).
#[test]
fn ieee_thresholds_float_double_integer_decimal_string_disjoint_and_deep_chain() {
    let cross_partition = wrap(
        r#"
  FunctionalDataProperty(:p)
  SubClassOf(:A ObjectIntersectionOf(
    DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive "1.0"^^xsd:float xsd:maxInclusive "2.0"^^xsd:float))
    DataSomeValuesFrom(:p DatatypeRestriction(xsd:double xsd:minInclusive "1.0"^^xsd:double xsd:maxInclusive "2.0"^^xsd:double))
  ))
  SubClassOf(:B ObjectIntersectionOf(
    DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive "5.0"^^xsd:float xsd:maxInclusive "6.0"^^xsd:float))
    DataSomeValuesFrom(:p DatatypeRestriction(xsd:double xsd:minInclusive "5.0"^^xsd:double xsd:maxInclusive "6.0"^^xsd:double))
  ))
  SubClassOf(:C ObjectIntersectionOf(
    DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive "3.0"^^xsd:float xsd:maxInclusive "4.0"^^xsd:float))
    DataSomeValuesFrom(:p xsd:integer)
  ))
  SubClassOf(:D ObjectIntersectionOf(
    DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive "7.0"^^xsd:float xsd:maxInclusive "8.0"^^xsd:float))
    DataSomeValuesFrom(:p xsd:decimal)
  ))
  SubClassOf(:E ObjectIntersectionOf(
    DataSomeValuesFrom(:p DatatypeRestriction(xsd:double xsd:minInclusive "3.0"^^xsd:double xsd:maxInclusive "4.0"^^xsd:double))
    DataSomeValuesFrom(:p xsd:string)
  ))
  SubClassOf(:F ObjectIntersectionOf(
    DataSomeValuesFrom(:q DatatypeRestriction(xsd:float xsd:minInclusive "1.0"^^xsd:float xsd:maxInclusive "2.0"^^xsd:float))
    DataSomeValuesFrom(:q DatatypeRestriction(xsd:double xsd:minInclusive "1.0"^^xsd:double xsd:maxInclusive "2.0"^^xsd:double))
    DataSomeValuesFrom(:q xsd:integer)
  ))
"#,
    );
    check_routes("cross_part", &cross_partition, THREE_ROUTES, |lbl, cons, unsat, _| {
        assert!(cons, "{lbl}");
        for c in [":A", ":B", ":C", ":D", ":E"] {
            assert!(unsat.contains(c), "{lbl}: expected {c} UNSAT, got {unsat:?}");
        }
        assert!(!unsat.contains(":F"), "{lbl}: non-functional :F must be SAT: {unsat:?}");
    });
}

/// Kills M01, M02, M03, M08, M09, M10, M19: 1-ULP adjacent floats, empty open
/// intervals, subnormals, signed zero (`-0.0` vs `+0.0`), finite interval size
/// vs cardinalities, and `DisjointDataProperties` on 2-value gaps.
#[test]
fn ieee_thresholds_ulp_subnormals_signed_zero_cardinalities_and_disjoint_data_props() {
    let f1 = f32::from_bits(1.0f32.to_bits());
    let f1_next = f32::from_bits(1.0f32.to_bits() + 1);
    let f1_next2 = f32::from_bits(1.0f32.to_bits() + 2);
    let min_sub = f32::from_bits(1);
    let neg_min_sub = -min_sub;

    let ulp_and_subnormal = wrap(&format!(
        r#"
  DataPropertyRange(:p xsd:float)
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minExclusive "{f1}"^^xsd:float xsd:maxExclusive "{f1_next}"^^xsd:float)))
  SubClassOf(:B DataMinCardinality(3 :p DatatypeRestriction(xsd:float xsd:minInclusive "{f1}"^^xsd:float xsd:maxInclusive "{f1_next}"^^xsd:float)))
  SubClassOf(:C DataMinCardinality(2 :p DatatypeRestriction(xsd:float xsd:minInclusive "{f1}"^^xsd:float xsd:maxInclusive "{f1_next}"^^xsd:float)))
  SubClassOf(:D DataMinCardinality(4 :p DatatypeRestriction(xsd:float xsd:minInclusive "{f1}"^^xsd:float xsd:maxInclusive "{f1_next2}"^^xsd:float)))
  SubClassOf(:E DataMinCardinality(3 :p DatatypeRestriction(xsd:float xsd:minExclusive "{neg_min_sub:e}"^^xsd:float xsd:maxExclusive "{min_sub:e}"^^xsd:float)))
  SubClassOf(:F DataMinCardinality(2 :p DatatypeRestriction(xsd:float xsd:minExclusive "{neg_min_sub:e}"^^xsd:float xsd:maxExclusive "{min_sub:e}"^^xsd:float)))
"#
    ));
    check_routes("ulp_subnormal", &ulp_and_subnormal, THREE_ROUTES, |lbl, cons, unsat, _| {
        assert!(cons, "{lbl}");
        assert!(unsat.contains(":A"), "{lbl}: empty open 1-ULP interval must be UNSAT");
        assert!(unsat.contains(":B"), "{lbl}: >=3 on 2-value ULP interval must be UNSAT");
        assert!(!unsat.contains(":C"), "{lbl}: >=2 on 2-value ULP interval must be SAT");
        assert!(unsat.contains(":D"), "{lbl}: >=4 on 3-value ULP interval must be UNSAT");
        assert!(unsat.contains(":E"), "{lbl}: >=3 on (-min_sub, +min_sub)={{-0.0,+0.0}} must be UNSAT");
        assert!(!unsat.contains(":F"), "{lbl}: >=2 on {{-0.0,+0.0}} must be SAT");
    });

    // Signed zero: -0.0 and +0.0 are distinct values yet equal by XSD comparison.
    let signed_zero_func = wrap(
        r#"
  FunctionalDataProperty(:p)
  DataPropertyRange(:p xsd:float)
  SubClassOf(:A ObjectIntersectionOf(
    DataHasValue(:p "-0.0"^^xsd:float)
    DataHasValue(:p "0.0"^^xsd:float)
  ))
  SubClassOf(:B ObjectIntersectionOf(
    DataHasValue(:p "-0.0"^^xsd:float)
    DataAllValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive "0.0"^^xsd:float xsd:maxInclusive "1.0"^^xsd:float))
  ))
  SubClassOf(:C DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minExclusive "-0.0"^^xsd:float xsd:maxInclusive "0.0"^^xsd:float)))
  SubClassOf(:D DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive "2.0"^^xsd:float xsd:maxInclusive "3.0"^^xsd:float)))
"#,
    );
    check_routes("signed_zero_func", &signed_zero_func, THREE_ROUTES, |lbl, cons, unsat, _| {
        assert!(cons, "{lbl}");
        assert!(unsat.contains(":A"), "{lbl}: functional -0.0 & +0.0 must clash (distinct values)");
        assert!(!unsat.contains(":B"), "{lbl}: -0.0 must satisfy minInclusive 0.0");
        assert!(unsat.contains(":C"), "{lbl}: (minExclusive -0.0, maxInclusive 0.0) must be empty");
    });

    // DisjointDataProperties on 2-value and 3-value 1-ULP gaps with ZERO literals
    // in the gap: kills M10 (`reach = data_count_bound + 2` when `has_disjoint_data`,
    // required by `ht_bridge` since `disj_3gap` has `data_count_bound = 3`, `free = 3`,
    // unmutated `reach = 5 > 3` emits gap cover while mutated `reach = 3 <= 3` omits it).
    let disj_2gap = wrap(&format!(
        r#"
  DisjointDataProperties(:p :q)
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive "{f1}"^^xsd:float xsd:maxInclusive "{f1_next}"^^xsd:float)))
  SubClassOf(:B DataSomeValuesFrom(:q DatatypeRestriction(xsd:float xsd:minInclusive "{f1}"^^xsd:float xsd:maxInclusive "{f1_next}"^^xsd:float)))
  SubClassOf(:C DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive "5.0"^^xsd:float xsd:maxInclusive "6.0"^^xsd:float)))
"#
    ));
    check_routes("disj_2gap", &disj_2gap, THREE_ROUTES, |lbl, cons, unsat, _| {
        assert!(cons && unsat.is_empty(), "{lbl}: {unsat:?}");
    });

    let disj_3gap = wrap(&format!(
        r#"
  DisjointDataProperties(:p :q)
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive "{f1}"^^xsd:float xsd:maxInclusive "{f1_next2}"^^xsd:float)))
  SubClassOf(:B DataSomeValuesFrom(:q DatatypeRestriction(xsd:float xsd:minInclusive "{f1}"^^xsd:float xsd:maxInclusive "{f1_next2}"^^xsd:float)))
  SubClassOf(:C DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive "5.0"^^xsd:float xsd:maxInclusive "6.0"^^xsd:float)))
"#
    ));
    check_routes("disj_3gap", &disj_3gap, THREE_ROUTES, |lbl, cons, unsat, _| {
        assert!(cons && unsat.is_empty(), "{lbl}: {unsat:?}");
    });

    // Three mutually disjoint data properties on a 2-value gap => UNSAT!
    let disj_3_on_2gap = wrap(&format!(
        r#"
  DisjointDataProperties(:p :q :p3)
  SubClassOf(:A ObjectIntersectionOf(
    DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive "{f1}"^^xsd:float xsd:maxInclusive "{f1_next}"^^xsd:float))
    DataSomeValuesFrom(:q DatatypeRestriction(xsd:float xsd:minInclusive "{f1}"^^xsd:float xsd:maxInclusive "{f1_next}"^^xsd:float))
    DataSomeValuesFrom(:p3 DatatypeRestriction(xsd:float xsd:minInclusive "{f1}"^^xsd:float xsd:maxInclusive "{f1_next}"^^xsd:float))
  ))
  SubClassOf(:B DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive "5.0"^^xsd:float xsd:maxInclusive "6.0"^^xsd:float)))
"#
    ));
    check_routes("disj_3_on_2gap", &disj_3_on_2gap, THREE_ROUTES, |lbl, cons, unsat, _| {
        assert!(cons && unsat.contains(":A") && !unsat.contains(":B"), "{lbl}: {unsat:?}");
    });
}

/// Kills M04, M14, M16, M17, M25 (split global range upper negation), M26
/// (negative-range empty check in bridge): NaN / ±INF spec exactness, DataOneOf
/// mixed with facets, complements/unions/intersections, DatatypeDefinition,
/// DataPropertyRange, SubDataPropertyOf, and `--data-properties`.
#[test]
fn ieee_thresholds_nan_oneof_booleans_ranges_and_data_properties() {
    // NaN incomparable with bounding facets; minExclusive INF & maxExclusive -INF empty.
    let nan_inf = wrap(
        r#"
  DataPropertyRange(:p xsd:float)
  SubClassOf(:A ObjectIntersectionOf(
    DataHasValue(:p "NaN"^^xsd:float)
    DataAllValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive "-INF"^^xsd:float xsd:maxInclusive "INF"^^xsd:float))
  ))
  SubClassOf(:B DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minExclusive "INF"^^xsd:float)))
  SubClassOf(:C DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:maxExclusive "-INF"^^xsd:float)))
  SubClassOf(:D ObjectIntersectionOf(
    DataSomeValuesFrom(:p xsd:float)
    DataAllValuesFrom(:p DataComplementOf(DatatypeRestriction(xsd:float xsd:minInclusive "0.0"^^xsd:float)))
    DataAllValuesFrom(:p DataComplementOf(DatatypeRestriction(xsd:float xsd:maxExclusive "0.0"^^xsd:float)))
  ))
  SubClassOf(:E DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive "1.0"^^xsd:float xsd:maxInclusive "2.0"^^xsd:float)))
"#,
    );
    check_routes("nan_inf_spec", &nan_inf, THREE_ROUTES, |lbl, cons, unsat, _| {
        assert!(cons, "{lbl}");
        assert!(unsat.contains(":A") && unsat.contains(":B") && unsat.contains(":C"), "{lbl}: {unsat:?}");
        assert!(!unsat.contains(":D"), "{lbl}: NaN witnesses xsd:float \\ ([>=0] u [<0])");
    });

    // DataOneOf mixed with facets + DataUnionOf + DataComplementOf + DatatypeDefinition
    let oneof_bool = wrap(
        r#"
  Declaration(Datatype(:Low))
  Declaration(Datatype(:High))
  DatatypeDefinition(:Low DatatypeRestriction(xsd:float xsd:minInclusive "1.0"^^xsd:float xsd:maxInclusive "2.0"^^xsd:float))
  DatatypeDefinition(:High DatatypeRestriction(xsd:float xsd:minInclusive "4.0"^^xsd:float xsd:maxInclusive "5.0"^^xsd:float))
  FunctionalDataProperty(:p)
  SubClassOf(:A ObjectIntersectionOf(
    DataSomeValuesFrom(:p DataOneOf("1.5"^^xsd:float "NaN"^^xsd:float "5"^^xsd:integer))
    DataAllValuesFrom(:p DataUnionOf(:Low :High))
    ObjectComplementOf(DataHasValue(:p "1.5"^^xsd:float))
  ))
  SubClassOf(:B ObjectIntersectionOf(
    DataSomeValuesFrom(:p DataOneOf("1.5"^^xsd:float "4.5"^^xsd:float))
    DataAllValuesFrom(:p DataComplementOf(:Low))
    ObjectComplementOf(DataHasValue(:p "4.5"^^xsd:float))
  ))
  SubClassOf(:C ObjectIntersectionOf(
    DataSomeValuesFrom(:p DataOneOf("1.5"^^xsd:float "4.5"^^xsd:float))
    DataAllValuesFrom(:p DataComplementOf(:Low))
  ))
"#,
    );
    check_routes("oneof_bool", &oneof_bool, THREE_ROUTES, |lbl, cons, unsat, _| {
        assert!(cons && unsat.contains(":A") && unsat.contains(":B") && !unsat.contains(":C"), "{lbl}: {unsat:?}");
    });

    // Bounded DataPropertyRange + disjoint bounded DataPropertyRanges (kills M25 & M26)
    let bounded_dpr = wrap(
        r#"
  DataPropertyRange(:p DatatypeRestriction(xsd:float xsd:minInclusive "0.0"^^xsd:float xsd:maxInclusive "10.0"^^xsd:float))
  DataPropertyRange(:q DatatypeRestriction(xsd:float xsd:minInclusive "0.0"^^xsd:float xsd:maxInclusive "5.0"^^xsd:float))
  DataPropertyRange(:q DatatypeRestriction(xsd:float xsd:minInclusive "6.0"^^xsd:float xsd:maxInclusive "10.0"^^xsd:float))
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive "11.0"^^xsd:float xsd:maxInclusive "20.0"^^xsd:float)))
  SubClassOf(:B DataMinCardinality(1 :q))
  SubClassOf(:C DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive "2.0"^^xsd:float xsd:maxInclusive "4.0"^^xsd:float)))
"#,
    );
    check_routes("bounded_dpr", &bounded_dpr, THREE_ROUTES, |lbl, cons, unsat, _| {
        assert!(cons && unsat.contains(":A") && unsat.contains(":B") && !unsat.contains(":C"), "{lbl}: {unsat:?}");
    });

    // Kills M25 (`role_negative_ranges` branch in `empty_range` bridge gate check):
    // `:q` has comparable positive lower thresholds `T_{0.0}` and `T_{6.0}` (NOT
    // pairwise disjoint) plus negative upper threshold `T_{5.0+}` with `T_{6.0} ⊑ T_{5.0+}`.
    // An empty-range role constraint `q(x,y) -> ⊥` is admitted ONLY via the
    // `role_negative_ranges` subsumption check.
    let neg_empty_ofn = wrap(
        r#"
  DataPropertyRange(:q DatatypeRestriction(xsd:float xsd:minInclusive "0.0"^^xsd:float xsd:maxInclusive "5.0"^^xsd:float))
  DataPropertyRange(:q DatatypeRestriction(xsd:float xsd:minInclusive "6.0"^^xsd:float xsd:maxInclusive "10.0"^^xsd:float))
  SubClassOf(:A DataSomeValuesFrom(:q xsd:float))
"#,
    );
    let mut tin_neg_empty = build_bridge_input(&neg_empty_ofn, &[]);
    let q_role_id = tin_neg_empty
        .roles
        .iter()
        .position(|r| r == "q" || r.ends_with("#q"))
        .expect("expected data role :q in neg_empty_ofn");
    assert!(
        with_env(&[("KM_TRIGGER_ABSORB", "1")], || {
            datatype_bridge_route_exact(&tin_neg_empty, true)
        }),
        "neg_empty_ofn base TInput must be admitted before injecting empty-range clause"
    );
    tin_neg_empty.clauses.push(HtClause {
        body: vec![HAtom::Role {
            r: q_role_id,
            s: 0,
            t: 1,
        }],
        head: Vec::new(),
    });
    assert!(
        with_env(&[("KM_TRIGGER_ABSORB", "1")], || {
            datatype_bridge_route_exact(&tin_neg_empty, true)
        }),
        "empty-range constraint q(x,y) -> bottom with T_6.0 <= neg T_5.0+ must be admitted"
    );

    // `--data-properties` with negative global ranges & disjoint bounded float ranges
    let dp_disjoint = wrap(
        r#"
  DataPropertyRange(:p DatatypeRestriction(xsd:float xsd:minInclusive "1.0"^^xsd:float xsd:maxInclusive "2.0"^^xsd:float))
  DataPropertyRange(:q DatatypeRestriction(xsd:float xsd:minInclusive "1.0"^^xsd:float))
  SubClassOf(owl:Thing DataAllValuesFrom(:q DataComplementOf(DatatypeRestriction(xsd:float xsd:minInclusive "1.0"^^xsd:float xsd:maxInclusive "2.0"^^xsd:float))))
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive "1.0"^^xsd:float xsd:maxInclusive "2.0"^^xsd:float)))
  SubClassOf(:B DataSomeValuesFrom(:q DatatypeRestriction(xsd:float xsd:minInclusive "3.0"^^xsd:float xsd:maxInclusive "4.0"^^xsd:float)))
"#,
    );
    let out_dp = run_km("dp_disjoint", &dp_disjoint, &["--lines", "--data-properties"], &[]);
    assert!(out_dp.status.success(), "dp_disjoint failed: {}", String::from_utf8_lossy(&out_dp.stderr));
    let txt_dp = String::from_utf8_lossy(&out_dp.stdout);
    assert!(
        txt_dp.contains("DISJOINTDATAPROP\t:p\t:q") && txt_dp.contains("DISJOINTDATAPROP\t:q\t:p"),
        "expected DISJOINTDATAPROP :p :q, got:\n{txt_dp}"
    );
}

/// Kills M07 (SWRL rule width guard in `build_width_plan`) and M22 (ABox negative
/// datatype sensitivity in `body_sensitive_datatype_names`).
#[test]
fn ieee_thresholds_swrl_rule_width_guard_and_abox_negative_sensitivity() {
    // 1. SWRL rule mentioning an xsd:float facet range must keep float width un-rewritten
    // and entail `:a : :Target`.
    let swrl_float = r#"Prefix(:=<http://example.org/a102#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a102/swrl>
  Declaration(Class(:A))
  Declaration(Class(:B))
  Declaration(Class(:Target))
  Declaration(DataProperty(:p))
  Declaration(NamedIndividual(:a))
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive "1.0"^^xsd:float xsd:maxInclusive "2.0"^^xsd:float)))
  SubClassOf(:B DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive "3.0"^^xsd:float xsd:maxInclusive "4.0"^^xsd:float)))
  DLSafeRule(
    Body(ClassAtom(DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive "1.0"^^xsd:float xsd:maxInclusive "2.0"^^xsd:float)) Variable(:x)))
    Head(ClassAtom(:Target Variable(:x)))
  )
  DataPropertyAssertion(:p :a "1.5"^^xsd:float)
)
"#;
    let front = with_env(&[("KM_TRIGGER_ABSORB", "1"), ("KM_NO_HT_RULES", "1")], || {
        ofn_to_clauses(swrl_float).expect("frontend for swrl_float")
    });
    // When M07 is intact, `build_width_plan` declines Float32, so the source axiom
    // keeps the atomic bounded DatatypeRestriction instead of `And(T_a, Not(T_b))`.
    let rewritten_to_and = front.source_axioms.iter().any(|ax| {
        matches!(
            (&ax.left, &ax.right),
            (SourceConcept::Name(lhs), SourceConcept::Exists(_, filler))
                if lhs == "A" && matches!(filler.as_ref(), SourceConcept::And(_))
        )
    });
    assert!(
        !rewritten_to_and,
        "SWRL rule referencing xsd:float must suppress IEEE threshold rewriting for Float32"
    );
    let out = run_km("swrl_float_realize", swrl_float, &["--lines", "--realize"], &[]);
    assert!(out.status.success(), "swrl_float failed: {}", String::from_utf8_lossy(&out.stderr));
    let txt = String::from_utf8_lossy(&out.stdout);
    assert!(
        txt.contains("TYPE\t:a\t:Target"),
        "expected SWRL rule to entail TYPE :a :Target, got:\n{txt}"
    );

    // 2. ABox negative datatype sensitivity (kills M22):
    // Build a TInput with non-chain `[1.0, 1.0]` (single point, cover removed),
    // no functional/cardinality/disjoint data properties (`distinct == false`),
    // and an ABox assertion carrying `Exists(:p, And([1.0..1.0], Not(val("1.0"))))`.
    // Only `tin.nominal_abox.individuals` makes `val("1.0")` body-sensitive; with
    // M22 intact, `[1.0, 1.0]` has 0 free values and `datatype_bridge_route_exact`
    // MUST defer (return false).
    let abox_sens_ofn = wrap(
        r#"
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive "1.0"^^xsd:float xsd:maxInclusive "1.0"^^xsd:float)))
  DataPropertyAssertion(:p :a "1.0"^^xsd:float)
"#,
    );
    let mut tin = build_bridge_input(&abox_sens_ofn, &[("KM_DATA_ASSERTION_AS_CLASS", "1")]);
    let admitted = with_env(
        &[("KM_TRIGGER_ABSORB", "1"), ("KM_DATA_ASSERTION_AS_CLASS", "1")],
        || {
            let range_name = tin
                .concepts
                .iter()
                .find(|n| n.starts_with("__dt__c__DatatypeRestriction("))
                .cloned()
                .expect("expected point float range concept");
            let val_name = tin
                .concepts
                .iter()
                .find(|n| n.starts_with("__dt__val__"))
                .cloned()
                .expect("expected float literal concept");
            let range_id = tin.concepts.iter().position(|n| n == &range_name).unwrap();
            // Strip the exact cover `[1.0, 1.0] -> val("1.0")` so realizability depends on
            // whether `val("1.0")` is tracked as body-sensitive from `tin.nominal_abox`.
            tin.clauses.retain(|cl| {
                !(cl.body.len() == 1
                    && matches!(cl.body[0], HAtom::Concept { neg: false, c, .. } if c == range_id)
                    && cl.head.iter().all(|a| matches!(a, HAtom::Concept { neg: false, c, .. } if tin.concepts[*c].starts_with("__dt__val__"))))
            });
            assert!(!tin.nominal_abox.individuals.is_empty());
            let mut set_and = BTreeSet::new();
            set_and.insert(SourceConcept::Name(range_name));
            set_and.insert(SourceConcept::Not(Box::new(SourceConcept::Name(val_name))));
            tin.nominal_abox.individuals[0].assertions = vec![SourceConcept::Exists(
                SourceRole::Name("p".to_string()),
                Box::new(SourceConcept::And(set_and)),
            )];
            datatype_bridge_route_exact(&tin, true)
        },
    );
    assert!(
        !admitted,
        "ABox negative datatype occurrence must mark val(1.0) body-sensitive and defer uncovered point cell"
    );
}

/// Tests `linear_value_relation_clauses` (>128 distinct literals) combined with
/// monotone IEEE threshold chains, plus `--realize`, `--values`, and
/// `NegativeDataPropertyAssertion`.
#[test]
fn ieee_thresholds_over_128_literals_linear_value_relations_and_realize_values() {
    let mut body = String::from(
        "  FunctionalDataProperty(:p)\n  DataPropertyRange(:p xsd:float)\n\
         \x20 EquivalentClasses(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive \"10.0\"^^xsd:float xsd:maxInclusive \"20.0\"^^xsd:float)))\n\
         \x20 EquivalentClasses(:B DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive \"50.0\"^^xsd:float xsd:maxInclusive \"60.0\"^^xsd:float)))\n\
         \x20 EquivalentClasses(:C DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive \"100.0\"^^xsd:float xsd:maxInclusive \"110.0\"^^xsd:float)))\n\
         \x20 SubClassOf(:D ObjectIntersectionOf(:A :B))\n\
         \x20 SubClassOf(:A ObjectHasValue(:r :a))\n",
    );
    for i in 1..=140 {
        body.push_str(&format!(
            "  Declaration(NamedIndividual(:ind{i}))\n  DataPropertyAssertion(:p :ind{i} \"{i}.0\"^^xsd:float)\n"
        ));
    }
    body.push_str("  NegativeDataPropertyAssertion(:p :ind15 \"99.0\"^^xsd:float)\n");
    let ofn = wrap(&body);
    let out = run_km("ieee_140_lits", &ofn, &["--lines", "--realize", "--values"], &[]);
    assert!(out.status.success(), "ieee_140_lits failed: {}", String::from_utf8_lossy(&out.stderr));
    let txt = String::from_utf8_lossy(&out.stdout);
    assert!(txt.contains("CONSISTENT 1"), "{txt}");
    assert!(txt.contains("UNSAT\t:D"), "{txt}");
    assert!(txt.contains("TYPE\t:ind15\t:A"), "{txt}");
    assert!(!txt.contains("TYPE\t:ind15\t:B"), "{txt}");
    assert!(txt.contains("TYPE\t:ind55\t:B"), "{txt}");
    assert!(txt.contains("TYPE\t:ind105\t:C"), "{txt}");
    assert!(txt.contains("VALUE\t:r\t:ind15\t:a"), "{txt}");
}

/// Kills M23 (symmetric `DifferentIndividuals` seeding in both directions) and
/// M24 (`model_assertions` sync for >16-assertion cliques), and tests all
/// `DifferentIndividuals` corners: `SameIndividual` clash, repeated individuals,
/// overlapping cliques, functional/at-most/HasKey nominal merges, separate binary
/// axioms, anonymous individuals, and axiom-order invariance.
#[test]
fn different_individuals_symmetry_large_clique_sync_merges_and_order_invariance() {
    // 1. Direct symmetry check via `bridge_tinput` (kills M23).
    // Include one TBox axiom so source_mode activates native nominal seeding.
    let pair_ofn = wrap("  SubClassOf(:A :B)\n  DifferentIndividuals(:a :b)\n");
    let tin_pair = build_bridge_input(&pair_ofn, &[]);
    let mut negated_counts: Vec<usize> = with_env(&[("KM_TRIGGER_ABSORB", "1")], || {
        let mut ctx = CalculationAlgorithmContextBase::new();
        let top = {
            let mut c = HtConcept::new();
            c.set_concept_tag(1);
            c.set_operator_code(op::CCTOP);
            ctx.ontology_arenas_mut().alloc_concept(c)
        };
        ctx.processing_data_box_mut().ontology_top_concept = top;
        let _bridged = bridge_tinput(&mut ctx, &tin_pair);
        ctx.ontology_arenas()
            .individual_iter()
            .map(|ind| {
                ind.get_assertion_concept_linker()
                    .iter()
                    .filter(|a| a.negated)
                    .count()
            })
            .collect()
    });
    negated_counts.sort_unstable();
    assert_eq!(
        negated_counts,
        vec![1, 1],
        "DifferentIndividuals(:a :b) must seed negated nominal linkers on BOTH individuals"
    );

    // 2. >16-way DifferentIndividuals clique with an absorbed nominal trigger GCI
    // whose disjunctive head (`:B ⊔ :C`) requires completion replay of
    // `NominalSeed::assertions` (kills M24: `full_absorption_trigger` attaches a
    // fresh `CCIMPLTRIG` to `:i0`'s model assertion linker AFTER `seed.assertions`
    // is built; skipping the >16 sync drops that trigger from completion replay).
    let mut clique25_hdr = String::from(
        "Prefix(:=<http://example.org/a102#>)\n\
         Ontology(<http://example.org/a102/clique25>\n\
         Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C))\n\
         Declaration(Class(:Target)) Declaration(Class(:Probe))\n",
    );
    let mut inds = Vec::new();
    for i in 0..25 {
        clique25_hdr.push_str(&format!("Declaration(NamedIndividual(:i{i}))\n"));
        inds.push(format!(":i{i}"));
    }
    clique25_hdr.push_str(&format!("DifferentIndividuals({})\n", inds.join(" ")));
    clique25_hdr.push_str(
        "SubClassOf(ObjectOneOf(:i0) ObjectUnionOf(:B :C))\n\
         SubClassOf(:B :Target)\n\
         SubClassOf(:C :Target)\n\
         SubClassOf(:A :B)\n",
    );
    let clique25_probe = format!(
        "{clique25_hdr}SubClassOf(:Probe ObjectIntersectionOf(ObjectOneOf(:i0) ObjectComplementOf(:Target)))\n)\n"
    );
    check_routes(
        "clique25_nominal_trigger_probe",
        &clique25_probe,
        &[("auto", &[]), ("ht_bridge", &[("KM_ROUTE", "ht_bridge")])],
        |lbl, cons, unsat, _| {
            assert!(
                cons && unsat.contains(":Probe"),
                "{lbl}: absorbed nominal trigger on >16-seed clique must survive model_assertions sync: {unsat:?}"
            );
        },
    );
    let clique25_unsat = format!(
        "{clique25_hdr}ClassAssertion(ObjectComplementOf(:Target) :i0)\n)\n"
    );
    check_routes(
        "clique25_nominal_trigger_unsat",
        &clique25_unsat,
        &[("auto", &[]), ("ht_bridge", &[("KM_ROUTE", "ht_bridge")])],
        |lbl, cons, _, _| {
            assert!(
                !cons,
                "{lbl}: absorbed nominal trigger on >16-seed clique with neg :Target must be inconsistent"
            );
        },
    );

    // 3. SameIndividual + DifferentIndividuals clash, repeated individual in one
    // axiom (OWL 2 set semantics), functional/at-most/HasKey merges, binary pairs,
    // anonymous individuals, and axiom-order shuffling.
    let same_diff_clash = wrap("  SubClassOf(:A :B)\n  DifferentIndividuals(:a :b :c)\n  SameIndividual(:a :d)\n  SameIndividual(:d :c)\n");
    check_routes("same_diff_clash", &same_diff_clash, &[("auto", &[]), ("ht_bridge", &[("KM_ROUTE", "ht_bridge")])], |lbl, cons, _, _| {
        assert!(!cons, "{lbl} must be inconsistent");
    });

    // OWL 2 §9.6.2 set semantics: DifferentIndividuals(:a :a :b) means a != b (consistent).
    let repeated_set = wrap("  DifferentIndividuals(:a :a :b)\n  SubClassOf(:A ObjectIntersectionOf(ObjectOneOf(:a) ObjectOneOf(:b)))\n");
    check_routes("repeated_set", &repeated_set, &[("auto", &[]), ("ht_bridge", &[("KM_ROUTE", "ht_bridge")])], |lbl, cons, unsat, _| {
        assert!(cons && unsat.contains(":A"), "{lbl}: {unsat:?}");
    });

    // FunctionalObjectProperty + ObjectMaxCardinality(1) merging distinct individuals -> clash.
    let func_merge_clash = wrap(
        r#"
  SubClassOf(:A :B)
  FunctionalObjectProperty(:r)
  DifferentIndividuals(:a :b)
  ObjectPropertyAssertion(:r :c :a)
  ObjectPropertyAssertion(:r :c :b)
"#,
    );
    check_routes("func_merge_clash", &func_merge_clash, &[("auto", &[]), ("ht_bridge", &[("KM_ROUTE", "ht_bridge")])], |lbl, cons, _, _| {
        assert!(!cons, "{lbl} must be inconsistent");
    });

    let atmost_merge_clash = wrap(
        r#"
  SubClassOf(:A :B)
  DifferentIndividuals(:a :b)
  ClassAssertion(ObjectMaxCardinality(1 :r) :c)
  ObjectPropertyAssertion(:r :c :a)
  ObjectPropertyAssertion(:r :c :b)
"#,
    );
    check_routes("atmost_merge_clash", &atmost_merge_clash, &[("auto", &[]), ("ht_bridge", &[("KM_ROUTE", "ht_bridge")])], |lbl, cons, _, _| {
        assert!(!cons, "{lbl} must be inconsistent");
    });

    // HasKey merging two DifferentIndividuals -> clash.
    let haskey_merge_clash = wrap(
        r#"
  HasKey(:A (:r) ())
  DifferentIndividuals(:a :b)
  ClassAssertion(:A :a)
  ClassAssertion(:A :b)
  ObjectPropertyAssertion(:r :a :c)
  ObjectPropertyAssertion(:r :b :c)
"#,
    );
    let out_hk = run_km("haskey_merge_clash", &haskey_merge_clash, &[], &[]);
    let (cons_hk, _, _) = parse_ans(&out_hk, "haskey_merge_clash");
    assert!(!cons_hk, "HasKey merging DifferentIndividuals must be inconsistent");

    // Overlapping cliques + separate binary axioms + anonymous individuals + order shuffle.
    let axioms_fwd = [
        "DifferentIndividuals(:a :b :c)",
        "DifferentIndividuals(:b :c :d)",
        "DifferentIndividuals(:a :d)",
        "SubClassOf(:A ObjectOneOf(:a :b))",
        "SubClassOf(:B ObjectComplementOf(ObjectOneOf(:a)))",
        "SubClassOf(:C ObjectIntersectionOf(:A :B ObjectComplementOf(ObjectOneOf(:b))))",
        "ObjectPropertyAssertion(:r :a _:anon1)",
        "ClassAssertion(:D _:anon1)",
        "EquivalentClasses(:E ObjectSomeValuesFrom(:r :D))",
    ];
    let fwd_ofn = wrap(&format!("  {}\n", axioms_fwd.join("\n  ")));
    let mut axioms_rev = axioms_fwd;
    axioms_rev.reverse();
    let rev_ofn = wrap(&format!("  {}\n", axioms_rev.join("\n  ")));
    let out_fwd = run_km("order_fwd", &fwd_ofn, &["--lines", "--realize", "--different"], &[]);
    let out_rev = run_km("order_rev", &rev_ofn, &["--lines", "--realize", "--different"], &[]);
    assert!(out_fwd.status.success() && out_rev.status.success());
    let mut lines_fwd: Vec<&str> = std::str::from_utf8(&out_fwd.stdout).unwrap().lines().collect();
    let mut lines_rev: Vec<&str> = std::str::from_utf8(&out_rev.stdout).unwrap().lines().collect();
    lines_fwd.sort_unstable();
    lines_rev.sort_unstable();
    assert_eq!(lines_fwd, lines_rev, "shuffled axiom order must yield identical realize+different output");
    assert!(lines_fwd.iter().any(|l| *l == "UNSAT\t:C"), "{lines_fwd:?}");
    assert!(lines_fwd.iter().any(|l| *l == "TYPE\t:a\t:E"), "{lines_fwd:?}");
    assert!(lines_fwd.iter().any(|l| *l == "DIFFERENT\t:a\t:d"), "{lines_fwd:?}");
}
