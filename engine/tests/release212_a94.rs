//! Regression tests for release 2.1.2 (agent a94):
//! 1. Monotone threshold encoding for IEEE-754 (`xsd:float`, `xsd:double`) facet
//!    intervals and its exact `O(m)` bridge chain certificate (ONSTR family).
//! 2. Linear-time `DifferentIndividuals` seeding and ABox representative cache
//!    indexing in `konclude_ht::bridge` (large distinct nominal sets).

use std::collections::{BTreeSet, HashMap, HashSet};
use std::process::{Command, Output, Stdio};
use std::time::{Duration, Instant};

const OWL_THING_NAMES: &[&str] = &["http://www.w3.org/2002/07/owl#Thing", "owl:Thing"];
const OWL_NOTHING_NAMES: &[&str] = &["http://www.w3.org/2002/07/owl#Nothing", "owl:Nothing"];

const HDR: &str = "\
Prefix(:=<http://example.org/a94#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a94/test>
  Declaration(Class(:A))
  Declaration(Class(:B))
  Declaration(Class(:C))
  Declaration(Class(:D))
  Declaration(Class(:E))
  Declaration(DataProperty(:p))
  Declaration(DataProperty(:q))
  Declaration(ObjectProperty(:r))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
";

fn wrap(body: &str) -> String {
    format!("{HDR}{body}\n)\n")
}

fn is_top_or_bot(s: &str) -> bool {
    OWL_THING_NAMES.contains(&s) || OWL_NOTHING_NAMES.contains(&s)
}

fn short_name(iri: &str) -> String {
    let s = iri.trim().trim_start_matches('<').trim_end_matches('>');
    if let Some(rest) = s.strip_prefix("http://example.org/a94#") {
        format!(":{rest}")
    } else {
        s.to_string()
    }
}

fn run_km(name: &str, ofn: &str, extra_args: &[&str], extra_env: &[(&str, &str)]) -> Output {
    let dir = std::env::temp_dir().join(format!("km-rel212-a94-{}", std::process::id()));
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
    if !extra_args.contains(&"--realize") {
        cmd.env("KM_JSON_GRAPH_EDGES", "1");
    }
    for &(k, v) in extra_env {
        cmd.env(k, v);
    }

    let mut child = cmd.spawn().expect("spawn km classify");
    let deadline = Instant::now() + Duration::from_secs(30);
    loop {
        match child.try_wait().expect("poll km classify") {
            Some(_) => break,
            None if Instant::now() >= deadline => {
                let _ = child.kill();
                let _ = child.wait();
                panic!("km classify on `{name}` exceeded 30s");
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

fn check_auto_and_bridge(
    name: &str,
    ofn: &str,
    check: impl Fn(&str, bool, &BTreeSet<String>, &BTreeSet<(String, String)>),
) {
    for (tag, env) in [
        ("auto", &[][..]),
        ("ht_bridge", &[("KM_ROUTE", "ht_bridge")][..]),
    ] {
        let lbl = format!("{name}_{tag}");
        let out = run_km(&lbl, ofn, &[], env);
        let (cons, unsat, subs) = parse_ans(&out, &lbl);
        check(&lbl, cons, &unsat, &subs);
    }
}

#[test]
fn ieee_thresholds_overlapping_and_point_intersections_exact() {
    // Partition covering [1,5] ≡ [1,3] ∪ [2,4] ∪ [3,5]
    let ofn_cover = wrap(
        r#"
  FunctionalDataProperty(:p)
  DataPropertyRange(:p xsd:float)
  EquivalentClasses(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive "1.0"^^xsd:float xsd:maxInclusive "5.0"^^xsd:float)))
  EquivalentClasses(:B ObjectUnionOf(
    DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive "1.0"^^xsd:float xsd:maxInclusive "3.0"^^xsd:float))
    DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive "2.0"^^xsd:float xsd:maxInclusive "4.0"^^xsd:float))
    DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive "3.0"^^xsd:float xsd:maxInclusive "5.0"^^xsd:float))
  ))
  SubClassOf(:C ObjectIntersectionOf(:A ObjectComplementOf(:B)))
  SubClassOf(:D ObjectIntersectionOf(:B ObjectComplementOf(:A)))
"#,
    );
    check_auto_and_bridge("ieee_cover", &ofn_cover, |lbl, cons, unsat, subs| {
        assert!(cons, "{lbl}");
        assert!(unsat.contains(":C") && unsat.contains(":D"), "{lbl}: {unsat:?}");
        assert!(subs.contains(&(":A".into(), ":B".into())) && subs.contains(&(":B".into(), ":A".into())), "{lbl}");
    });

    // Point intersection [1,2] ∩ [2,3] = {2}: cardinality >= 2 without literal "2.0" in input!
    let ofn_point_card = wrap(
        r#"
  DataPropertyRange(:p xsd:float)
  SubClassOf(:A ObjectIntersectionOf(
    DataMinCardinality(2 :p DatatypeRestriction(xsd:float xsd:minInclusive "1.0"^^xsd:float xsd:maxInclusive "2.0"^^xsd:float))
    DataAllValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive "2.0"^^xsd:float xsd:maxInclusive "3.0"^^xsd:float))
  ))
  SubClassOf(:B ObjectIntersectionOf(
    DataMinCardinality(1 :p DatatypeRestriction(xsd:float xsd:minInclusive "1.0"^^xsd:float xsd:maxInclusive "2.0"^^xsd:float))
    DataAllValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive "2.0"^^xsd:float xsd:maxInclusive "3.0"^^xsd:float))
  ))
"#,
    );
    check_auto_and_bridge("ieee_point_card", &ofn_point_card, |lbl, cons, unsat, _| {
        assert!(cons && unsat.contains(":A") && !unsat.contains(":B"), "{lbl}: {unsat:?}");
    });

    // DisjointDataProperties on point intersection [1,2] ∩ [2,3] = {2}
    let ofn_disj_pt = wrap(
        r#"
  DisjointDataProperties(:p :q)
  FunctionalDataProperty(:p)
  FunctionalDataProperty(:q)
  DataPropertyRange(:p xsd:float)
  DataPropertyRange(:q xsd:float)
  SubClassOf(:A ObjectIntersectionOf(
    DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive "1.0"^^xsd:float xsd:maxInclusive "2.0"^^xsd:float))
    DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive "2.0"^^xsd:float xsd:maxInclusive "3.0"^^xsd:float))
    DataSomeValuesFrom(:q DatatypeRestriction(xsd:float xsd:minInclusive "1.0"^^xsd:float xsd:maxInclusive "2.0"^^xsd:float))
    DataSomeValuesFrom(:q DatatypeRestriction(xsd:float xsd:minInclusive "2.0"^^xsd:float xsd:maxInclusive "3.0"^^xsd:float))
  ))
  SubClassOf(:B ObjectIntersectionOf(
    DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive "1.0"^^xsd:float xsd:maxInclusive "2.0"^^xsd:float))
    DataSomeValuesFrom(:q DatatypeRestriction(xsd:float xsd:minInclusive "2.0"^^xsd:float xsd:maxInclusive "3.0"^^xsd:float))
  ))
"#,
    );
    check_auto_and_bridge("ieee_disj_pt", &ofn_disj_pt, |lbl, cons, unsat, _| {
        assert!(cons && unsat.contains(":A") && !unsat.contains(":B"), "{lbl}: {unsat:?}");
    });
}

#[test]
fn ieee_thresholds_signed_zero_nan_inf_and_ulp_exact() {
    // Signed zero [-1,0] ∩ [0,1] = {-0.0, +0.0} (size 2)
    let ofn_zero = wrap(
        r#"
  DataPropertyRange(:p xsd:double)
  SubClassOf(:A ObjectIntersectionOf(
    DataMinCardinality(3 :p DatatypeRestriction(xsd:double xsd:minInclusive "-1.0"^^xsd:double xsd:maxInclusive "0.0"^^xsd:double))
    DataAllValuesFrom(:p DatatypeRestriction(xsd:double xsd:minInclusive "0.0"^^xsd:double xsd:maxInclusive "1.0"^^xsd:double))
  ))
  SubClassOf(:B ObjectIntersectionOf(
    DataMinCardinality(2 :p DatatypeRestriction(xsd:double xsd:minInclusive "-1.0"^^xsd:double xsd:maxInclusive "0.0"^^xsd:double))
    DataAllValuesFrom(:p DatatypeRestriction(xsd:double xsd:minInclusive "0.0"^^xsd:double xsd:maxInclusive "1.0"^^xsd:double))
  ))
  SubClassOf(:C ObjectIntersectionOf(
    DataSomeValuesFrom(:p DatatypeRestriction(xsd:double xsd:minInclusive "-1.0"^^xsd:double xsd:maxInclusive "0.0"^^xsd:double))
    DataAllValuesFrom(:p DatatypeRestriction(xsd:double xsd:minInclusive "0.0"^^xsd:double xsd:maxInclusive "1.0"^^xsd:double))
    ObjectComplementOf(DataHasValue(:p "0.0"^^xsd:double))
    ObjectComplementOf(DataHasValue(:p "-0.0"^^xsd:double))
  ))
  SubClassOf(:D ObjectIntersectionOf(
    DataSomeValuesFrom(:p DatatypeRestriction(xsd:double xsd:minInclusive "-1.0"^^xsd:double xsd:maxInclusive "0.0"^^xsd:double))
    DataAllValuesFrom(:p DatatypeRestriction(xsd:double xsd:minInclusive "0.0"^^xsd:double xsd:maxInclusive "1.0"^^xsd:double))
    ObjectComplementOf(DataHasValue(:p "0.0"^^xsd:double))
  ))
"#,
    );
    check_auto_and_bridge("ieee_signed_zero", &ofn_zero, |lbl, cons, unsat, _| {
        assert!(
            cons && unsat.contains(":A") && !unsat.contains(":B") && unsat.contains(":C") && !unsat.contains(":D"),
            "{lbl}: {unsat:?}"
        );
    });

    // NaN and ±INF alongside multiple float intervals
    let ofn_nan = wrap(
        r#"
  DataPropertyRange(:p xsd:float)
  SubClassOf(:A ObjectIntersectionOf(
    DataMinCardinality(2 :p xsd:float)
    DataAllValuesFrom(:p DataComplementOf(DatatypeRestriction(xsd:float xsd:minInclusive "0.0"^^xsd:float)))
    DataAllValuesFrom(:p DataComplementOf(DatatypeRestriction(xsd:float xsd:maxExclusive "0.0"^^xsd:float)))
  ))
  SubClassOf(:B ObjectIntersectionOf(
    DataMinCardinality(1 :p xsd:float)
    DataAllValuesFrom(:p DataComplementOf(DatatypeRestriction(xsd:float xsd:minInclusive "0.0"^^xsd:float)))
    DataAllValuesFrom(:p DataComplementOf(DatatypeRestriction(xsd:float xsd:maxExclusive "0.0"^^xsd:float)))
  ))
  SubClassOf(:C ObjectIntersectionOf(
    DataSomeValuesFrom(:p xsd:float)
    DataAllValuesFrom(:p DataComplementOf(DatatypeRestriction(xsd:float xsd:minInclusive "0.0"^^xsd:float)))
    DataAllValuesFrom(:p DataComplementOf(DatatypeRestriction(xsd:float xsd:maxExclusive "0.0"^^xsd:float)))
    ObjectComplementOf(DataHasValue(:p "NaN"^^xsd:float))
  ))
  SubClassOf(:D DataMinCardinality(2 :p DatatypeRestriction(xsd:float xsd:minInclusive "INF"^^xsd:float)))
  SubClassOf(:E ObjectIntersectionOf(
    DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:maxInclusive "-INF"^^xsd:float))
    ObjectComplementOf(DataHasValue(:p "-INF"^^xsd:float))
  ))
"#,
    );
    check_auto_and_bridge("ieee_nan_inf", &ofn_nan, |lbl, cons, unsat, _| {
        assert!(
            cons && unsat.contains(":A")
                && !unsat.contains(":B")
                && unsat.contains(":C")
                && unsat.contains(":D")
                && unsat.contains(":E"),
            "{lbl}: {unsat:?}"
        );
    });
}

#[test]
fn ieee_thresholds_onstr_pattern_ranges_abox_and_scale() {
    // ONSTR pattern: EquivalentClasses + ObjectUnionOf + ObjectHasValue + dual functional DataSomeValuesFrom
    let ofn_onstr = wrap(
        r#"
  FunctionalDataProperty(:p)
  FunctionalObjectProperty(:r)
  DataPropertyRange(:p xsd:float)
  DifferentIndividuals(:a :b)
  EquivalentClasses(:A ObjectUnionOf(
    ObjectIntersectionOf(
      ObjectHasValue(:r :a)
      DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive "10.0"^^xsd:float))
      DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:maxExclusive "20.0"^^xsd:float))
    )
    ObjectIntersectionOf(
      ObjectHasValue(:r :b)
      DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive "100.0"^^xsd:float))
      DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:maxExclusive "200.0"^^xsd:float))
    )
  ))
  EquivalentClasses(:B ObjectIntersectionOf(
    ObjectHasValue(:r :a)
    DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive "12.0"^^xsd:float xsd:maxInclusive "18.0"^^xsd:float))
  ))
  EquivalentClasses(:C ObjectIntersectionOf(
    ObjectHasValue(:r :a)
    DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive "15.0"^^xsd:float xsd:maxInclusive "25.0"^^xsd:float))
  ))
  SubClassOf(:D ObjectIntersectionOf(
    ObjectHasValue(:r :a)
    DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive "20.0"^^xsd:float))
    DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:maxExclusive "10.0"^^xsd:float))
  ))
  SubClassOf(:E ObjectIntersectionOf(:B ObjectComplementOf(:A)))
"#,
    );
    check_auto_and_bridge("ieee_onstr", &ofn_onstr, |lbl, cons, unsat, subs| {
        assert!(cons, "{lbl}");
        assert!(unsat.contains(":D") && unsat.contains(":E"), "{lbl}: {unsat:?}");
        assert!(!unsat.contains(":A") && !unsat.contains(":B") && !unsat.contains(":C"), "{lbl}: {unsat:?}");
        assert!(subs.contains(&(":B".into(), ":A".into())), "{lbl}");
        assert!(!subs.contains(&(":C".into(), ":A".into())), "{lbl}");
    });

    // Bounded and disjoint DataPropertyRange on xsd:float
    let ofn_dpr = wrap(
        r#"
  FunctionalDataProperty(:p)
  DataPropertyRange(:p DatatypeRestriction(xsd:float xsd:minInclusive "0.0"^^xsd:float xsd:maxInclusive "10.0"^^xsd:float))
  DataPropertyRange(:q DatatypeRestriction(xsd:float xsd:minInclusive "0.0"^^xsd:float xsd:maxInclusive "5.0"^^xsd:float))
  DataPropertyRange(:q DatatypeRestriction(xsd:float xsd:minInclusive "6.0"^^xsd:float xsd:maxInclusive "10.0"^^xsd:float))
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive "11.0"^^xsd:float xsd:maxInclusive "20.0"^^xsd:float)))
  SubClassOf(:B DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive "5.0"^^xsd:float xsd:maxInclusive "15.0"^^xsd:float)))
  SubClassOf(:C DataSomeValuesFrom(:q xsd:float))
  EquivalentClasses(:D DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive "0.0"^^xsd:float xsd:maxInclusive "20.0"^^xsd:float)))
  SubClassOf(:E DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive "2.0"^^xsd:float xsd:maxInclusive "4.0"^^xsd:float)))
"#,
    );
    check_auto_and_bridge("ieee_dpr", &ofn_dpr, |lbl, cons, unsat, subs| {
        assert!(cons && unsat.contains(":A") && unsat.contains(":C"), "{lbl}: {unsat:?}");
        assert!(!unsat.contains(":B") && !unsat.contains(":D") && !unsat.contains(":E"), "{lbl}: {unsat:?}");
        assert!(subs.contains(&(":B".into(), ":D".into())) && subs.contains(&(":E".into(), ":D".into())), "{lbl}");
    });

    // ABox consistency + realization with DataPropertyAssertion + float intervals
    let ofn_abox_ok = wrap(
        r#"
  FunctionalDataProperty(:p)
  DataPropertyRange(:p xsd:float)
  DataPropertyAssertion(:p :a "1.5"^^xsd:float)
  ClassAssertion(DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive "1.0"^^xsd:float xsd:maxInclusive "2.0"^^xsd:float)) :a)
  EquivalentClasses(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive "1.0"^^xsd:float xsd:maxInclusive "3.0"^^xsd:float)))
  EquivalentClasses(:B DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive "2.0"^^xsd:float xsd:maxInclusive "4.0"^^xsd:float)))
  SubClassOf(:C ObjectOneOf(:a))
"#,
    );
    check_auto_and_bridge("ieee_abox_ok", &ofn_abox_ok, |lbl, cons, unsat, subs| {
        assert!(cons && unsat.is_empty(), "{lbl}: cons={cons} unsat={unsat:?}");
        assert!(subs.contains(&(":C".into(), ":A".into())), "{lbl}");
        assert!(!subs.contains(&(":C".into(), ":B".into())), "{lbl}");
    });
    let ofn_abox_bad = wrap(
        r#"
  FunctionalDataProperty(:p)
  DataPropertyRange(:p xsd:float)
  DataPropertyAssertion(:p :a "2.5"^^xsd:float)
  ClassAssertion(DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive "1.0"^^xsd:float xsd:maxInclusive "2.0"^^xsd:float)) :a)
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive "0.0"^^xsd:float xsd:maxInclusive "5.0"^^xsd:float)))
"#,
    );
    check_auto_and_bridge("ieee_abox_bad", &ofn_abox_bad, |lbl, cons, _, _| {
        assert!(!cons, "{lbl} must be inconsistent");
    });

    // Scale: 300 overlapping float intervals (would exceed MAX_CELLS=512 under cell encoding)
    let mut scale = String::from(
        "Prefix(:=<http://example.org/a94#>)\n\
         Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n\
         Ontology(<http://example.org/a94/scale>\n\
         Declaration(DataProperty(:p))\n\
         FunctionalDataProperty(:p)\n\
         DataPropertyRange(:p xsd:float)\n\
         Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:D))\n",
    );
    for i in 1..=300 {
        scale.push_str(&format!("Declaration(Class(:C{i}))\n"));
        scale.push_str(&format!(
            "EquivalentClasses(:C{i} DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive \"{i}.0\"^^xsd:float xsd:maxInclusive \"{}.0\"^^xsd:float)))\n",
            i + 2
        ));
    }
    scale.push_str(
        "SubClassOf(:A ObjectIntersectionOf(:C1 :C5))\n\
         SubClassOf(:B ObjectIntersectionOf(:C1 :C2))\n\
         SubClassOf(:D ObjectIntersectionOf(:C1 :C3 ObjectComplementOf(DataHasValue(:p \"3.0\"^^xsd:float))))\n)\n",
    );
    check_auto_and_bridge("ieee_scale_300", &scale, |lbl, cons, unsat, _| {
        assert!(
            cons && unsat.contains(":A") && !unsat.contains(":B") && unsat.contains(":D"),
            "{lbl}: {unsat:?}"
        );
    });
}

#[test]
fn large_different_individuals_scales_linearly() {
    let mut ofn = String::from(
        "Prefix(:=<http://example.org/a94#>)\n\
         Ontology(<http://example.org/a94/diff200>\n\
         Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C))\n",
    );
    let mut inds = Vec::new();
    for i in 0..200 {
        ofn.push_str(&format!("Declaration(NamedIndividual(:i{i}))\n"));
        inds.push(format!(":i{i}"));
    }
    ofn.push_str(&format!("DifferentIndividuals({})\n", inds.join(" ")));
    ofn.push_str(
        "SubClassOf(:A ObjectOneOf(:i0))\n\
         SubClassOf(:B ObjectOneOf(:i1))\n\
         SubClassOf(:C ObjectIntersectionOf(:A :B))\n)\n",
    );
    check_auto_and_bridge("diff_200", &ofn, |lbl, cons, unsat, _| {
        assert!(cons && unsat.contains(":C") && !unsat.contains(":A") && !unsat.contains(":B"), "{lbl}: {unsat:?}");
    });
}

fn check_native_rules_and_auto(
    name: &str,
    ofn: &str,
    check: impl Fn(&str, bool, &BTreeSet<String>, &BTreeSet<(String, String)>),
) {
    for (tag, env) in [
        ("auto", &[][..]),
        ("native_t1", &[("KM_NATIVE_BRIDGE_RULES", "1"), ("KM_THREADS", "1")][..]),
        ("native_t4", &[("KM_NATIVE_BRIDGE_RULES", "1"), ("KM_THREADS", "4")][..]),
    ] {
        let lbl = format!("{name}_{tag}");
        let out = run_km(&lbl, ofn, &[], env);
        let (cons, unsat, subs) = parse_ans(&out, &lbl);
        check(&lbl, cons, &unsat, &subs);
    }
}

#[test]
fn native_rules_disjunctive_equality_and_non_una_diff_exact() {
    // 1. Disjunctive role edge -> rule chain -> class entailment across branches
    let ofn_disj = wrap(
        r#"
  Declaration(ObjectProperty(:s))
  Declaration(ObjectProperty(:t))
  EquivalentClasses(:A ObjectOneOf(:a))
  ClassAssertion(ObjectUnionOf(ObjectSomeValuesFrom(:r ObjectOneOf(:b)) ObjectSomeValuesFrom(:s ObjectOneOf(:b))) :a)
  DLSafeRule(Body(ObjectPropertyAtom(:r Variable(:x) Variable(:y))) Head(ObjectPropertyAtom(:t Variable(:x) Variable(:y))))
  DLSafeRule(Body(ObjectPropertyAtom(:s Variable(:x) Variable(:y))) Head(ObjectPropertyAtom(:t Variable(:x) Variable(:y))))
  DLSafeRule(Body(ObjectPropertyAtom(:t Variable(:x) Variable(:y))) Head(ClassAtom(:C Variable(:x))))
"#,
    );
    check_native_rules_and_auto("nr_disj_role_chain", &ofn_disj, |lbl, cons, unsat, subs| {
        assert!(cons && unsat.is_empty(), "{lbl}: unsat={unsat:?}");
        assert!(subs.contains(&(":A".into(), ":C".into())), "{lbl}: {subs:?}");
    });

    // 2. Dynamic FunctionalObjectProperty merge triggers joint rule + constant
    let ofn_func = wrap(
        r#"
  Declaration(NamedIndividual(:c))
  EquivalentClasses(:D ObjectOneOf(:a))
  EquivalentClasses(:E ObjectOneOf(:b))
  FunctionalObjectProperty(:r)
  ObjectPropertyAssertion(:r :c :a)
  ObjectPropertyAssertion(:r :c :b)
  ClassAssertion(:A :a)
  ClassAssertion(:B :b)
  DLSafeRule(Body(ClassAtom(:A Variable(:x)) ClassAtom(:B Variable(:x))) Head(ClassAtom(:C Variable(:x))))
"#,
    );
    check_native_rules_and_auto("nr_func_merge", &ofn_func, |lbl, cons, unsat, subs| {
        assert!(cons && unsat.is_empty(), "{lbl}: unsat={unsat:?}");
        assert!(subs.contains(&(":D".into(), ":E".into())) && subs.contains(&(":E".into(), ":D".into())), "{lbl}");
        assert!(subs.contains(&(":D".into(), ":C".into())) && subs.contains(&(":E".into(), ":C".into())), "{lbl}");
    });

    // 3a. Non-UNA DifferentIndividualsAtom when a=b is satisfiable -> MUST NOT fire
    let ofn_diff_eq = wrap(
        r#"
  EquivalentClasses(:D ObjectOneOf(:a))
  ClassAssertion(:A :a)
  ClassAssertion(:A :b)
  DLSafeRule(Body(ClassAtom(:A Variable(:x)) ClassAtom(:A Variable(:y)) DifferentIndividualsAtom(Variable(:x) Variable(:y))) Head(ClassAtom(:C Variable(:x))))
"#,
    );
    check_native_rules_and_auto("nr_diff_no_una", &ofn_diff_eq, |lbl, cons, unsat, subs| {
        assert!(cons && unsat.is_empty(), "{lbl}");
        assert!(!subs.contains(&(":D".into(), ":C".into())), "{lbl}: spurious UNA firing {subs:?}");
    });

    // 3b. Non-UNA DifferentIndividualsAtom forced by DisjointClasses (no explicit DifferentIndividuals) -> MUST fire
    let ofn_diff_disj = wrap(
        r#"
  EquivalentClasses(:D ObjectOneOf(:a))
  DisjointClasses(:A :B)
  ClassAssertion(:A :a)
  ClassAssertion(:B :b)
  DLSafeRule(Body(ClassAtom(:A Variable(:x)) ClassAtom(:B Variable(:y)) DifferentIndividualsAtom(Variable(:x) Variable(:y))) Head(ClassAtom(:C Variable(:x))))
"#,
    );
    check_native_rules_and_auto("nr_diff_implicit_disj", &ofn_diff_disj, |lbl, cons, unsat, subs| {
        assert!(cons && unsat.is_empty(), "{lbl}");
        assert!(subs.contains(&(":D".into(), ":C".into())), "{lbl}: missed implicit diff {subs:?}");
    });

    // 3c. DifferentIndividualsAtom in body + owl:Nothing head forces a=b when not disjoint
    let ofn_diff_bot = wrap(
        r#"
  EquivalentClasses(:D ObjectOneOf(:a))
  EquivalentClasses(:E ObjectOneOf(:b))
  ClassAssertion(:A :a)
  ClassAssertion(:B :b)
  DLSafeRule(Body(ClassAtom(:A Variable(:x)) ClassAtom(:B Variable(:y)) DifferentIndividualsAtom(Variable(:x) Variable(:y))) Head(ClassAtom(owl:Nothing Variable(:x))))
"#,
    );
    check_native_rules_and_auto("nr_diff_bot_forces_eq", &ofn_diff_bot, |lbl, cons, unsat, subs| {
        assert!(cons && unsat.is_empty(), "{lbl}");
        assert!(subs.contains(&(":D".into(), ":E".into())) && subs.contains(&(":E".into(), ":D".into())), "{lbl}: {subs:?}");
    });
}

#[test]
fn native_rules_role_head_irref_neg_disjoint_and_inverse_exact() {
    // Regression for rule-head-only role under IrreflexiveObjectProperty (`forced_nonempty_roles`)
    let ofn_irref = wrap(
        r#"
  IrreflexiveObjectProperty(:r)
  ClassAssertion(:A :a)
  DLSafeRule(Body(ClassAtom(:A Variable(:x))) Head(ObjectPropertyAtom(:r Variable(:x) Variable(:x))))
"#,
    );
    check_native_rules_and_auto("nr_irref_head", &ofn_irref, |lbl, cons, _, _| {
        assert!(!cons, "{lbl} must be inconsistent under IrreflexiveObjectProperty");
    });

    let ofn_neg = wrap(
        r#"
  NegativeObjectPropertyAssertion(:r :a :b)
  ClassAssertion(:A :a)
  ClassAssertion(:B :b)
  DLSafeRule(Body(ClassAtom(:A Variable(:x)) ClassAtom(:B Variable(:y))) Head(ObjectPropertyAtom(:r Variable(:x) Variable(:y))))
"#,
    );
    check_native_rules_and_auto("nr_neg_assert_head", &ofn_neg, |lbl, cons, _, _| {
        assert!(!cons, "{lbl} must be inconsistent under NegativeObjectPropertyAssertion");
    });

    let ofn_disj_r = wrap(
        r#"
  Declaration(ObjectProperty(:s))
  DisjointObjectProperties(:r :s)
  ObjectPropertyAssertion(:s :a :b)
  ClassAssertion(:A :a)
  ClassAssertion(:B :b)
  DLSafeRule(Body(ClassAtom(:A Variable(:x)) ClassAtom(:B Variable(:y))) Head(ObjectPropertyAtom(:r Variable(:x) Variable(:y))))
"#,
    );
    check_native_rules_and_auto("nr_disj_prop_head", &ofn_disj_r, |lbl, cons, _, _| {
        assert!(!cons, "{lbl} must be inconsistent under DisjointObjectProperties");
    });

    let ofn_inv_sub = wrap(
        r#"
  Declaration(ObjectProperty(:s))
  Declaration(ObjectProperty(:invr))
  EquivalentClasses(:D ObjectOneOf(:a))
  EquivalentClasses(:E ObjectOneOf(:b))
  SubObjectPropertyOf(:r :s)
  InverseObjectProperties(:s :invr)
  ClassAssertion(:A :a)
  ClassAssertion(:B :b)
  DLSafeRule(Body(ClassAtom(:A Variable(:x)) ClassAtom(:B Variable(:y))) Head(ObjectPropertyAtom(:r Variable(:x) Variable(:y))))
  DLSafeRule(Body(ObjectPropertyAtom(:invr Variable(:y) Variable(:x))) Head(ClassAtom(:C Variable(:y))))
"#,
    );
    check_native_rules_and_auto("nr_inv_sub_chain", &ofn_inv_sub, |lbl, cons, unsat, subs| {
        assert!(cons && unsat.is_empty(), "{lbl}");
        assert!(subs.contains(&(":E".into(), ":C".into())), "{lbl}: {subs:?}");
    });
}

#[test]
fn native_rules_detached_leaf_atmost_drain_phase_saving_and_realize() {
    // BIPON-shaped mini-ontology combining ObjectOneOf, DifferentIndividuals,
    // ObjectExactCardinality(1), ObjectUnionOf, InverseObjectProperties,
    // hypothetical probe-only rule firing, and --realize.
    let ofn = wrap(
        r#"
  Declaration(ObjectProperty(:f))
  Declaration(ObjectProperty(:invr))
  Declaration(NamedIndividual(:c))
  Declaration(Class(:Na))
  Declaration(Class(:Nb))
  Declaration(Class(:Nc))
  EquivalentClasses(:Na ObjectOneOf(:a))
  EquivalentClasses(:Nb ObjectOneOf(:b))
  EquivalentClasses(:Nc ObjectOneOf(:c))
  DifferentIndividuals(:a :b :c)
  InverseObjectProperties(:r :invr)
  SubClassOf(:Na ObjectExactCardinality(1 :f ObjectUnionOf(:Nb :Nc)))
  SubClassOf(:Nb ObjectUnionOf(:A :B))
  SubClassOf(:Nc ObjectUnionOf(:A :D))
  SubClassOf(:E ObjectIntersectionOf(:Na ObjectSomeValuesFrom(:f :Nb) ObjectAllValuesFrom(:f :A)))
  DLSafeRule(Body(ObjectPropertyAtom(:f Variable(:x) Variable(:y)) ClassAtom(:A Variable(:y))) Head(ObjectPropertyAtom(:r Variable(:x) Variable(:y))))
  DLSafeRule(Body(ObjectPropertyAtom(:invr Variable(:y) Variable(:x)) DifferentIndividualsAtom(Variable(:x) Variable(:y))) Head(ClassAtom(:C Variable(:x))))
"#,
    );
    let out_default = run_km("nr_bipon_mini_default", &ofn, &[], &[("KM_NATIVE_BRIDGE_RULES", "1")]);
    let ans_default = parse_ans(&out_default, "nr_bipon_mini_default");
    assert!(ans_default.0 && ans_default.1.is_empty());
    assert!(ans_default.2.contains(&(":E".into(), ":C".into())), "probe-only rule firing missed: {:?}", ans_default.2);
    assert!(!ans_default.2.contains(&(":Na".into(), ":C".into())), "spurious base rule firing: {:?}", ans_default.2);

    // Exact parity when detached leaf, branch-yield, and consistency phase-saving are disabled
    let out_optout = run_km(
        "nr_bipon_mini_optout",
        &ofn,
        &[],
        &[
            ("KM_NATIVE_BRIDGE_RULES", "1"),
            ("KM_BRIDGE_NO_DETACHED_LEAF", "1"),
            ("KM_HT_NO_CONSISTENCY_PHASE_SAVING", "1"),
            ("KM_HT_NO_BRANCH_YIELD", "1"),
        ],
    );
    let ans_optout = parse_ans(&out_optout, "nr_bipon_mini_optout");
    assert_eq!(ans_default, ans_optout, "detached-leaf/phase-saving/branch-yield must preserve exact answer");

    // --realize on rule-derived individual types
    let ofn_real = wrap(
        r#"
  ClassAssertion(:A :a)
  ObjectPropertyAssertion(:r :a :b)
  DLSafeRule(Body(ClassAtom(:A Variable(:x)) ObjectPropertyAtom(:r Variable(:x) Variable(:y))) Head(ClassAtom(:C Variable(:y))))
"#,
    );
    let out_real = run_km("nr_realize", &ofn_real, &["--realize"], &[("KM_NATIVE_BRIDGE_RULES", "1")]);
    assert!(out_real.status.success(), "realize failed: {}", String::from_utf8_lossy(&out_real.stderr));
    let v: serde_json::Value = serde_json::from_slice(&out_real.stdout).expect("parse realize json");
    assert_eq!(v["consistent"], serde_json::json!(true));
    let types = v["types"].as_array().expect("types array");
    assert!(
        types.iter().any(|row| {
            row.as_array().is_some_and(|pair| {
                pair.len() == 2
                    && pair[0].as_str().is_some_and(|i| i.ends_with("#b") || i == ":b")
                    && pair[1].as_str().is_some_and(|c| c.ends_with("#C") || c == ":C")
            })
        }),
        "expected (:b, :C) in realize types, got {types:?}"
    );
}

#[test]
fn native_rules_dl_safety_declared_only_and_fail_closed_non_simple() {
    // DL-safety: anonymous witness excluded; declared-only individual included
    let ofn_dlsafe = wrap(
        r#"
  Declaration(NamedIndividual(:c))
  EquivalentClasses(:E ObjectOneOf(:c))
  SubClassOf(:B ObjectSomeValuesFrom(:r :A))
  SubClassOf(:D ObjectSomeValuesFrom(:r :C))
  ClassAssertion(:A :a)
  DLSafeRule(Body(ClassAtom(:A Variable(:x))) Head(ObjectPropertyAtom(:r Variable(:x) Variable(:y))))
  DLSafeRule(Body(ObjectPropertyAtom(:r :a Variable(:z))) Head(ClassAtom(:C Variable(:z))))
"#,
    );
    check_native_rules_and_auto("nr_dlsafe_freevar", &ofn_dlsafe, |lbl, cons, unsat, subs| {
        assert!(cons && unsat.is_empty(), "{lbl}");
        // :c is declared-only, bound by free var ?y -> r(a, c) -> C(c) -> :E ⊑ :C
        assert!(subs.contains(&(":E".into(), ":C".into())), "{lbl}: {subs:?}");
        // Anonymous :A witness in ∃r.:A MUST NOT trigger rule -> :B ⊑ :D must NOT hold
        assert!(!subs.contains(&(":B".into(), ":D".into())), "{lbl}: DL-safety violated {subs:?}");
    });

    // Fail closed on non-simple body roles (transitive, chain, super-role of transitive)
    for (tag, rbox) in [
        ("transitive", "TransitiveObjectProperty(:t)"),
        ("chain", "SubObjectPropertyOf(ObjectPropertyChain(:r :s) :t)"),
        ("super_trans", "TransitiveObjectProperty(:r)\n  SubObjectPropertyOf(:r :t)"),
    ] {
        let ofn_fc = wrap(&format!(
            r#"
  Declaration(ObjectProperty(:s))
  Declaration(ObjectProperty(:t))
  Declaration(ObjectProperty(:f))
  Declaration(NamedIndividual(:c))
  {rbox}
  ObjectPropertyAssertion(:r :a :b)
  ObjectPropertyAssertion(:s :b :c)
  ObjectPropertyAssertion(:t :a :b)
  DLSafeRule(Body(ObjectPropertyAtom(:t Variable(:x) Variable(:y))) Head(ObjectPropertyAtom(:f Variable(:x) Variable(:y))))
"#
        ));
        let out = run_km(
            &format!("nr_fc_{tag}"),
            &ofn_fc,
            &[],
            &[("KM_NATIVE_BRIDGE_RULES", "1")],
        );
        assert!(
            !out.status.success(),
            "native rules bridge MUST fail closed on {tag} body role, got stdout={}",
            String::from_utf8_lossy(&out.stdout)
        );
    }
}

#[test]
fn native_rules_zero_tbox_non_tbox_axioms_and_ht_bridge_route_exact() {
    // Defect #1 & #5: zero-TBox rule ontologies with axioms counted outside
    // `tbox_axioms` (complex ObjectPropertyDomain/Range, ObjectInverseOf
    // domain/range, DataPropertyDomain, DataPropertyRange, simple named
    // domain/range, HasKey, declared-only individuals) MUST preserve every
    // axiom under zero-env auto, KM_NATIVE_BRIDGE_RULES=1, and KM_ROUTE=ht_bridge.
    let base_prefix = "\
Prefix(:=<http://example.org/a94#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a94/zero_tbox>
";

    let cycle_rule = r#"
  Declaration(Class(:Q))
  Declaration(Class(:A))
  Declaration(ObjectProperty(:p))
  Declaration(ObjectProperty(:q))
  Declaration(ObjectProperty(:qinv))
  Declaration(ObjectProperty(:r))
  Declaration(DataProperty(:dp))
  Declaration(NamedIndividual(:i0))
  Declaration(NamedIndividual(:i1))
  Declaration(NamedIndividual(:i2))
  Declaration(NamedIndividual(:i3))
  Declaration(NamedIndividual(:i4))
  Declaration(NamedIndividual(:i5))
  InverseObjectProperties(:q :qinv)
  ObjectPropertyDomain(:q ObjectOneOf(:i0))
  ClassAssertion(ObjectExactCardinality(1 :q :Q) :i0)
  ObjectPropertyAssertion(:p :i0 :i1)
  ObjectPropertyAssertion(:p :i1 :i2)
  ObjectPropertyAssertion(:p :i2 :i3)
  ObjectPropertyAssertion(:p :i3 :i4)
  ObjectPropertyAssertion(:p :i4 :i5)
  ObjectPropertyAssertion(:p :i5 :i0)
  DifferentIndividuals(:i0 :i1 :i2 :i3 :i4 :i5)
  DLSafeRule(
    Body(
      ObjectPropertyAtom(:p Variable(:v0) Variable(:v1))
      ObjectPropertyAtom(:p Variable(:v1) Variable(:v2))
      ObjectPropertyAtom(:p Variable(:v2) Variable(:v3))
      ObjectPropertyAtom(:p Variable(:v3) Variable(:v4))
      ObjectPropertyAtom(:p Variable(:v4) Variable(:v5))
      ObjectPropertyAtom(:p Variable(:v5) Variable(:v0))
      DifferentIndividualsAtom(Variable(:v0) Variable(:v1))
    )
    Head(
      ClassAtom(:Q Variable(:v0))
      ClassAtom(:A Variable(:v0))
    )
  )
"#;

    let unsat_cases: &[(&str, &str)] = &[
        (
            "complex_obj_domain",
            "  ObjectPropertyDomain(:r ObjectComplementOf(:A))\n  ObjectPropertyAssertion(:r :i0 :i1)\n",
        ),
        (
            "complex_obj_range",
            "  ObjectPropertyRange(:r ObjectComplementOf(:A))\n  ObjectPropertyAssertion(:r :i1 :i0)\n",
        ),
        (
            "complex_data_domain",
            "  DataPropertyDomain(:dp ObjectComplementOf(:A))\n  DataPropertyAssertion(:dp :i0 \"1\"^^xsd:integer)\n",
        ),
        (
            "data_property_range_conflict",
            "  DataPropertyRange(:dp xsd:string)\n  DataPropertyAssertion(:dp :i0 \"1\"^^xsd:integer)\n",
        ),
        (
            "haskey_zero_tbox_complex_domain",
            "  Declaration(Class(:K))\n  Declaration(ObjectProperty(:k))\n  HasKey(:K (:k) ())\n  ClassAssertion(:K :i0)\n  ClassAssertion(:K :i1)\n  ObjectPropertyAssertion(:k :i0 :i2)\n  ObjectPropertyAssertion(:k :i1 :i2)\n  ObjectPropertyDomain(:r ObjectComplementOf(:A))\n  ObjectPropertyAssertion(:r :i0 :i3)\n",
        ),
    ];

    for &(tag, extra) in unsat_cases {
        let ofn = format!("{base_prefix}{cycle_rule}{extra})\n");
        for (mode, env) in [
            ("auto", &[][..]),
            ("native", &[("KM_NATIVE_BRIDGE_RULES", "1")][..]),
            ("ht_bridge", &[("KM_ROUTE", "ht_bridge")][..]),
        ] {
            let lbl = format!("zt_{tag}_{mode}");
            let out = run_km(&lbl, &ofn, &[], env);
            let (cons, _, _) = parse_ans(&out, &lbl);
            assert!(
                !cons,
                "{lbl}: zero-TBox ontology with {tag} must be INCONSISTENT, got consistent=true"
            );
        }
    }

    // ObjectInverseOf in ObjectPropertyDomain/Range is intentionally fenced
    // (`inverse-role`) in `rbox.rs`; verify it NEVER returns unsound `consistent=true`
    // (must either fail closed or report inconsistent).
    for &(tag, extra) in &[
        (
            "inv_obj_domain",
            "  ObjectPropertyDomain(ObjectInverseOf(:r) ObjectComplementOf(:A))\n  ObjectPropertyAssertion(:r :i1 :i0)\n",
        ),
        (
            "inv_obj_range",
            "  ObjectPropertyRange(ObjectInverseOf(:r) ObjectComplementOf(:A))\n  ObjectPropertyAssertion(:r :i0 :i1)\n",
        ),
    ] {
        let ofn = format!("{base_prefix}{cycle_rule}{extra})\n");
        for (mode, env) in [
            ("auto", &[][..]),
            ("native", &[("KM_NATIVE_BRIDGE_RULES", "1")][..]),
            ("ht_bridge", &[("KM_ROUTE", "ht_bridge")][..]),
        ] {
            let lbl = format!("zt_{tag}_{mode}");
            let out = run_km(&lbl, &ofn, &[], env);
            if out.status.success() {
                let (cons, _, _) = parse_ans(&out, &lbl);
                assert!(
                    !cons,
                    "{lbl}: zero-TBox ontology with {tag} returned unsound consistent=true"
                );
            }
        }
    }

    // Pure zero-TBox ontology (ZERO SubClassOf/EquivalentClasses/DisjointClasses
    // AND ZERO complex domain/range -> `source_axioms.is_empty()` AND
    // `source_axioms_complete == true` without any dummy axiom!): simple named
    // ObjectPropertyDomain + ObjectPropertyRange + DisjointClasses via empty
    // rule head must still fire accurately on every route.
    let pure_zero_tbox = format!(
        "{base_prefix}
  Declaration(Class(:A))
  Declaration(Class(:B))
  Declaration(Class(:C))
  Declaration(ObjectProperty(:r))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  ObjectPropertyDomain(:r :A)
  ObjectPropertyRange(:r :B)
  ObjectPropertyAssertion(:r :a :b)
  DLSafeRule(
    Body(ClassAtom(:A Variable(:x)) ClassAtom(:B Variable(:y)))
    Head(ClassAtom(owl:Nothing Variable(:x)))
  )
)\n"
    );
    for (mode, env) in [
        ("auto", &[][..]),
        ("native", &[("KM_NATIVE_BRIDGE_RULES", "1")][..]),
        ("ht_bridge", &[("KM_ROUTE", "ht_bridge")][..]),
    ] {
        let lbl = format!("zt_pure_rbox_named_dom_rng_{mode}");
        let out = run_km(&lbl, &pure_zero_tbox, &[], env);
        let (cons, _, _) = parse_ans(&out, &lbl);
        assert!(
            !cons,
            "{lbl}: simple named domain/range with zero TBox axioms must remain active in source_mode"
        );
    }

    // Explicit KM_ROUTE=ht_bridge must fail closed on non-simple body role
    let fc_ht_bridge = wrap(
        r#"
  TransitiveObjectProperty(:r)
  ObjectPropertyAssertion(:r :a :b)
  DLSafeRule(Body(ObjectPropertyAtom(:r Variable(:x) Variable(:y))) Head(ClassAtom(:C Variable(:x))))
"#,
    );
    let out_fc = run_km(
        "ht_bridge_fc_non_simple",
        &fc_ht_bridge,
        &[],
        &[("KM_ROUTE", "ht_bridge")],
    );
    assert!(
        !out_fc.status.success(),
        "KM_ROUTE=ht_bridge must fail closed on non-simple body role"
    );

    // Caller-supplied KM_NO_HT_RULES=1 must still be respected under KM_ROUTE=ht_bridge
    // (failing closed on dropped DLSafeRule rather than silently executing rules).
    let out_user_no_rules = run_km(
        "ht_bridge_user_no_ht_rules",
        &pure_zero_tbox,
        &[],
        &[("KM_ROUTE", "ht_bridge"), ("KM_NO_HT_RULES", "1")],
    );
    assert!(
        !out_user_no_rules.status.success(),
        "caller-supplied KM_NO_HT_RULES=1 must suppress native bridge rule execution and fail closed on dropped rules"
    );
}

#[test]
fn mutant_killers_m05_ghost_edge_merge_tp_and_m22_detached_leaf_base_blocking_index() {
    // Kills M05 (`native_rules.rs` `target_merge_tp` on ghost role edges):
    // `cb_to_ht` sorts native nominal seeds alphabetically, assigning
    // `individual_node_id`s: `:a_src=0`, `:b_one=-1`, `:c_two=-2`, `:z_merged=-3`.
    // Test BOTH polarities (`:Flag` on `:b_one` and `:Flag` on `:c_two`) so
    // whichever disjunct consistency explores first merges `:z_merged (-3)` into
    // the `:Flag`-carrying survivor (`-1` or `-2`). Because `SuccessorRoleHash`
    // iterates keys ascending, `-3` (depth-0 ghost edge, `target_merge_tp` =
    // depth 1) is visited BEFORE `-1`/`-2` (relocated edge, `edge_tp` = depth 1).
    // Dropping `target_merge_tp` attributes the rule clash to depth 0 and
    // falsely declares the consistent ontology inconsistent.
    for &(tag, flag_ind, expected_eq_class) in &[
        ("flag_b", ":b_one", ":Nc"),
        ("flag_c", ":c_two", ":Nb"),
    ] {
        let ofn_m05 = format!(
            "\
Prefix(:=<http://example.org/a94#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/a94/m05_{tag}>
  Declaration(Class(:Flag))
  Declaration(Class(:Nz))
  Declaration(Class(:Nb))
  Declaration(Class(:Nc))
  Declaration(ObjectProperty(:r))
  Declaration(NamedIndividual(:a_src))
  Declaration(NamedIndividual(:b_one))
  Declaration(NamedIndividual(:c_two))
  Declaration(NamedIndividual(:z_merged))
  EquivalentClasses(:Nz ObjectOneOf(:z_merged))
  EquivalentClasses(:Nb ObjectOneOf(:b_one))
  EquivalentClasses(:Nc ObjectOneOf(:c_two))
  DifferentIndividuals(:a_src :b_one :c_two)
  ObjectPropertyAssertion(:r :a_src :z_merged)
  ClassAssertion(:Flag {flag_ind})
  ClassAssertion(ObjectUnionOf(ObjectOneOf(:b_one) ObjectOneOf(:c_two)) :z_merged)
  DLSafeRule(
    Body(ObjectPropertyAtom(:r Variable(:s) Variable(:t)) ClassAtom(:Flag Variable(:t)))
    Head(ClassAtom(owl:Nothing Variable(:s)))
  )
)
"
        );
        for (mode, env) in [
            ("auto", &[][..]),
            ("native", &[("KM_NATIVE_BRIDGE_RULES", "1")][..]),
            ("ht_bridge", &[("KM_ROUTE", "ht_bridge")][..]),
        ] {
            let lbl = format!("m05_{tag}_{mode}");
            let out = run_km(&lbl, &ofn_m05, &[], env);
            let (cons, unsat, subs) = parse_ans(&out, &lbl);
            assert!(
                cons,
                "{lbl}: consistent ontology falsely declared inconsistent (M05 ghost-edge target_merge_tp)"
            );
            assert!(unsat.is_empty(), "{lbl}: {unsat:?}");
            assert!(
                subs.contains(&(":Nz".into(), expected_eq_class.into())),
                "{lbl}: {subs:?}"
            );
        }
    }

    // Kills M22 (`bridge.rs` restoring `retained_base_blocking_index` and
    // `retained_base_singleton_base` when switching from detached leaf back to
    // resuming base): native rules keep detached leaf active; BOTH `:P` and `:Q`
    // create 5 anonymous `:E1` nodes in the detached leaf (recording leaf
    // `NodeId`s past `base.node_count()` under `(:E1, false)` in the leaf's
    // `blocking_base_index`). Probing both `:ProbeP` and `:ProbeQ` guarantees
    // whichever branch was NOT chosen in the leaf falls back to the resuming
    // base and runs anywhere-blocking on `:E1`, panicking out-of-bounds if the
    // leaf's `blocking_base_index` was not replaced with `retained_base_blocking_index`.
    let ofn_m22 = wrap(
        r#"
  Declaration(Class(:P))
  Declaration(Class(:Q))
  Declaration(Class(:E1))
  Declaration(Class(:E2))
  Declaration(Class(:Hit))
  Declaration(Class(:Na))
  Declaration(Class(:ProbeP))
  Declaration(Class(:ProbeQ))
  Declaration(ObjectProperty(:r1))
  Declaration(ObjectProperty(:r2))
  Declaration(ObjectProperty(:r3))
  Declaration(ObjectProperty(:r4))
  Declaration(ObjectProperty(:r5))
  Declaration(ObjectProperty(:s1))
  Declaration(ObjectProperty(:s2))
  Declaration(ObjectProperty(:s3))
  Declaration(ObjectProperty(:s4))
  Declaration(ObjectProperty(:s5))
  Declaration(ObjectProperty(:t))
  EquivalentClasses(:Na ObjectOneOf(:a))
  DisjointClasses(:P :Q)
  ClassAssertion(ObjectUnionOf(:P :Q) :a)
  SubClassOf(:P ObjectSomeValuesFrom(:r1 :E1))
  SubClassOf(:P ObjectSomeValuesFrom(:r2 :E1))
  SubClassOf(:P ObjectSomeValuesFrom(:r3 :E1))
  SubClassOf(:P ObjectSomeValuesFrom(:r4 :E1))
  SubClassOf(:P ObjectSomeValuesFrom(:r5 :E1))
  SubClassOf(:Q ObjectSomeValuesFrom(:s1 :E1))
  SubClassOf(:Q ObjectSomeValuesFrom(:s2 :E1))
  SubClassOf(:Q ObjectSomeValuesFrom(:s3 :E1))
  SubClassOf(:Q ObjectSomeValuesFrom(:s4 :E1))
  SubClassOf(:Q ObjectSomeValuesFrom(:s5 :E1))
  SubClassOf(:E1 ObjectSomeValuesFrom(:r :E2))
  SubClassOf(:E2 ObjectSomeValuesFrom(:r :E1))
  SubClassOf(:ProbeP ObjectIntersectionOf(:Na :P ObjectSomeValuesFrom(:t :E1)))
  SubClassOf(:ProbeQ ObjectIntersectionOf(:Na :Q ObjectSomeValuesFrom(:t :E1)))
  ObjectPropertyAssertion(:r :a :b)
  DLSafeRule(
    Body(ClassAtom(:Q Variable(:x)) ObjectPropertyAtom(:r Variable(:x) Variable(:y)))
    Head(ClassAtom(:Hit Variable(:x)))
  )
"#,
    );
    let out_det = run_km(
        "m22_nr_detached",
        &ofn_m22,
        &[],
        &[("KM_NATIVE_BRIDGE_RULES", "1"), ("KM_BRIDGE_PROGRESS", "1")],
    );
    let stderr_det = String::from_utf8_lossy(&out_det.stderr);
    assert!(
        stderr_det.contains("BRIDGE-LEAF built (detached):"),
        "ofn_m22 must exercise the detached consistency leaf:\n{stderr_det}"
    );
    let ans_det = parse_ans(&out_det, "m22_nr_detached");
    let out_no = run_km(
        "m22_nr_nodetach",
        &ofn_m22,
        &[],
        &[("KM_NATIVE_BRIDGE_RULES", "1"), ("KM_BRIDGE_NO_DETACHED_LEAF", "1")],
    );
    let ans_no = parse_ans(&out_no, "m22_nr_nodetach");
    assert!(ans_det.0 && ans_det.1.is_empty());
    assert!(ans_det.2.contains(&(":ProbeQ".into(), ":Hit".into())));
    assert_eq!(ans_det, ans_no);
}

#[test]
fn symmetric_irreflexive_self_loop_derived_by_native_rule_clashes() {
    // Reproduces `o08165_f2_rbox_zero_tbox` discovered by our full 8,800-ontology
    // adversarial sweep: a symmetric, irreflexive role `:r2` receiving a self-loop
    // `:r2(:i2, :i2)` from a DL-safe rule (`SameIndividualAtom(:i2, ?x) -> :r2(?x, :i2)`).
    // Previously `create_new_individuals_links_reapplyed` clobbered `anc_role_link`
    // back to `Id::NONE` on the duplicate inverse entry `(r2, negated=true)` of the
    // symmetric super-role chain, making `ht_install_rule_role_edge` return `false`
    // and leaving `:i2`'s re-queued `¬∃r2.Self` unprocessed at fixpoint.
    let ofn_o08165 = r#"Prefix(:=<http://example.org/a103f#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a103f/o08165>
  Declaration(Class(:C0))
  Declaration(Class(:C1))
  Declaration(Class(:C2))
  Declaration(Class(:C3))
  Declaration(Class(:C4))
  Declaration(Class(:C5))
  Declaration(ObjectProperty(:r0))
  Declaration(ObjectProperty(:r1))
  Declaration(ObjectProperty(:r2))
  Declaration(NamedIndividual(:i0))
  Declaration(NamedIndividual(:i1))
  Declaration(NamedIndividual(:i2))
  Declaration(NamedIndividual(:i3))
  Declaration(NamedIndividual(:i4))
  ObjectPropertyAssertion(:r2 :i2 :i0)
  DLSafeRule(Body(SameIndividualAtom(:i2 Variable(:x)) SameIndividualAtom(Variable(:x) Variable(:y))) Head(ObjectPropertyAtom(:r2 Variable(:x) :i2)))
  NegativeObjectPropertyAssertion(:r2 :i4 :i1)
  SymmetricObjectProperty(:r2)
  TransitiveObjectProperty(:r0)
  IrreflexiveObjectProperty(:r2)
)
"#;
    for (mode, args, env) in [
        ("auto", &[][..], &[][..]),
        ("native", &[][..], &[("KM_NATIVE_BRIDGE_RULES", "1")][..]),
        ("ht_bridge", &[][..], &[("KM_ROUTE", "ht_bridge")][..]),
        (
            "native_realize",
            &["--realize"][..],
            &[("KM_NATIVE_BRIDGE_RULES", "1")][..],
        ),
    ] {
        let lbl = format!("o08165_{mode}");
        let out = run_km(&lbl, ofn_o08165, args, env);
        let (cons, _, _) = parse_ans(&out, &lbl);
        assert!(
            !cons,
            "{lbl}: symmetric irreflexive role receiving rule-derived self-loop must be inconsistent"
        );
    }

    // Direct asserted self-loop on a symmetric irreflexive role with a live rule.
    let ofn_asserted = r#"Prefix(:=<http://example.org/a103f#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/a103f/o08165_asserted>
  Declaration(Class(:C0))
  Declaration(ObjectProperty(:r2))
  Declaration(NamedIndividual(:i0))
  Declaration(NamedIndividual(:i2))
  ObjectPropertyAssertion(:r2 :i2 :i2)
  SymmetricObjectProperty(:r2)
  IrreflexiveObjectProperty(:r2)
  DLSafeRule(Body(ClassAtom(:C0 Variable(:x))) Head(ObjectPropertyAtom(:r2 Variable(:x) :i0)))
)
"#;
    for (mode, env) in [
        ("auto", &[][..]),
        ("native", &[("KM_NATIVE_BRIDGE_RULES", "1")][..]),
        ("ht_bridge", &[("KM_ROUTE", "ht_bridge")][..]),
    ] {
        let lbl = format!("o08165_asserted_{mode}");
        let out = run_km(&lbl, ofn_asserted, &[], env);
        let (cons, _, _) = parse_ans(&out, &lbl);
        assert!(
            !cons,
            "{lbl}: symmetric irreflexive role with asserted self-loop must be inconsistent"
        );
    }
}

#[test]
fn ieee_thresholds_cb_fallback_keeps_base_encoding_fast_and_exact() {
    // Reproduces a102 Finding 1 (`f16_0261` 125x-163x slowdown, `f16_0084` 12x
    // slowdown): when `ht_bridge` defers a small mixed SROIQ(D) ontology, the
    // CB fallback must use the negation-free base cell-partition encoding
    // instead of negated monotone thresholds (`T_a ⊓ ¬T_b`), matching base
    // answers exactly and completing well under 5 s.
    let f16_0261 = r#"Prefix(:=<http://example.org/a102#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)

Ontology(<http://example.org/a102/f16_261>
  Declaration(Class(:C0))
  Declaration(Class(:C1))
  Declaration(Class(:C2))
  Declaration(Class(:C3))
  Declaration(Class(:C4))
  Declaration(Class(:C5))
  Declaration(DataProperty(:p))
  Declaration(DataProperty(:q))
  Declaration(ObjectProperty(:r))
  Declaration(ObjectProperty(:s))
  Declaration(NamedIndividual(:a0))
  Declaration(NamedIndividual(:a1))
  Declaration(NamedIndividual(:a2))
  Declaration(NamedIndividual(:a3))
  Declaration(NamedIndividual(:a4))
  FunctionalDataProperty(:p)
  InverseObjectProperties(:r :s)
  DisjointDataProperties(:p :q)
  DataPropertyRange(:p xsd:double)
  DifferentIndividuals(:a3 :a1 :a0)
  SubClassOf(:C0 ObjectUnionOf(DataSomeValuesFrom(:p DatatypeRestriction(xsd:double xsd:minExclusive "2.0"^^xsd:double xsd:maxInclusive "3.0"^^xsd:double)) ObjectUnionOf(:C3 :C1)))
  SubClassOf(:C1 DataMaxCardinality(1 :q DatatypeRestriction(xsd:double xsd:minInclusive "-2.0"^^xsd:double xsd:maxInclusive "5.0"^^xsd:double)))
  SubClassOf(:C2 ObjectSomeValuesFrom(:r DataSomeValuesFrom(:q DatatypeRestriction(xsd:double xsd:minExclusive "-0.0"^^xsd:double xsd:maxInclusive "2.0"^^xsd:double))))
  DisjointClasses(:C3 ObjectComplementOf(ObjectOneOf(:a2)))
  DisjointClasses(:C4 :C3)
  DisjointClasses(:C5 DataMaxCardinality(0 :q DatatypeRestriction(xsd:double xsd:minExclusive "-2.0"^^xsd:double xsd:maxExclusive "1.00000000000000022e+00"^^xsd:double)))
  DataPropertyAssertion(:q :a0 "0.0"^^xsd:double)
  NegativeDataPropertyAssertion(:p :a1 "5.0"^^xsd:double)
  ObjectPropertyAssertion(:s :a1 :a0)
  DataPropertyAssertion(:q :a2 "-2.0"^^xsd:double)
  NegativeDataPropertyAssertion(:q :a2 "3.0"^^xsd:double)
  ObjectPropertyAssertion(:r :a2 :a3)
  ClassAssertion(DataHasValue(:q "-0.0"^^xsd:double) :a2)
)
"#;

    let f16_0084 = r#"Prefix(:=<http://example.org/a102#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)

Ontology(<http://example.org/a102/f16_84>
  Declaration(Class(:C0))
  Declaration(Class(:C1))
  Declaration(Class(:C2))
  Declaration(Class(:C3))
  Declaration(Class(:C4))
  Declaration(Class(:C5))
  Declaration(DataProperty(:p))
  Declaration(DataProperty(:q))
  Declaration(ObjectProperty(:r))
  Declaration(ObjectProperty(:s))
  Declaration(NamedIndividual(:a0))
  Declaration(NamedIndividual(:a1))
  Declaration(NamedIndividual(:a2))
  Declaration(NamedIndividual(:a3))
  Declaration(NamedIndividual(:a4))
  FunctionalObjectProperty(:r)
  DisjointDataProperties(:p :q)
  DifferentIndividuals(:a3 :a0)
  SubClassOf(DataHasValue(:p "0.0"^^xsd:float) DataAllValuesFrom(:p DatatypeRestriction(xsd:float xsd:minExclusive "-2.0"^^xsd:float xsd:maxExclusive "1.000000119e+00"^^xsd:float)))
  DisjointClasses(:C1 DataHasValue(:q "1.000000119e+00"^^xsd:float))
  DisjointClasses(:C2 DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minExclusive "1.0"^^xsd:float xsd:maxInclusive "1.000000119e+00"^^xsd:float)))
  EquivalentClasses(:C3 ObjectComplementOf(DataHasValue(:q "0.0"^^xsd:float)))
  SubClassOf(:C4 ObjectUnionOf(DataAllValuesFrom(:q DatatypeRestriction(xsd:float xsd:minInclusive "-0.0"^^xsd:float xsd:maxExclusive "0.0"^^xsd:float)) ObjectIntersectionOf(ObjectOneOf(:a1) ObjectOneOf(:a2))))
  DisjointClasses(:C5 DataAllValuesFrom(:p DatatypeRestriction(xsd:float xsd:minExclusive "-0.0"^^xsd:float xsd:maxExclusive "2.0"^^xsd:float)))
  SubClassOf(DataMaxCardinality(1 :q DatatypeRestriction(xsd:float xsd:minInclusive "-0.0"^^xsd:float xsd:maxExclusive "3.0"^^xsd:float)) ObjectIntersectionOf(ObjectHasValue(:s :a2) ObjectSomeValuesFrom(:s :C2)))
  EquivalentClasses(:C1 DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minExclusive "-0.0"^^xsd:float xsd:maxInclusive "1.000000119e+00"^^xsd:float)))
  DataPropertyAssertion(:q :a1 "-2.0"^^xsd:float)
  ClassAssertion(ObjectUnionOf(ObjectOneOf(:a2) :C0) :a1)
  DataPropertyAssertion(:p :a2 "-2.0"^^xsd:float)
  ObjectPropertyAssertion(:r :a2 :a1)
  ClassAssertion(DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minExclusive "-2.0"^^xsd:float xsd:maxInclusive "3.0"^^xsd:float)) :a2)
)
"#;

    for (name, ofn) in [("f16_0261", f16_0261), ("f16_0084", f16_0084)] {
        let base_out = run_km(
            &format!("{name}_no_thresh"),
            ofn,
            &[],
            &[("KM_NO_IEEE_THRESHOLDS", "1"), ("KM_THREADS", "1")],
        );
        let base_ans = parse_ans(&base_out, &format!("{name}_no_thresh"));
        for (tag, env) in [
            ("auto", &[("KM_THREADS", "1")][..]),
            (
                "certified_nominals",
                &[("KM_ROUTE", "certified_nominals"), ("KM_THREADS", "1")][..],
            ),
            ("nominals", &[("KM_ROUTE", "nominals"), ("KM_THREADS", "1")][..]),
        ] {
            let t0 = std::time::Instant::now();
            let out = run_km(&format!("{name}_{tag}"), ofn, &[], env);
            let elapsed = t0.elapsed().as_secs_f64();
            let ans = parse_ans(&out, &format!("{name}_{tag}"));
            assert_eq!(ans, base_ans, "{name}_{tag} disagreed with base encoding");
            // In release builds both finish in < 2s (vs 18-46s with negated thresholds).
            #[cfg(not(debug_assertions))]
            assert!(
                elapsed < 8.0,
                "{name}_{tag} regressed to {elapsed:.2}s (expected base-encoding speed)"
            );
            let _ = elapsed;
        }
    }

    // Nominal-free multi-interval float ontology: pure-CB route (`cb_plain1`)
    // keeps base encoding for <= CB_BASE_MAX_INTERVALS while `ht_bridge` keeps
    // monotone thresholds; both must agree identically.
    let small_tbox = wrap(
        r#"
  FunctionalDataProperty(:p)
  DataPropertyRange(:p xsd:float)
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive "1.0"^^xsd:float xsd:maxInclusive "3.0"^^xsd:float)))
  SubClassOf(:B DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive "2.0"^^xsd:float xsd:maxInclusive "4.0"^^xsd:float)))
  EquivalentClasses(:C DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:minInclusive "1.0"^^xsd:float xsd:maxInclusive "5.0"^^xsd:float)))
  SubClassOf(:D ObjectIntersectionOf(:A DataAllValuesFrom(:p DatatypeRestriction(xsd:float xsd:minExclusive "3.0"^^xsd:float xsd:maxInclusive "4.0"^^xsd:float))))
"#,
    );
    let out_ht = run_km("ieee_small_ht", &small_tbox, &[], &[("KM_ROUTE", "ht_bridge")]);
    let out_cb = run_km("ieee_small_cb", &small_tbox, &[], &[("KM_ROUTE", "cb_plain1")]);
    let out_auto = run_km("ieee_small_auto", &small_tbox, &[], &[]);
    let ans_ht = parse_ans(&out_ht, "ieee_small_ht");
    let ans_cb = parse_ans(&out_cb, "ieee_small_cb");
    let ans_auto = parse_ans(&out_auto, "ieee_small_auto");
    assert_eq!(ans_ht, ans_cb, "ht_bridge vs cb_plain1 mismatch");
    assert_eq!(ans_ht, ans_auto, "ht_bridge vs auto mismatch");
    assert!(ans_ht.0 && ans_ht.1.contains(":D") && ans_ht.2.contains(&(":A".into(), ":C".into())));
}
