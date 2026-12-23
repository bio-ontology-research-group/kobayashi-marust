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
