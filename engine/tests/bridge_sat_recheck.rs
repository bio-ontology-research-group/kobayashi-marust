//! Regression tests for post-reopen saturation critical-concept rechecking,
//! inherited critical checks on look-ahead probes, propagated direct status
//! flags, and unabsorbed cached-parent successors in completion.
//!
//! Covers the `r3_08_no_self_no_aa` defect (introduced in `5e235e24a` /
//! `v2.0.2`), its sibling probe/look-ahead/choice/exact-cardinality/hierarchy/
//! copy-flag variants, and the differential-fuzz discovery `f_0023_card_disj`.
use std::collections::{BTreeMap, BTreeSet};
use std::process::Command;

type Answer = (bool, BTreeSet<(String, String)>, BTreeSet<String>);

fn short_name(raw: &str) -> String {
    let trimmed = raw.trim_start_matches('<').trim_end_matches('>');
    if let Some((_, local)) = trimmed.rsplit_once('#') {
        local.to_string()
    } else {
        trimmed.trim_start_matches(':').to_string()
    }
}

fn transitive_closure(edges: &[(String, String)], unsat: &BTreeSet<String>) -> BTreeSet<(String, String)> {
    let mut up: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut nodes: BTreeSet<String> = BTreeSet::new();
    for (a, b) in edges {
        if a == b || a == "Thing" || b == "Thing" || a == "Nothing" || b == "Nothing" {
            continue;
        }
        if unsat.contains(a) || unsat.contains(b) {
            continue;
        }
        up.entry(a.clone()).or_default().push(b.clone());
        nodes.insert(a.clone());
        nodes.insert(b.clone());
    }
    let mut closed = BTreeSet::new();
    for c in nodes {
        let mut seen = BTreeSet::new();
        let mut stack = vec![c.clone()];
        seen.insert(c.clone());
        while let Some(cur) = stack.pop() {
            if let Some(parents) = up.get(&cur) {
                for p in parents {
                    if seen.insert(p.clone()) {
                        stack.push(p.clone());
                    }
                }
            }
        }
        seen.remove(&c);
        for p in seen {
            closed.insert((c.clone(), p));
        }
    }
    closed
}

fn normalise(value: &serde_json::Value) -> Answer {
    let consistent = value["consistent"].as_bool().unwrap();
    if !consistent {
        return (false, BTreeSet::new(), BTreeSet::new());
    }
    let unsat: BTreeSet<String> = value["unsatisfiable"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| short_name(v.as_str().unwrap()))
        .filter(|s| s != "Thing" && s != "Nothing")
        .collect();
    let edges: Vec<(String, String)> = value["subsumptions"]
        .as_array()
        .unwrap()
        .iter()
        .map(|pair| {
            let arr = pair.as_array().unwrap();
            (
                short_name(arr[0].as_str().unwrap()),
                short_name(arr[1].as_str().unwrap()),
            )
        })
        .collect();
    let subs = transitive_closure(&edges, &unsat);
    (true, subs, unsat)
}

fn classify_ofn(name: &str, ofn: &str, env: &[(&str, &str)]) -> Answer {
    let dir = std::env::temp_dir().join(format!(
        "km_bridge_sat_recheck_{}_{}",
        std::process::id(),
        name
    ));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join(format!("{name}.ofn"));
    std::fs::write(&path, ofn).unwrap();

    let mut cmd = Command::new(env!("CARGO_BIN_EXE_km"));
    for (k, _) in std::env::vars() {
        if k.starts_with("KM_") {
            cmd.env_remove(k);
        }
    }
    cmd.env("KM_JSON_GRAPH_EDGES", "1");
    cmd.env("KM_THREADS", "1");
    for (k, v) in env {
        cmd.env(k, v);
    }
    let output = cmd
        .args(["classify", "--lenient", "--unknown-datatypes=free"])
        .arg(&path)
        .output()
        .expect("run km classify");
    let _ = std::fs::remove_dir_all(&dir);
    assert!(
        output.status.success(),
        "{name} ({env:?}) failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let parsed: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    normalise(&parsed)
}

fn check_all_routes(
    name: &str,
    ofn: &str,
    expected_unsat: &[&str],
    required_subs: &[(&str, &str)],
    forbidden_subs: &[(&str, &str)],
) {
    let configs: &[(&str, &[(&str, &str)])] = &[
        ("auto", &[]),
        ("ht_bridge", &[("KM_ROUTE", "ht_bridge")]),
        (
            "ht_bridge+no_or_lookahead",
            &[
                ("KM_ROUTE", "ht_bridge"),
                ("KM_BRIDGE_SAT_NO_OR_LOOKAHEAD", "1"),
            ],
        ),
        (
            "ht_bridge+no_or_choice",
            &[("KM_ROUTE", "ht_bridge"), ("KM_BRIDGE_NO_OR_CHOICE", "1")],
        ),
        (
            "ht_bridge+no_saturation",
            &[("KM_ROUTE", "ht_bridge"), ("KM_HT_NO_SATURATION", "1")],
        ),
    ];
    let want_unsat: BTreeSet<String> = expected_unsat.iter().map(|s| s.to_string()).collect();
    let mut reference: Option<Answer> = None;
    for (label, env) in configs {
        let got = classify_ofn(&format!("{name}_{label}"), ofn, env);
        assert!(got.0, "{name} [{label}]: expected consistent ontology");
        assert_eq!(
            got.2, want_unsat,
            "{name} [{label}]: unsatisfiable mismatch"
        );
        for &(sub, sup) in required_subs {
            assert!(
                got.1.contains(&(sub.to_string(), sup.to_string())),
                "{name} [{label}]: missing subsumption {sub} <= {sup}; got {:?}",
                got.1
            );
        }
        for &(sub, sup) in forbidden_subs {
            assert!(
                !got.1.contains(&(sub.to_string(), sup.to_string())),
                "{name} [{label}]: unexpected subsumption {sub} <= {sup}"
            );
        }
        if let Some(ref first) = reference {
            assert_eq!(
                &got, first,
                "{name} [{label}] disagrees with auto route"
            );
        } else {
            reference = Some(got);
        }
    }
}

/// Exact 16-axiom reproducer (`r3_08_no_self_no_aa.ofn`): `:ZZ_BadAnc` is
/// unsatisfiable because its `:t`-successor `:N` carries `<=2 :t :C`, one
/// unconditional `:t`-successor `:D1 <= :C`, and a disjunction `:B1 | :B2`
/// adding a second disjoint `:t`-successor in `:C`; counting the predecessor
/// `:ZZ_BadAnc` gives 3 distinct `:t`-neighbours in `:C`.
#[test]
fn r3_08_no_self_no_aa_predecessor_atmost_under_disjunction() {
    let ofn = r#"
Prefix(:=<http://example.org/r3#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/r3/r3_08_no_self_no_aa>
  Declaration(Class(:N)) Declaration(Class(:B1)) Declaration(Class(:B2))
  Declaration(Class(:C)) Declaration(Class(:D1)) Declaration(Class(:D2))
  Declaration(Class(:D3)) Declaration(Class(:ZZ_BadAnc))
  Declaration(ObjectProperty(:s1)) Declaration(ObjectProperty(:s2)) Declaration(ObjectProperty(:t))
  SubObjectPropertyOf(:s1 :t)
  SubObjectPropertyOf(:s2 :t)
  SubClassOf(:D1 :C) SubClassOf(:D2 :C) SubClassOf(:D3 :C)
  DisjointClasses(:D1 :D2) DisjointClasses(:D1 :D3)
  DisjointClasses(:ZZ_BadAnc :D1) DisjointClasses(:ZZ_BadAnc :D2) DisjointClasses(:ZZ_BadAnc :D3)
  SubClassOf(:N ObjectMaxCardinality(2 :t :C))
  SubClassOf(:N ObjectSomeValuesFrom(:s1 :D1))
  SubClassOf(:N ObjectUnionOf(:B1 :B2))
  SubClassOf(:B1 ObjectSomeValuesFrom(:s2 :D2))
  SubClassOf(:B2 ObjectSomeValuesFrom(:s2 :D3))
  SubClassOf(:ZZ_BadAnc :C)
  SubClassOf(:ZZ_BadAnc ObjectSomeValuesFrom(ObjectInverseOf(:s1) :N))
)
"#;
    check_all_routes("r3_08_exact", ofn, &["ZZ_BadAnc"], &[], &[]);
}

/// Satisfiable control: bound raised to `<=3 :t :C`, so `:ZZ_BadAnc` stays
/// satisfiable and must not be over-flagged.
#[test]
fn r3_08_satisfiable_control() {
    let ofn = r#"
Prefix(:=<http://example.org/r3#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/r3/r3_08_sat_control>
  Declaration(Class(:N)) Declaration(Class(:B1)) Declaration(Class(:B2))
  Declaration(Class(:C)) Declaration(Class(:D1)) Declaration(Class(:D2))
  Declaration(Class(:D3)) Declaration(Class(:ZZ_BadAnc))
  Declaration(ObjectProperty(:s1)) Declaration(ObjectProperty(:s2)) Declaration(ObjectProperty(:t))
  SubObjectPropertyOf(:s1 :t)
  SubObjectPropertyOf(:s2 :t)
  SubClassOf(:D1 :C) SubClassOf(:D2 :C) SubClassOf(:D3 :C)
  DisjointClasses(:D1 :D2) DisjointClasses(:D1 :D3)
  DisjointClasses(:ZZ_BadAnc :D1) DisjointClasses(:ZZ_BadAnc :D2) DisjointClasses(:ZZ_BadAnc :D3)
  SubClassOf(:N ObjectMaxCardinality(3 :t :C))
  SubClassOf(:N ObjectSomeValuesFrom(:s1 :D1))
  SubClassOf(:N ObjectUnionOf(:B1 :B2))
  SubClassOf(:B1 ObjectSomeValuesFrom(:s2 :D2))
  SubClassOf(:B2 ObjectSomeValuesFrom(:s2 :D3))
  SubClassOf(:ZZ_BadAnc :C)
  SubClassOf(:ZZ_BadAnc ObjectSomeValuesFrom(ObjectInverseOf(:s1) :N))
)
"#;
    check_all_routes("r3_08_sat_control", ofn, &[], &[], &[]);
}

/// Ordinary-pass look-ahead decides `B1 | B2 -> B1` (because `B2` clashes),
/// adding a second `:t`-successor to `:N` and making `:ZZ_BadAnc` unsat even
/// when `KM_BRIDGE_NO_OR_CHOICE=1`.
#[test]
fn lookahead_decides_disjunction_with_predecessor_atmost() {
    let ofn = r#"
Prefix(:=<http://example.org/r3#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/r3/la_decide_pred_atmost>
  Declaration(Class(:N)) Declaration(Class(:B1)) Declaration(Class(:B2))
  Declaration(Class(:C)) Declaration(Class(:D1)) Declaration(Class(:D2))
  Declaration(Class(:ZZ_BadAnc)) Declaration(Class(:K))
  Declaration(ObjectProperty(:s1)) Declaration(ObjectProperty(:s2)) Declaration(ObjectProperty(:t))
  SubObjectPropertyOf(:s1 :t) SubObjectPropertyOf(:s2 :t)
  SubClassOf(:D1 :C) SubClassOf(:D2 :C)
  DisjointClasses(:D1 :D2) DisjointClasses(:ZZ_BadAnc :D1) DisjointClasses(:ZZ_BadAnc :D2)
  DisjointClasses(:N :K)
  SubClassOf(:N ObjectMaxCardinality(2 :t :C))
  SubClassOf(:N ObjectSomeValuesFrom(:s1 :D1))
  SubClassOf(:N ObjectUnionOf(:B1 :B2))
  SubClassOf(:B1 ObjectSomeValuesFrom(:s2 :D2))
  SubClassOf(:B2 :K)
  SubClassOf(:ZZ_BadAnc :C)
  SubClassOf(:ZZ_BadAnc ObjectSomeValuesFrom(ObjectInverseOf(:s1) :N))
)
"#;
    check_all_routes("la_decide_pred_atmost", ofn, &["ZZ_BadAnc"], &[], &[]);
}

/// No inverse roles: look-ahead probes for `:A` inherit `<=2 :t :C` and two
/// `:t`-successors, and each branch adds a third disjoint `:t`-successor.
/// Before this fix, probes skipped inherited `CCT_ATMOST` and `exact_by_probes`
/// certified `:A` satisfiable.
#[test]
fn lookahead_probe_inherits_atmost_without_inverses() {
    let ofn = r#"
Prefix(:=<http://example.org/r3#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/r3/probe_atmost_le2>
  Declaration(Class(:A)) Declaration(Class(:B1)) Declaration(Class(:B2))
  Declaration(Class(:C)) Declaration(Class(:D1)) Declaration(Class(:D2))
  Declaration(Class(:D3)) Declaration(Class(:D4))
  Declaration(ObjectProperty(:s1)) Declaration(ObjectProperty(:s2))
  Declaration(ObjectProperty(:s3)) Declaration(ObjectProperty(:t))
  SubObjectPropertyOf(:s1 :t) SubObjectPropertyOf(:s2 :t) SubObjectPropertyOf(:s3 :t)
  SubClassOf(:D1 :C) SubClassOf(:D2 :C) SubClassOf(:D3 :C) SubClassOf(:D4 :C)
  DisjointClasses(:D1 :D2 :D3 :D4)
  SubClassOf(:A ObjectMaxCardinality(2 :t :C))
  SubClassOf(:A ObjectSomeValuesFrom(:s1 :D1))
  SubClassOf(:A ObjectSomeValuesFrom(:s2 :D2))
  SubClassOf(:A ObjectUnionOf(:B1 :B2))
  SubClassOf(:B1 ObjectSomeValuesFrom(:s3 :D3))
  SubClassOf(:B2 ObjectSomeValuesFrom(:s3 :D4))
)
"#;
    check_all_routes("probe_atmost_le2", ofn, &["A"], &[], &[]);
}

/// One surviving disjunct: branch `:B1` violates inherited `<=2 :t :C` on its
/// probe, forcing `:A <= :B2` and `:A <= :Good`.
#[test]
fn lookahead_probe_atmost_forces_surviving_disjunct_subsumptions() {
    let ofn = r#"
Prefix(:=<http://example.org/r3#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/r3/probe_atmost_le2_onesurv>
  Declaration(Class(:A)) Declaration(Class(:B1)) Declaration(Class(:B2))
  Declaration(Class(:Good)) Declaration(Class(:C))
  Declaration(Class(:D1)) Declaration(Class(:D2)) Declaration(Class(:D3))
  Declaration(ObjectProperty(:s1)) Declaration(ObjectProperty(:s2))
  Declaration(ObjectProperty(:s3)) Declaration(ObjectProperty(:t))
  SubObjectPropertyOf(:s1 :t) SubObjectPropertyOf(:s2 :t) SubObjectPropertyOf(:s3 :t)
  SubClassOf(:D1 :C) SubClassOf(:D2 :C) SubClassOf(:D3 :C)
  DisjointClasses(:D1 :D2 :D3)
  SubClassOf(:A ObjectMaxCardinality(2 :t :C))
  SubClassOf(:A ObjectSomeValuesFrom(:s1 :D1))
  SubClassOf(:A ObjectSomeValuesFrom(:s2 :D2))
  SubClassOf(:A ObjectUnionOf(:B1 :B2))
  SubClassOf(:B1 ObjectSomeValuesFrom(:s3 :D3))
  SubClassOf(:B2 :Good)
)
"#;
    check_all_routes(
        "probe_atmost_le2_onesurv",
        ofn,
        &[],
        &[("A", "B2"), ("A", "Good")],
        &[("A", "B1")],
    );
}

/// Exact cardinality, unqualified at-most, negated min-cardinality, and
/// qualified functional (`<=1 :t :C`) on probes and predecessors.
#[test]
fn exact_unqualified_negmin_and_functional_atmost_variants() {
    let exact2 = r#"
Prefix(:=<http://example.org/r3#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/r3/exact2_probe_add3>
  Declaration(Class(:A)) Declaration(Class(:B1)) Declaration(Class(:B2))
  Declaration(Class(:C)) Declaration(Class(:D1)) Declaration(Class(:D2))
  Declaration(Class(:D3)) Declaration(Class(:D4))
  Declaration(ObjectProperty(:s1)) Declaration(ObjectProperty(:s2))
  Declaration(ObjectProperty(:s3)) Declaration(ObjectProperty(:t))
  SubObjectPropertyOf(:s1 :t) SubObjectPropertyOf(:s2 :t) SubObjectPropertyOf(:s3 :t)
  SubClassOf(:D1 :C) SubClassOf(:D2 :C) SubClassOf(:D3 :C) SubClassOf(:D4 :C)
  DisjointClasses(:D1 :D2 :D3 :D4)
  SubClassOf(:A ObjectExactCardinality(2 :t :C))
  SubClassOf(:A ObjectSomeValuesFrom(:s1 :D1))
  SubClassOf(:A ObjectSomeValuesFrom(:s2 :D2))
  SubClassOf(:A ObjectUnionOf(:B1 :B2))
  SubClassOf(:B1 ObjectSomeValuesFrom(:s3 :D3))
  SubClassOf(:B2 ObjectSomeValuesFrom(:s3 :D4))
)
"#;
    check_all_routes("exact2_probe_add3", exact2, &["A"], &[], &[]);

    let unqual = r#"
Prefix(:=<http://example.org/r3#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/r3/pred_le2_unqual_disj>
  Declaration(Class(:N)) Declaration(Class(:B1)) Declaration(Class(:B2))
  Declaration(Class(:D1)) Declaration(Class(:D2)) Declaration(Class(:D3))
  Declaration(Class(:ZZ_BadAnc))
  Declaration(ObjectProperty(:s1)) Declaration(ObjectProperty(:s2)) Declaration(ObjectProperty(:t))
  SubObjectPropertyOf(:s1 :t) SubObjectPropertyOf(:s2 :t)
  DisjointClasses(:D1 :D2 :D3 :ZZ_BadAnc)
  SubClassOf(:N ObjectMaxCardinality(2 :t))
  SubClassOf(:N ObjectSomeValuesFrom(:s1 :D1))
  SubClassOf(:N ObjectUnionOf(:B1 :B2))
  SubClassOf(:B1 ObjectSomeValuesFrom(:s2 :D2))
  SubClassOf(:B2 ObjectSomeValuesFrom(:s2 :D3))
  SubClassOf(:ZZ_BadAnc ObjectSomeValuesFrom(ObjectInverseOf(:s1) :N))
)
"#;
    check_all_routes("pred_le2_unqual_disj", unqual, &["ZZ_BadAnc"], &[], &[]);

    let neg_min = r#"
Prefix(:=<http://example.org/r3#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/r3/neg_atleast3_pred_disj>
  Declaration(Class(:N)) Declaration(Class(:B1)) Declaration(Class(:B2))
  Declaration(Class(:C)) Declaration(Class(:D1)) Declaration(Class(:D2))
  Declaration(Class(:D3)) Declaration(Class(:ZZ_BadAnc))
  Declaration(ObjectProperty(:s1)) Declaration(ObjectProperty(:s2)) Declaration(ObjectProperty(:t))
  SubObjectPropertyOf(:s1 :t) SubObjectPropertyOf(:s2 :t)
  SubClassOf(:D1 :C) SubClassOf(:D2 :C) SubClassOf(:D3 :C)
  DisjointClasses(:D1 :D2 :D3 :ZZ_BadAnc)
  SubClassOf(:N ObjectComplementOf(ObjectMinCardinality(3 :t :C)))
  SubClassOf(:N ObjectSomeValuesFrom(:s1 :D1))
  SubClassOf(:N ObjectUnionOf(:B1 :B2))
  SubClassOf(:B1 ObjectSomeValuesFrom(:s2 :D2))
  SubClassOf(:B2 ObjectSomeValuesFrom(:s2 :D3))
  SubClassOf(:ZZ_BadAnc :C)
  SubClassOf(:ZZ_BadAnc ObjectSomeValuesFrom(ObjectInverseOf(:s1) :N))
)
"#;
    check_all_routes("neg_atleast3_pred_disj", neg_min, &["ZZ_BadAnc"], &[], &[]);

    let qual_le1 = r#"
Prefix(:=<http://example.org/r3#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/r3/probe_atmost_le1_0_to_2>
  Declaration(Class(:A)) Declaration(Class(:B1)) Declaration(Class(:B2))
  Declaration(Class(:C)) Declaration(Class(:D1)) Declaration(Class(:D2))
  Declaration(Class(:D3)) Declaration(Class(:D4))
  Declaration(ObjectProperty(:s1)) Declaration(ObjectProperty(:s2)) Declaration(ObjectProperty(:t))
  SubObjectPropertyOf(:s1 :t) SubObjectPropertyOf(:s2 :t)
  SubClassOf(:D1 :C) SubClassOf(:D2 :C) SubClassOf(:D3 :C) SubClassOf(:D4 :C)
  DisjointClasses(:D1 :D2 :D3 :D4)
  SubClassOf(:A ObjectMaxCardinality(1 :t :C))
  SubClassOf(:A ObjectUnionOf(:B1 :B2))
  SubClassOf(:B1 ObjectSomeValuesFrom(:s1 :D1))
  SubClassOf(:B1 ObjectSomeValuesFrom(:s2 :D2))
  SubClassOf(:B2 ObjectSomeValuesFrom(:s1 :D3))
  SubClassOf(:B2 ObjectSomeValuesFrom(:s2 :D4))
)
"#;
    check_all_routes("probe_atmost_le1_0_to_2", qual_le1, &["A"], &[], &[]);
}

/// Non-dependent `INSUFFICIENT` from an open disjunction followed by dependent
/// `INSUFFICIENT` from an at-most recheck must still propagate to copy nodes
/// (`propagated_direct_status_flags`).
#[test]
fn non_dependent_insufficient_does_not_mask_dependent_copy_propagation() {
    let ofn = r#"
Prefix(:=<http://example.org/r3#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/r3/notdep_then_dep_copy>
  Declaration(Class(:Base)) Declaration(Class(:X1)) Declaration(Class(:X2))
  Declaration(Class(:B1)) Declaration(Class(:B2)) Declaration(Class(:C))
  Declaration(Class(:D1)) Declaration(Class(:D2)) Declaration(Class(:D3)) Declaration(Class(:D4))
  Declaration(ObjectProperty(:s1)) Declaration(ObjectProperty(:s2))
  Declaration(ObjectProperty(:s3)) Declaration(ObjectProperty(:t))
  SubObjectPropertyOf(:s1 :t) SubObjectPropertyOf(:s2 :t) SubObjectPropertyOf(:s3 :t)
  SubClassOf(:D1 :C) SubClassOf(:D2 :C) SubClassOf(:D3 :C) SubClassOf(:D4 :C)
  DisjointClasses(:D1 :D2 :D3 :D4)
  SubClassOf(:Base ObjectUnionOf(:X1 :X2))
  SubClassOf(:Base ObjectUnionOf(:B1 :B2))
  SubClassOf(:Base ObjectMaxCardinality(2 :t :C))
  SubClassOf(:Base ObjectSomeValuesFrom(:s1 :D1))
  SubClassOf(:Base ObjectSomeValuesFrom(:s2 :D2))
  SubClassOf(:B1 ObjectSomeValuesFrom(:s3 :D3))
  SubClassOf(:B2 ObjectSomeValuesFrom(:s3 :D4))
)
"#;
    check_all_routes("notdep_then_dep_copy", ofn, &["Base"], &[], &[]);
}

/// Two-hop predecessor chain (`P2 -> P1 -> N`) and inverse at-most (`<=2 t^- C`).
#[test]
fn two_hop_and_inverse_atmost_predecessors() {
    let two_hop = r#"
Prefix(:=<http://example.org/r3#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/r3/two_hop_pred_disj>
  Declaration(Class(:N)) Declaration(Class(:P1)) Declaration(Class(:P2))
  Declaration(Class(:B1)) Declaration(Class(:B2)) Declaration(Class(:C))
  Declaration(Class(:D1)) Declaration(Class(:D2)) Declaration(Class(:D3))
  Declaration(ObjectProperty(:s1)) Declaration(ObjectProperty(:s2))
  Declaration(ObjectProperty(:t)) Declaration(ObjectProperty(:u))
  SubObjectPropertyOf(:s1 :t) SubObjectPropertyOf(:s2 :t)
  SubClassOf(:D1 :C) SubClassOf(:D2 :C) SubClassOf(:D3 :C)
  DisjointClasses(:D1 :D2 :D3 :P1)
  SubClassOf(:N ObjectMaxCardinality(2 :t :C))
  SubClassOf(:N ObjectSomeValuesFrom(:s1 :D1))
  SubClassOf(:N ObjectUnionOf(:B1 :B2))
  SubClassOf(:B1 ObjectSomeValuesFrom(:s2 :D2))
  SubClassOf(:B2 ObjectSomeValuesFrom(:s2 :D3))
  SubClassOf(:P1 :C)
  SubClassOf(:P1 ObjectSomeValuesFrom(ObjectInverseOf(:s1) :N))
  SubClassOf(:P2 ObjectSomeValuesFrom(:u :P1))
)
"#;
    check_all_routes("two_hop_pred_disj", two_hop, &["P1", "P2"], &[], &[]);

    let inv_atmost = r#"
Prefix(:=<http://example.org/r3#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/r3/r3_08_inv_atmost>
  Declaration(Class(:N)) Declaration(Class(:B1)) Declaration(Class(:B2))
  Declaration(Class(:C)) Declaration(Class(:D1)) Declaration(Class(:D2))
  Declaration(Class(:D3)) Declaration(Class(:ZZ_BadAnc))
  Declaration(ObjectProperty(:s1)) Declaration(ObjectProperty(:s2)) Declaration(ObjectProperty(:t))
  SubObjectPropertyOf(:s1 :t) SubObjectPropertyOf(:s2 :t)
  SubClassOf(:D1 :C) SubClassOf(:D2 :C) SubClassOf(:D3 :C)
  DisjointClasses(:D1 :D2) DisjointClasses(:D1 :D3)
  DisjointClasses(:ZZ_BadAnc :D1) DisjointClasses(:ZZ_BadAnc :D2) DisjointClasses(:ZZ_BadAnc :D3)
  SubClassOf(:N ObjectMaxCardinality(2 ObjectInverseOf(:t) :C))
  SubClassOf(:N ObjectSomeValuesFrom(ObjectInverseOf(:s1) :D1))
  SubClassOf(:N ObjectUnionOf(:B1 :B2))
  SubClassOf(:B1 ObjectSomeValuesFrom(ObjectInverseOf(:s2) :D2))
  SubClassOf(:B2 ObjectSomeValuesFrom(ObjectInverseOf(:s2) :D3))
  SubClassOf(:ZZ_BadAnc :C)
  SubClassOf(:ZZ_BadAnc ObjectSomeValuesFrom(:s1 :N))
)
"#;
    check_all_routes("r3_08_inv_atmost", inv_atmost, &["ZZ_BadAnc"], &[], &[]);
}

/// Differential-fuzz discovery `f_0023_card_disj`: symmetric super-role `:r1`
/// with `ObjectComplementOf(ObjectMinCardinality(2 :r1 :C7))` (`<=1 :r1 :C7`),
/// `ObjectPropertyDomain(:r0 :C6)`, `∃r0⁻.C6 <= C7`, and `=1 r0 C3` forces
/// `:C7 <= :C3` via merging the depth-2 successor back into the root.
/// Exposed (a) the `+1` vs `-1` sign bug in `has_tight_at_most_restriction` for
/// negated `CCATLEAST` and (b) freezing unabsorbed successors of a
/// `PRF_SATURATIONBLOCKINGCACHED` parent with `PRF_ANCESTORSATURATIONBLOCKINGCACHED`.
#[test]
fn fuzz_f0023_cached_parent_unabsorbed_successor_and_neg_min_tightness() {
    let ofn = r#"
Prefix(:=<http://example.org/a9#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Ontology(<http://example.org/a9/f_0023_card_disj>
  Declaration(Class(:C0)) Declaration(Class(:C1)) Declaration(Class(:C2))
  Declaration(Class(:C3)) Declaration(Class(:C4)) Declaration(Class(:C5))
  Declaration(Class(:C6)) Declaration(Class(:C7))
  Declaration(ObjectProperty(:r0)) Declaration(ObjectProperty(:r1))
  SubObjectPropertyOf(:r0 :r1)
  SubObjectPropertyOf(:r0 ObjectInverseOf(:r1))
  SymmetricObjectProperty(:r1)
  DisjointClasses(:C7 :C4)
  DisjointClasses(:C5 :C4)
  SubClassOf(:C7 ObjectExactCardinality(1 :r0 :C3))
  SubClassOf(:C7 ObjectComplementOf(ObjectMinCardinality(2 :r1 :C7)))
  SubClassOf(:C4 ObjectExactCardinality(3 :r1))
  SubClassOf(:C4 ObjectComplementOf(ObjectIntersectionOf(:C0 :C1)))
  SubClassOf(:C1 ObjectUnionOf(:C4 :C0 :C6))
  SubClassOf(:C7 ObjectUnionOf(:C5 :C7))
  SubClassOf(ObjectSomeValuesFrom(ObjectInverseOf(:r0) :C6) :C7)
  SubClassOf(:C2 :C2)
  ObjectPropertyDomain(:r0 :C6)
  SubClassOf(:C7 ObjectMaxCardinality(2 ObjectInverseOf(:r1) :C0))
  SubClassOf(:C1 ObjectSomeValuesFrom(:r1 :C6))
  SubClassOf(:C7 ObjectSomeValuesFrom(ObjectInverseOf(:r1) :C3))
)
"#;
    check_all_routes(
        "f_0023_card_disj",
        ofn,
        &[],
        &[("C7", "C3"), ("C7", "C6")],
        &[],
    );
}

/// Differential-fuzz discovery `f_0149_pred_focus`: baseline dropped
/// `:C0 <= :C2` and `:C0 <= :C3` when branch `:C4` violated `<=1 :r1`.
#[test]
fn fuzz_f0149_disjunction_branch_exceeds_atmost_on_probe() {
    let ofn = r#"
Prefix(:=<http://example.org/a9#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Ontology(<http://example.org/a9/f_0149_pred_focus>
  Declaration(Class(:C0)) Declaration(Class(:C1)) Declaration(Class(:C2))
  Declaration(Class(:C3)) Declaration(Class(:C4)) Declaration(Class(:C5))
  Declaration(Class(:C6))
  Declaration(ObjectProperty(:r0)) Declaration(ObjectProperty(:r1))
  SubObjectPropertyOf(:r0 :r1)
  SubObjectPropertyOf(ObjectInverseOf(:r0) :r1)
  DisjointClasses(:C0 :C6) DisjointClasses(:C1 :C2) DisjointClasses(:C1 :C0)
  DisjointClasses(:C4 :C2) DisjointClasses(:C1 :C3)
  SubClassOf(:C0 ObjectMaxCardinality(1 :r1))
  SubClassOf(:C0 ObjectSomeValuesFrom(:r0 :C5))
  SubClassOf(:C0 ObjectUnionOf(:C3 :C4))
  SubClassOf(:C3 ObjectSomeValuesFrom(:r0 :C5))
  SubClassOf(:C5 :C2)
  SubClassOf(:C4 ObjectSomeValuesFrom(:r0 :C3))
  SubClassOf(:C3 :C2)
  SubClassOf(:C4 ObjectSomeValuesFrom(:r0 :C4))
  SubClassOf(:C1 ObjectSomeValuesFrom(ObjectInverseOf(:r0) :C0))
  SubClassOf(:C1 :C2)
  DisjointClasses(:C1 :C4) DisjointClasses(:C1 :C5)
  SubClassOf(:C1 ObjectMinCardinality(2 ObjectInverseOf(:r0) :C3))
  SubClassOf(:C4 ObjectMinCardinality(2 ObjectInverseOf(:r1) :C3))
)
"#;
    check_all_routes(
        "f_0149_pred_focus",
        ofn,
        &["C1"],
        &[("C0", "C2"), ("C0", "C3"), ("C3", "C2"), ("C5", "C2")],
        &[],
    );
}
