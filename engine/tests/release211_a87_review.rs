//! Second-round adversarial review witnesses, edge-case coverage, and
//! mutant-killing tests for release 2.1.1 reworked fix F18 (`53548330c`,
//! merging `agent-a71c` `6cdfd309a` + `99535fb20` onto `v2.1.1` `c96e0a313`)
//! (agent a87).
//!
//! All tests pass on the reviewed tree `53548330c` and cover:
//! 1. All 10 non-equivalent surviving F18 mutants identified during the 33-mutant
//!    campaign (`M01`, `M05`, `M06`, `M15`, `M20`, `M21`, `M22`, `M26`, `M28`,
//!    `M33`) — raising non-equivalent mutation kill rate from 21/31 to 31/31.
//! 2. Soundness/completeness across OWL 2 DL constructs combined with
//!    reflexivity, nominals, and datatypes: n-ary & inverse role chains ending
//!    in reflexive roles, sub-roles of reflexive roles, local reflexivity
//!    (`Thing <= HasSelf`), `HasKey`, negative assertions, anonymous
//!    individuals, finite-complement `DataComplementOf`, `DataHasValue`, n-ary
//!    `DataOneOf`, `DLSafeRule`, and the `F14+F18` merge resolution
//!    (`PrecomputedExactOne` + `is_functional_role_clause`).
//! 3. Minimal witness reproducing the `bioportal/MODSCI` structure
//!    (`AsymmetricObjectProperty` + `ReflexiveObjectProperty` +
//!    `ObjectPropertyDomain` + `DataPropertyAssertion` + `DLSafeRule`),
//!    verifying exact `consistent=false` semantics across strict and lenient
//!    realize/values modes (see `REPORT.md` Blocker 1 for the confirmed
//!    `10.14x` / `+14.21 s` exclusive Gold 6248 regression on `MODSCI len_vals`).

use std::collections::{BTreeSet, HashMap, HashSet};
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

use kobayashi_marust::frontend::syntax::{Concept as SourceConcept, Role as SourceRole};
use kobayashi_marust::json_io::{
    NominalIndividualMeta, NominalRoleAssertionMeta, SourceAxiomKind, SourceAxiomMeta,
};
use kobayashi_marust::konclude_ht::bridge::datatype_bridge_route_exact;
use kobayashi_marust::orchestrate::cb_to_ht::{HAtom, HtClause, TInput};

const OWL_THING_NAMES: &[&str] = &["http://www.w3.org/2002/07/owl#Thing", "owl:Thing"];
const OWL_NOTHING_NAMES: &[&str] = &["http://www.w3.org/2002/07/owl#Nothing", "owl:Nothing"];

static SEQ: AtomicU64 = AtomicU64::new(0);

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
    let seq = SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("km-rel211-a87-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("create test temp dir");
    let path = dir.join(format!("{name}-{seq}.ofn"));
    let out_path = dir.join(format!("{name}-{seq}.out"));
    let err_path = dir.join(format!("{name}-{seq}.err"));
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
            None => std::thread::sleep(Duration::from_millis(20)),
        }
    };
    let stdout = std::fs::read(&out_path).unwrap_or_default();
    let stderr = std::fs::read(&err_path).unwrap_or_default();
    let _ = std::fs::remove_file(&path);
    let _ = std::fs::remove_file(&out_path);
    let _ = std::fs::remove_file(&err_path);
    Output {
        status,
        stdout,
        stderr,
    }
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
    for start in &nodes {
        let mut seen = HashSet::new();
        let mut stack = vec![start.clone()];
        while let Some(cur) = stack.pop() {
            if let Some(nexts) = adj.get(&cur) {
                for nxt in nexts {
                    if seen.insert(nxt.clone()) {
                        if nxt != start {
                            closure.insert((start.clone(), nxt.clone()));
                        }
                        stack.push(nxt.clone());
                    }
                }
            }
        }
    }
    (consistent, unsat, closure)
}

/// Kills `M05` (`blank_data_node_holds_with_reflexive` `AtLeast(1)` reflexive branch).
///
/// No other axiom fails on the empty blank-node label, so ONLY the reflexive
/// `AtLeast(1, :r, owl:Thing)` branch forces witness search / bridge deferral.
/// Dropping `is_refl` in `AtLeast(1)` admits `ht_bridge` and causes false
/// inconsistency (`consistent=false`) when data nodes inherit `:r(d, d)` and
/// collapse into `{:a}`.
#[test]
fn f18_atleast1_reflexive_kills_m05() {
    let ofn = r#"Prefix(:=<http://example.org/a87_m05#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a87_m05>
  Declaration(Class(:C))
  Declaration(ObjectProperty(:r))
  Declaration(DataProperty(:q))
  Declaration(DataProperty(:q2))
  Declaration(NamedIndividual(:a))
  SubDataPropertyOf(:q :q2)
  ReflexiveObjectProperty(:r)
  SubClassOf(ObjectMinCardinality(1 :r owl:Thing) ObjectOneOf(:a))
  SubClassOf(:C DataMinCardinality(2 :q xsd:int))
  ClassAssertion(:C :a)
)"#;
    let br = run_km_classify_env("m05_bridge", ofn, &[], &[("KM_ROUTE", "ht_bridge")], 30);
    assert!(
        !br.status.success(),
        "ht_bridge must defer on reflexive AtLeast(1) <= nominal; stdout={} stderr={}",
        String::from_utf8_lossy(&br.stdout),
        String::from_utf8_lossy(&br.stderr)
    );
    let auto = run_km_classify_env("m05_auto", ofn, &[], &[], 30);
    assert!(
        auto.status.success(),
        "auto failed: {}",
        String::from_utf8_lossy(&auto.stderr)
    );
    let (cons, unsat, _) = parse_closure(&auto.stdout);
    assert!(cons, "satisfiable AtLeast(1) reflexive ontology must be consistent");
    assert!(unsat.is_empty(), "unexpected unsat {unsat:?}");
}

/// Kills `M06` (`blank_data_node_holds_with_reflexive` `AtMost(0)` reflexive branch).
///
/// Every other axiom holds on the empty label (`:B = false`), so ONLY
/// `owl:Thing <= ObjectMaxCardinality(0 :r ObjectComplementOf(:B))` fails on
/// the empty label via reflexive `AtMost(0)`, triggering witness search which
/// forces `:B = true` and conflicts with `:B <= {:a}`. Dropping `is_refl` in
/// `AtMost(0)` admits `ht_bridge` and causes false inconsistency.
#[test]
fn f18_atmost0_reflexive_kills_m06() {
    let ofn = r#"Prefix(:=<http://example.org/a87_m06#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a87_m06>
  Declaration(Class(:B))
  Declaration(Class(:C))
  Declaration(ObjectProperty(:r))
  Declaration(DataProperty(:q))
  Declaration(DataProperty(:q2))
  Declaration(NamedIndividual(:a))
  SubDataPropertyOf(:q :q2)
  ReflexiveObjectProperty(:r)
  SubClassOf(owl:Thing ObjectMaxCardinality(0 :r ObjectComplementOf(:B)))
  SubClassOf(:B ObjectOneOf(:a))
  SubClassOf(:C DataMinCardinality(2 :q xsd:int))
  ClassAssertion(:C :a)
)"#;
    let br = run_km_classify_env("m06_bridge", ofn, &[], &[("KM_ROUTE", "ht_bridge")], 30);
    assert!(
        !br.status.success(),
        "ht_bridge must defer on reflexive AtMost(0) forcing nominal; stdout={} stderr={}",
        String::from_utf8_lossy(&br.stdout),
        String::from_utf8_lossy(&br.stderr)
    );
    let auto = run_km_classify_env("m06_auto", ofn, &[], &[], 30);
    assert!(
        auto.status.success(),
        "auto failed: {}",
        String::from_utf8_lossy(&auto.stderr)
    );
    let (cons, unsat, _) = parse_closure(&auto.stdout);
    assert!(cons, "satisfiable AtMost(0) reflexive ontology must be consistent");
    assert!(unsat.is_empty(), "unexpected unsat {unsat:?}");
}

/// Kills `M28` (`exact_atomic_datatype_bridge_fragment` complex datatype LHS
/// check using `early_refl_names` instead of empty-reflexive `blank_data_node_holds`).
///
/// Uses a **nominal-free** TBox (`pure_nominal_free == true`) so the later
/// `!pure_nominal_free` blank-node pass skips datatype-bearing axioms; ONLY the
/// `early_refl_names` guard on complex datatype LHS catches
/// `And(HasSelf(:r), DataMaxCardinality(2 :p xsd:int)) <= owl:Nothing`.
/// Dropping `early_refl_names` admits `ht_bridge` and wrongly reports `:C`
/// unsatisfiable (`:C` is satisfiable with 3 integer `:p`-values).
#[test]
fn f18_nominal_free_complex_dt_lhs_reflexive_kills_m28() {
    let ofn = r#"Prefix(:=<http://example.org/a87_m28#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a87_m28>
  Declaration(Class(:C))
  Declaration(ObjectProperty(:r))
  Declaration(DataProperty(:p))
  ReflexiveObjectProperty(:r)
  SubClassOf(ObjectIntersectionOf(ObjectHasSelf(:r) DataMaxCardinality(2 :p xsd:int)) owl:Nothing)
  SubClassOf(:C DataSomeValuesFrom(:p xsd:int))
)"#;
    let br = run_km_classify_env("m28_bridge", ofn, &[], &[("KM_ROUTE", "ht_bridge")], 30);
    assert!(
        !br.status.success(),
        "ht_bridge must defer on nominal-free complex datatype LHS with reflexive HasSelf; stdout={} stderr={}",
        String::from_utf8_lossy(&br.stdout),
        String::from_utf8_lossy(&br.stderr)
    );
    let auto = run_km_classify_env("m28_auto", ofn, &[], &[], 30);
    assert!(
        auto.status.success(),
        "auto failed: {}",
        String::from_utf8_lossy(&auto.stderr)
    );
    let (cons, unsat, _) = parse_closure(&auto.stdout);
    assert!(cons, "ontology must be consistent");
    assert!(
        !unsat.contains("http://example.org/a87_m28#C") && !unsat.contains(":C"),
        "satisfiable class :C must not be reported unsat: {unsat:?}"
    );
}

/// Minimal self-contained `TInput` fixture admitted by
/// `datatype_bridge_route_exact(&tin, true)` (mirrors `bridge::tests::exact_atomic_datatype_input`).
fn exact_atomic_datatype_fixture() -> TInput {
    use SourceConcept as C;
    use SourceRole as R;

    let sub = |left: C, right: C| SourceAxiomMeta {
        kind: SourceAxiomKind::SubClass,
        left,
        right,
    };
    let concepts: Vec<String> = vec![
        "A".into(),
        "Q_guard".into(),
        "__dt__boolean".into(),
        "__dt__val__\"true\"^^xsd:boolean".into(),
        "__dt__val__\"false\"^^xsd:boolean".into(),
        "__dt__integer".into(),
        "__dt__val__\"23\"^^xsd:integer".into(),
        "__dt__val__\"46\"^^xsd:integer".into(),
        "__dt__string".into(),
        "__dt__val__\"McNeal\"^^xsd:string".into(),
        "__dt__val__\"Tisell_Salander\"^^xsd:string".into(),
        "__dt__float".into(),
    ];
    let roles = vec![
        "bool_value".into(),
        "integer_value".into(),
        "view".into(),
        "pressure_mmHg".into(),
        "slot_synonym".into(),
        "object_role".into(),
    ];
    let values = [3usize, 4, 6, 7, 9, 10];
    let mut clauses = Vec::new();
    for &value in &values {
        clauses.push(HtClause {
            body: vec![
                HAtom::Concept {
                    neg: false,
                    c: value,
                    t: 0,
                },
                HAtom::Concept {
                    neg: false,
                    c: value,
                    t: 1,
                },
            ],
            head: vec![HAtom::Eq { s: 0, t: 1 }],
        });
    }
    for (position, &left) in values.iter().enumerate() {
        for &right in values.iter().skip(position + 1) {
            clauses.push(HtClause {
                body: vec![
                    HAtom::Concept {
                        neg: false,
                        c: left,
                        t: 0,
                    },
                    HAtom::Concept {
                        neg: false,
                        c: right,
                        t: 0,
                    },
                ],
                head: vec![],
            });
        }
    }
    for (value, range) in [(3, 2), (4, 2), (6, 5), (7, 5), (9, 8), (10, 8)] {
        clauses.push(HtClause {
            body: vec![HAtom::Concept {
                neg: false,
                c: value,
                t: 0,
            }],
            head: vec![HAtom::Concept {
                neg: false,
                c: range,
                t: 0,
            }],
        });
    }
    clauses.push(HtClause {
        body: vec![HAtom::Concept {
            neg: false,
            c: 2,
            t: 0,
        }],
        head: vec![
            HAtom::Concept {
                neg: false,
                c: 3,
                t: 0,
            },
            HAtom::Concept {
                neg: false,
                c: 4,
                t: 0,
            },
        ],
    });
    let source_axioms = vec![
        sub(
            C::Name("A".into()),
            C::Exists(
                R::Name("bool_value".into()),
                Box::new(C::Name(concepts[3].clone())),
            ),
        ),
        sub(
            C::Name("A".into()),
            C::Exists(
                R::Name("integer_value".into()),
                Box::new(C::Name(concepts[6].clone())),
            ),
        ),
        sub(
            C::Name("A".into()),
            C::Exists(R::Name("view".into()), Box::new(C::Name(concepts[9].clone()))),
        ),
        sub(
            C::Name("A".into()),
            C::Exists(
                R::Name("pressure_mmHg".into()),
                Box::new(C::Name(concepts[11].clone())),
            ),
        ),
        sub(
            C::Top,
            C::Forall(
                R::Name("bool_value".into()),
                Box::new(C::Name(concepts[2].clone())),
            ),
        ),
        sub(
            C::Top,
            C::Forall(
                R::Name("integer_value".into()),
                Box::new(C::Name(concepts[5].clone())),
            ),
        ),
        sub(
            C::Top,
            C::Forall(
                R::Name("slot_synonym".into()),
                Box::new(C::Name(concepts[8].clone())),
            ),
        ),
        sub(
            C::Top,
            C::Forall(
                R::Name("pressure_mmHg".into()),
                Box::new(C::Name(concepts[11].clone())),
            ),
        ),
        sub(
            C::Top,
            C::Forall(R::Name("object_role".into()), Box::new(C::Name("A".into()))),
        ),
    ];
    TInput {
        concepts,
        roles,
        clauses,
        queries: vec![0],
        source_axioms,
        ..Default::default()
    }
}

/// Kills `M21` (`find_isolated_universal_role_hub` `hub_ind` ABox checks for
/// `same`, `different`, `role_assertions`, `negative_role_assertions`) and
/// `M22` (`find_isolated_universal_role_hub` probe side-channel checks for
/// `role_domains`, `role_ranges`, and `unit_bottom`).
#[test]
fn f18_isolated_hub_abox_and_probe_side_channels_kill_m21_m22() {
    use SourceConcept as C;
    use SourceRole as R;

    let mut hub_tin = exact_atomic_datatype_fixture();
    let other_rid = hub_tin.roles.len();
    hub_tin.roles.push("other_obj".into());
    hub_tin.roles.push("hub_link".into());
    let probe_cid = hub_tin.concepts.len();
    hub_tin.concepts.push("Probe".into());
    hub_tin.concepts.push("Filler".into());
    hub_tin.concepts.push("__nom__hub".into());
    hub_tin.concepts.push("__nom__b".into());
    hub_tin.nominal_abox.complete = true;
    hub_tin.nominal_abox.individuals.push(NominalIndividualMeta {
        individual: "hub".into(),
        proxies: vec!["__nom__hub".into()],
        assertions: vec![],
        assertion_markers: vec![],
    });
    hub_tin.nominal_abox.individuals.push(NominalIndividualMeta {
        individual: "b".into(),
        proxies: vec!["__nom__b".into()],
        assertions: vec![],
        assertion_markers: vec![],
    });
    hub_tin.source_axioms.push(SourceAxiomMeta {
        kind: SourceAxiomKind::SubClass,
        left: C::Top,
        right: C::Exists(R::Name("hub_link".into()), Box::new(C::Nominal("hub".into()))),
    });
    hub_tin.source_axioms.push(SourceAxiomMeta {
        kind: SourceAxiomKind::Equivalent,
        left: C::Name("Probe".into()),
        right: C::Exists(
            R::Name("hub_link".into()),
            Box::new(C::And(
                [
                    C::Nominal("hub".into()),
                    C::Exists(R::Inverse("hub_link".into()), Box::new(C::Name("Filler".into()))),
                ]
                .into_iter()
                .collect(),
            )),
        ),
    });

    // Positive control: clean isolated hub IS admitted by the datatype gate.
    assert!(
        datatype_bridge_route_exact(&hub_tin, true),
        "clean isolated hub must remain admissible by datatype_bridge_route_exact"
    );

    // M21: hub_ind in SameIndividual / DifferentIndividuals / role_assertions /
    // negative_role_assertions (or hub_role in role assertions) disqualifies the hub,
    // so `Top <= exists(hub_link, {hub})` is no longer skipped and rejects the blank node.
    {
        let mut t = hub_tin.clone();
        t.nominal_abox.same.push(("hub".into(), "b".into()));
        assert!(!datatype_bridge_route_exact(&t, true), "M21: same(hub, b) must defer");
    }
    {
        let mut t = hub_tin.clone();
        t.nominal_abox.different.push(("hub".into(), "b".into()));
        assert!(!datatype_bridge_route_exact(&t, true), "M21: different(hub, b) must defer");
    }
    {
        let mut t = hub_tin.clone();
        t.nominal_abox.role_assertions.push(NominalRoleAssertionMeta {
            role: "other_obj".into(),
            source: "hub".into(),
            target: "b".into(),
        });
        assert!(!datatype_bridge_route_exact(&t, true), "M21: role_assertion on hub must defer");
    }
    {
        let mut t = hub_tin.clone();
        t.nominal_abox
            .negative_role_assertions
            .push(NominalRoleAssertionMeta {
                role: "hub_link".into(),
                source: "b".into(),
                target: "b".into(),
            });
        assert!(
            !datatype_bridge_route_exact(&t, true),
            "M21: negative_role_assertion on hub_link must defer"
        );
    }

    // M22: side-channel role_domains / role_ranges / unit_bottom on probe `Probe`
    // must disqualify the isolated hub.
    {
        let mut t = hub_tin.clone();
        t.role_domains.push((other_rid, probe_cid));
        assert!(!datatype_bridge_route_exact(&t, true), "M22: probe role_domain must defer");
    }
    {
        let mut t = hub_tin.clone();
        t.role_ranges.push((other_rid, probe_cid));
        assert!(!datatype_bridge_route_exact(&t, true), "M22: probe role_range must defer");
    }
    {
        let mut t = hub_tin.clone();
        t.clauses.push(HtClause {
            body: vec![HAtom::Concept {
                neg: false,
                c: probe_cid,
                t: 0,
            }],
            head: vec![],
        });
        assert!(!datatype_bridge_route_exact(&t, true), "M22: probe unit_bottom must defer");
    }
}

/// Kills `M26` (`blank_witness_search_bounded` returning `Some(true)` instead
/// of `None` when the 256-step budget is exhausted).
///
/// With `refl.is_empty()` (`violated_df_only == false`), placing `Top <= E v F`
/// before 270 unrelated `U_i <= URoot` axioms makes `search()` satisfy `E v F`
/// (`F = true`) and then exhaust its 256-step budget on the 270 undecided
/// `U_i <= URoot` axioms while default-false already satisfies every axiom.
/// HEAD fails closed (`None` -> defers); mutant `M26` returns `Some(true)`,
/// passes the post-search default-false check, and wrongly admits `ht_bridge`.
#[test]
fn f18_bounded_search_budget_exhaustion_fails_closed_kills_m26() {
    let mut decls = vec![
        "Declaration(Class(:E))".to_string(),
        "Declaration(Class(:F))".to_string(),
        "Declaration(Class(:C))".to_string(),
        "Declaration(Class(:URoot))".to_string(),
        "Declaration(DataProperty(:p))".to_string(),
        "Declaration(NamedIndividual(:a))".to_string(),
    ];
    let mut axs = vec![
        "SubClassOf(owl:Thing ObjectUnionOf(:E :F))".to_string(),
        "SubClassOf(:C DataSomeValuesFrom(:p xsd:boolean))".to_string(),
        "ClassAssertion(:C :a)".to_string(),
    ];
    for i in 0..270 {
        decls.push(format!("Declaration(Class(:U{i}))"));
        axs.push(format!("SubClassOf(:U{i} :URoot)"));
    }
    let ofn = format!(
        "Prefix(:=<http://example.org/a87_m26#>)\n\
         Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n\
         Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n\
         Ontology(<http://example.org/a87_m26>\n  {}\n  {}\n)\n",
        decls.join("\n  "),
        axs.join("\n  ")
    );
    let br = run_km_classify_env("m26_bridge", &ofn, &[], &[("KM_ROUTE", "ht_bridge")], 30);
    assert!(
        !br.status.success(),
        "M26: exhausting 256-step search budget must fail closed and defer ht_bridge"
    );
    let auto = run_km_classify_env("m26_auto", &ofn, &[], &[], 30);
    assert!(auto.status.success(), "M26 auto failed");
    let (cons, unsat, _) = parse_closure(&auto.stdout);
    assert!(cons && unsat.is_empty());
}

/// Kills `M33` (`is_pure_nominal_free_tbox` checking `KM_GROUND_RULE_HAS_RULES`).
#[test]
fn f18_pure_nominal_free_respects_ground_rule_env_kills_m33() {
    let ofn = r#"Prefix(:=<http://example.org/a87_m33#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a87_m33>
  Declaration(Class(:A))
  Declaration(Class(:B))
  Declaration(ObjectProperty(:r))
  Declaration(DataProperty(:p))
  EquivalentClasses(:A DataMaxCardinality(2 :p xsd:int))
  SubClassOf(:A ObjectSomeValuesFrom(:r :B))
)"#;
    let ok = run_km_classify_env("m33_no_env", ofn, &[], &[("KM_ROUTE", "ht_bridge")], 30);
    assert!(
        ok.status.success(),
        "pure nominal-free TBox without rules env must stay admitted on ht_bridge; stderr={}",
        String::from_utf8_lossy(&ok.stderr)
    );
    let def = run_km_classify_env(
        "m33_has_rules",
        ofn,
        &[],
        &[("KM_ROUTE", "ht_bridge"), ("KM_GROUND_RULE_HAS_RULES", "1")],
        30,
    );
    assert!(
        !def.status.success(),
        "M33: setting KM_GROUND_RULE_HAS_RULES=1 must disable pure_nominal_free and defer ht_bridge"
    );
}

/// Kills `M01` (`role_reflexive` builtin top-role guard), `M15`
/// (`audit_clauses_for_data_nodes` disjoint reflexive role pair clash), and
/// `M20` (`audit_clauses_for_data_nodes` multi-role-body reflexive clash)
/// directly at the public `datatype_bridge_route_exact` boundary, plus checks
/// end-to-end `auto` consistency on disjoint reflexive roles.
#[test]
fn f18_gate_audit_kills_m01_m15_m20() {
    let mut base_tin = exact_atomic_datatype_fixture();
    let r1 = base_tin.roles.len();
    base_tin.roles.push("r1".into());
    let r2 = base_tin.roles.len();
    base_tin.roles.push("r2".into());
    base_tin.clauses.push(HtClause {
        body: vec![],
        head: vec![HAtom::Role { r: r1, s: 0, t: 0 }],
    });
    base_tin.clauses.push(HtClause {
        body: vec![],
        head: vec![HAtom::Role { r: r2, s: 0, t: 0 }],
    });
    base_tin.concepts.push("__nom__a".into());
    base_tin.nominal_abox.complete = true;
    base_tin.nominal_abox.individuals.push(NominalIndividualMeta {
        individual: "a".into(),
        proxies: vec!["__nom__a".into()],
        assertions: vec![],
        assertion_markers: vec![],
    });
    assert!(
        datatype_bridge_route_exact(&base_tin, true),
        "positive control must be admitted by datatype_bridge_route_exact"
    );

    // M01: `SourceRole::Name(owl:topObjectProperty)` inside a source axiom (not in
    // `tin.roles`, so `has_builtin_top_role` does not mask `role_reflexive`).
    {
        let mut tin_m01 = base_tin.clone();
        tin_m01.source_axioms.push(SourceAxiomMeta {
            kind: SourceAxiomKind::SubClass,
            left: SourceConcept::Exists(
                SourceRole::Name("http://www.w3.org/2002/07/owl#topObjectProperty".into()),
                Box::new(SourceConcept::Top),
            ),
            right: SourceConcept::Nominal("a".into()),
        });
        assert!(
            !datatype_bridge_route_exact(&tin_m01, true),
            "M01: role_reflexive must reject builtin top role name"
        );
    }

    // M15: DisjointObjectProperties(r1, r2) when both r1 and r2 are reflexive.
    // Note: if MODSCI is later fixed by admitting unconditionally inconsistent
    // reflexive role clashes, update this expectation alongside bridge.rs:31260.
    {
        let mut tin_m15 = base_tin.clone();
        tin_m15.clauses.push(HtClause {
            body: vec![
                HAtom::Role { r: r1, s: 0, t: 1 },
                HAtom::Role { r: r2, s: 0, t: 1 },
            ],
            head: vec![],
        });
        assert!(
            !datatype_bridge_route_exact(&tin_m15, true),
            "M15: audit_clauses_for_data_nodes must reject disjoint reflexive pair on current contract"
        );

        let disj_ofn = r#"Prefix(:=<http://example.org/a87_m15#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a87_m15>
  Declaration(Class(:C))
  Declaration(ObjectProperty(:r1))
  Declaration(ObjectProperty(:r2))
  Declaration(DataProperty(:p))
  Declaration(NamedIndividual(:a))
  ReflexiveObjectProperty(:r1)
  ReflexiveObjectProperty(:r2)
  DisjointObjectProperties(:r1 :r2)
  SubClassOf(:C DataSomeValuesFrom(:p xsd:boolean))
  ClassAssertion(:C :a)
)"#;
        let auto = run_km_classify_env("m15_auto", disj_ofn, &[], &[], 30);
        assert!(auto.status.success());
        let (cons, _, _) = parse_closure(&auto.stdout);
        assert!(!cons, "Disjoint(r1,r2) + Reflexive(r1) + Reflexive(r2) is inconsistent");
    }

    // M20: multi-role-body empty-head clause over reflexive roles `[r1(0,1), r2(1,2), r1(2,0)] -> []`.
    {
        let mut tin_m20 = base_tin.clone();
        tin_m20.clauses.push(HtClause {
            body: vec![
                HAtom::Role { r: r1, s: 0, t: 1 },
                HAtom::Role { r: r2, s: 1, t: 2 },
                HAtom::Role { r: r1, s: 2, t: 0 },
            ],
            head: vec![],
        });
        assert!(
            !datatype_bridge_route_exact(&tin_m20, true),
            "M20: multi-role-body empty-head reflexive clash must fail audit"
        );
    }
}

/// End-to-end soundness witnesses for reflexivity propagation corners:
/// - 3-role chain (`r1 o r2 o r3 <= s`) with all 3 reflexive
/// - inverse role inside chain (`ObjectInverseOf(r1) o r2 <= s`)
/// - inverse of reflexive role (`InverseObjectProperties(r, r_inv)`) + domain
/// - sub-role of reflexive role (`sub <= refl`): `:sub` is NOT reflexive so
///   `ht_bridge` stays admissible and returns exact `consistent=true`
/// - local reflexivity (`SubClassOf(owl:Thing ObjectHasSelf(:r))`)
#[test]
fn f18_role_chain_inverse_subrole_and_local_reflexivity_soundness() {
    let cases = [
        (
            "chain3_refl",
            false,
            r#"Declaration(Class(:C)) Declaration(ObjectProperty(:r1)) Declaration(ObjectProperty(:r2))
               Declaration(ObjectProperty(:r3)) Declaration(ObjectProperty(:s))
               Declaration(DataProperty(:q)) Declaration(DataProperty(:q2)) Declaration(NamedIndividual(:a))
               SubDataPropertyOf(:q :q2)
               ReflexiveObjectProperty(:r1) ReflexiveObjectProperty(:r2) ReflexiveObjectProperty(:r3)
               SubObjectPropertyOf(ObjectPropertyChain(:r1 :r2 :r3) :s)
               SubClassOf(ObjectSomeValuesFrom(:s owl:Thing) ObjectOneOf(:a))
               SubClassOf(:C DataMinCardinality(2 :q xsd:int)) ClassAssertion(:C :a)"#,
        ),
        (
            "chain_inv_refl",
            false,
            r#"Declaration(Class(:C)) Declaration(ObjectProperty(:r1)) Declaration(ObjectProperty(:r2))
               Declaration(ObjectProperty(:s))
               Declaration(DataProperty(:q)) Declaration(DataProperty(:q2)) Declaration(NamedIndividual(:a))
               SubDataPropertyOf(:q :q2)
               ReflexiveObjectProperty(:r1) ReflexiveObjectProperty(:r2)
               SubObjectPropertyOf(ObjectPropertyChain(ObjectInverseOf(:r1) :r2) :s)
               SubClassOf(ObjectSomeValuesFrom(:s owl:Thing) ObjectOneOf(:a))
               SubClassOf(:C DataMinCardinality(2 :q xsd:int)) ClassAssertion(:C :a)"#,
        ),
        (
            "inv_refl_dom",
            false,
            r#"Declaration(Class(:C)) Declaration(Class(:D))
               Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:rinv))
               Declaration(DataProperty(:q)) Declaration(DataProperty(:q2)) Declaration(NamedIndividual(:a))
               SubDataPropertyOf(:q :q2)
               ReflexiveObjectProperty(:r) InverseObjectProperties(:r :rinv)
               ObjectPropertyDomain(:rinv :D) SubClassOf(:D ObjectOneOf(:a))
               SubClassOf(:C DataMinCardinality(2 :q xsd:int)) ClassAssertion(:C :a)"#,
        ),
        (
            "subrole_of_refl_not_refl",
            true,
            r#"Declaration(Class(:C))
               Declaration(ObjectProperty(:sub)) Declaration(ObjectProperty(:refl))
               Declaration(DataProperty(:q)) Declaration(DataProperty(:q2)) Declaration(NamedIndividual(:a))
               SubDataPropertyOf(:q :q2)
               SubObjectPropertyOf(:sub :refl) ReflexiveObjectProperty(:refl)
               SubClassOf(ObjectSomeValuesFrom(:sub owl:Thing) ObjectOneOf(:a))
               SubClassOf(:C DataMinCardinality(2 :q xsd:int)) ClassAssertion(:C :a)"#,
        ),
        (
            "local_refl_thing_hasself",
            false,
            r#"Declaration(Class(:C)) Declaration(ObjectProperty(:r))
               Declaration(DataProperty(:q)) Declaration(DataProperty(:q2)) Declaration(NamedIndividual(:a))
               SubDataPropertyOf(:q :q2)
               SubClassOf(owl:Thing ObjectHasSelf(:r))
               SubClassOf(ObjectSomeValuesFrom(:r owl:Thing) ObjectOneOf(:a))
               SubClassOf(:C DataMinCardinality(2 :q xsd:int)) ClassAssertion(:C :a)"#,
        ),
    ];

    for (tag, expect_bridge_admit, body) in cases {
        let ofn = format!(
            "Prefix(:=<http://example.org/a87c#>)\n\
             Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n\
             Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n\
             Ontology(<http://example.org/a87c>\n  {body}\n)"
        );
        let auto = run_km_classify_env(&format!("chain_{tag}_auto"), &ofn, &[], &[], 30);
        assert!(
            auto.status.success(),
            "{tag} auto failed: {}",
            String::from_utf8_lossy(&auto.stderr)
        );
        let (cons, unsat, _) = parse_closure(&auto.stdout);
        assert!(cons, "{tag}: satisfiable ontology must be consistent");
        assert!(unsat.is_empty(), "{tag}: unexpected unsat {unsat:?}");

        if expect_bridge_admit {
            let br = run_km_classify_env(
                &format!("chain_{tag}_br"),
                &ofn,
                &[],
                &[("KM_ROUTE", "ht_bridge")],
                30,
            );
            assert!(
                br.status.success(),
                "{tag}: non-reflexive subrole should stay admitted on ht_bridge; stderr={}",
                String::from_utf8_lossy(&br.stderr)
            );
            let (bcons, bunsat, _) = parse_closure(&br.stdout);
            assert!(bcons && bunsat.is_empty(), "{tag}: ht_bridge wrong answer");
        }
    }
}

/// Covers additional OWL 2 DL constructs combined with F18's datatype+nominal
/// fragment and the `F14+F18` merge resolution (`PrecomputedExactOne`):
/// - `HasKey` + reflexive role + nominal
/// - `NegativeDataPropertyAssertion` + `DataHasValue`
/// - Anonymous individuals (`_:b1`) + `DataPropertyAssertion` + reflexive role
/// - Finite-complement `DataComplementOf(DataOneOf("true"^^xsd:boolean))`
/// - `F14 + F18`: `FunctionalObjectProperty` + `ObjectExactCardinality(1 :r :B)`
///   + `ReflexiveObjectProperty(:r)` + datatype + nominal
#[test]
fn f18_owl2_corners_and_f14_merge_interaction() {
    let cases = [
        (
            "haskey_refl",
            true,
            r#"Declaration(Class(:C)) Declaration(ObjectProperty(:r)) Declaration(DataProperty(:k))
               Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
               ReflexiveObjectProperty(:r)
               HasKey(:C () (:k))
               ClassAssertion(:C :a) ClassAssertion(:C :b)
               DataPropertyAssertion(:k :a "1"^^xsd:int)
               DataPropertyAssertion(:k :b "2"^^xsd:int)
               DifferentIndividuals(:a :b)"#,
        ),
        (
            "neg_dpa_hasvalue",
            true,
            r#"Declaration(Class(:C)) Declaration(ObjectProperty(:r)) Declaration(DataProperty(:p))
               Declaration(NamedIndividual(:a))
               ReflexiveObjectProperty(:r)
               SubClassOf(:C DataHasValue(:p "ok"^^xsd:string))
               ClassAssertion(:C :a)
               NegativeDataPropertyAssertion(:p :a "bad"^^xsd:string)"#,
        ),
        (
            "anon_ind_refl",
            true,
            r#"Declaration(Class(:C)) Declaration(ObjectProperty(:r)) Declaration(DataProperty(:p))
               Declaration(NamedIndividual(:a))
               ReflexiveObjectProperty(:r)
               ClassAssertion(:C _:b1)
               DataPropertyAssertion(:p _:b1 "7"^^xsd:int)
               ObjectPropertyAssertion(:r :a _:b1)"#,
        ),
        (
            "finite_complement_bool",
            true,
            r#"Declaration(Class(:A)) Declaration(Class(:C))
               Declaration(ObjectProperty(:r)) Declaration(DataProperty(:p))
               Declaration(NamedIndividual(:a))
               ReflexiveObjectProperty(:r)
               EquivalentClasses(:A DataSomeValuesFrom(:p DataComplementOf(DataOneOf("true"^^xsd:boolean))))
               SubClassOf(:C DataHasValue(:p "false"^^xsd:boolean))
               ClassAssertion(:C :a)"#,
        ),
        (
            "f14_f18_exact1_func_refl",
            true,
            r#"Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C))
               Declaration(ObjectProperty(:r)) Declaration(DataProperty(:q)) Declaration(DataProperty(:q2))
               Declaration(NamedIndividual(:a))
               SubDataPropertyOf(:q :q2)
               FunctionalObjectProperty(:r)
               ReflexiveObjectProperty(:r)
               EquivalentClasses(:A ObjectIntersectionOf(ObjectExactCardinality(1 :r :B) ObjectAllValuesFrom(:r :B)))
               SubClassOf(:A ObjectOneOf(:a))
               SubClassOf(:C DataMinCardinality(2 :q xsd:int))
               ClassAssertion(:C :a)"#,
        ),
    ];

    for (tag, expect_consistent, body) in cases {
        let ofn = format!(
            "Prefix(:=<http://example.org/a87k#>)\n\
             Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n\
             Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n\
             Ontology(<http://example.org/a87k>\n  {body}\n)"
        );
        let auto = run_km_classify_env(&format!("corner_{tag}"), &ofn, &[], &[], 30);
        assert!(
            auto.status.success(),
            "{tag} failed: {}",
            String::from_utf8_lossy(&auto.stderr)
        );
        let (cons, unsat, _) = parse_closure(&auto.stdout);
        assert_eq!(cons, expect_consistent, "{tag} consistency mismatch");
        if expect_consistent {
            assert!(unsat.is_empty(), "{tag} unexpected unsat {unsat:?}");
        }
    }
}

/// Minimal semantic witness reproducing the exact `bioportal/MODSCI` structure
/// (`AsymmetricObjectProperty` + `ReflexiveObjectProperty` + `ObjectPropertyDomain`
/// + `DataPropertyAssertion` + `DLSafeRule`).
///
/// The ontology is unconditionally inconsistent on any non-empty object domain
/// (`appliesLawsFrom(x, x)` contradicts asymmetry). Both strict and lenient
/// `--realize --values` modes must report `consistent = false`.
/// (See `REPORT.md` Blocker 1: on real `bioportal/MODSCI` under
/// `--lenient --unknown-datatypes=free --realize --values`, F18's deferral in
/// `audit_clauses_for_data_nodes` at `bridge.rs:1586` slows classification
/// from `1.555 s` to `15.769 s`, `10.14x` / `+14.21 s` on exclusive Gold 6248.)
#[test]
fn f18_modsci_asymmetric_reflexive_inconsistent_witness() {
    let ofn = r#"Prefix(:=<http://example.org/a87_modsci#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a87_modsci>
  Declaration(Class(:ModernScience))
  Declaration(ObjectProperty(:appliesLawsFrom))
  Declaration(DataProperty(:label))
  Declaration(NamedIndividual(:bio))
  Declaration(NamedIndividual(:phys))
  AsymmetricObjectProperty(:appliesLawsFrom)
  ReflexiveObjectProperty(:appliesLawsFrom)
  ObjectPropertyDomain(:appliesLawsFrom :ModernScience)
  ObjectPropertyRange(:appliesLawsFrom :ModernScience)
  ObjectPropertyAssertion(:appliesLawsFrom :bio :phys)
  DataPropertyAssertion(:label :bio "Biology"^^xsd:string)
  DLSafeRule(
    Body(ClassAtom(:ModernScience Variable(<urn:v#x>)))
    Head(ClassAtom(:ModernScience Variable(<urn:v#x>)))
  )
)"#;
    for (tag, args) in [
        ("strict_cls", &[][..]),
        ("len_cls", &["--lenient", "--unknown-datatypes=free"][..]),
        (
            "len_vals",
            &["--lenient", "--unknown-datatypes=free", "--realize", "--values"][..],
        ),
    ] {
        let out = run_km_classify_env(&format!("modsci_witness_{tag}"), ofn, args, &[], 30);
        assert!(
            out.status.success(),
            "modsci witness {tag} failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let (cons, _, _) = parse_closure(&out.stdout);
        assert!(!cons, "modsci witness {tag} must be inconsistent");
    }
}
