//! Regression tests for GitHub issue 13 Part B: CB complementary-definer
//! elimination (`cb_emelim`) and intermediate Pred join pruning on pizza-like
//! cardinality + universal-over-union ontologies.
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

type Answer = (bool, BTreeSet<(String, String)>, BTreeSet<String>);

static SEQ: AtomicUsize = AtomicUsize::new(0);

fn short_name(raw: &str) -> String {
    let trimmed = raw.trim_start_matches('<').trim_end_matches('>');
    if let Some((_, local)) = trimmed.rsplit_once('#') {
        local.to_string()
    } else if let Some((_, local)) = trimmed.rsplit_once('/') {
        local.to_string()
    } else if let Some((_, local)) = trimmed.rsplit_once(':') {
        local.to_string()
    } else {
        trimmed.to_string()
    }
}

fn transitive_closure(
    edges: &[(String, String)],
    unsat: &BTreeSet<String>,
) -> BTreeSet<(String, String)> {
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
    (true, transitive_closure(&edges, &unsat), unsat)
}

fn classify_timed_env(
    ofn: &str,
    route: &str,
    extra_env: &[(&str, &str)],
    cap: Duration,
) -> (Answer, Duration) {
    let id = SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp = PathBuf::from(env!("CARGO_TARGET_TMPDIR"));
    let input_path = tmp.join(format!("issue13_cb_{}_{}.ofn", std::process::id(), id));
    let out_path = tmp.join(format!("issue13_cb_{}_{}.json", std::process::id(), id));
    let err_path = tmp.join(format!("issue13_cb_{}_{}.err", std::process::id(), id));
    std::fs::write(&input_path, ofn).unwrap();

    let mut cmd = Command::new(env!("CARGO_BIN_EXE_km"));
    for (k, _) in std::env::vars() {
        if k.starts_with("KM_") {
            cmd.env_remove(k);
        }
    }
    cmd.env("KM_THREADS", "1").env("KM_ROUTE", route);
    for &(k, v) in extra_env {
        cmd.env(k, v);
    }
    cmd.arg("classify")
        .arg(&input_path)
        .stdout(std::fs::File::create(&out_path).unwrap())
        .stderr(std::fs::File::create(&err_path).unwrap());

    let start = Instant::now();
    let mut child = cmd.spawn().expect("spawn km");
    let status = loop {
        if let Some(st) = child.try_wait().unwrap() {
            break Some(st);
        }
        if start.elapsed() >= cap {
            let _ = child.kill();
            let _ = child.wait();
            break None;
        }
        std::thread::sleep(Duration::from_millis(10));
    };
    let elapsed = start.elapsed();
    let stderr = std::fs::read_to_string(&err_path).unwrap_or_default();
    let ok = status.is_some_and(|s| s.success());
    let val: Option<serde_json::Value> = if ok {
        std::fs::read_to_string(&out_path)
            .ok()
            .and_then(|s| serde_json::from_str(&s).ok())
    } else {
        None
    };
    let _ = std::fs::remove_file(&input_path);
    let _ = std::fs::remove_file(&out_path);
    let _ = std::fs::remove_file(&err_path);
    assert!(ok, "route={route} failed or timed out ({elapsed:?}): {stderr}");
    (normalise(&val.expect("valid json")), elapsed)
}

fn classify_timed(ofn: &str, route: &str, cap: Duration) -> (Answer, Duration) {
    classify_timed_env(ofn, route, &[], cap)
}

const FIVE_OFN: &str = r#"
Prefix(p:=<http://www.co-ode.org/ontologies/pizza/pizza.owl#>)
Ontology(
Declaration(Class(p:CheeseTopping)) Declaration(Class(p:FishTopping)) Declaration(Class(p:FruitTopping))
Declaration(Class(p:HerbSpiceTopping)) Declaration(Class(p:InterestingPizza)) Declaration(Class(p:MeatTopping))
Declaration(Class(p:NutTopping)) Declaration(Class(p:Pizza)) Declaration(Class(p:PizzaTopping))
Declaration(Class(p:SauceTopping)) Declaration(Class(p:VegetableTopping)) Declaration(Class(p:VegetarianPizza))
Declaration(Class(p:VegetarianPizzaEquivalent1)) Declaration(Class(p:VegetarianPizzaEquivalent2))
Declaration(Class(p:VegetarianTopping)) Declaration(ObjectProperty(p:hasTopping))
Declaration(Class(<https://w3id.org/sulo/TimeInstant>))
EquivalentClasses(p:InterestingPizza ObjectIntersectionOf(p:Pizza ObjectMinCardinality(3 p:hasTopping)))
EquivalentClasses(p:VegetarianPizza ObjectIntersectionOf(p:Pizza ObjectComplementOf(ObjectSomeValuesFrom(p:hasTopping p:FishTopping)) ObjectComplementOf(ObjectSomeValuesFrom(p:hasTopping p:MeatTopping))))
EquivalentClasses(p:VegetarianPizzaEquivalent1 ObjectIntersectionOf(p:Pizza ObjectAllValuesFrom(p:hasTopping p:VegetarianTopping)))
EquivalentClasses(p:VegetarianPizzaEquivalent2 ObjectIntersectionOf(p:Pizza ObjectAllValuesFrom(p:hasTopping ObjectUnionOf(p:CheeseTopping p:FruitTopping p:HerbSpiceTopping p:NutTopping p:SauceTopping p:VegetableTopping))))
EquivalentClasses(p:VegetarianTopping ObjectIntersectionOf(p:PizzaTopping ObjectUnionOf(p:CheeseTopping p:FruitTopping p:HerbSpiceTopping p:NutTopping p:SauceTopping p:VegetableTopping)))
)
"#;

const SIX_OFN: &str = r#"
Prefix(p:=<http://www.co-ode.org/ontologies/pizza/pizza.owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
Declaration(Class(p:CheeseTopping)) Declaration(Class(p:FishTopping)) Declaration(Class(p:FruitTopping))
Declaration(Class(p:HerbSpiceTopping)) Declaration(Class(p:InterestingPizza)) Declaration(Class(p:MeatTopping))
Declaration(Class(p:NutTopping)) Declaration(Class(p:Pizza)) Declaration(Class(p:PizzaTopping))
Declaration(Class(p:SauceTopping)) Declaration(Class(p:VegetableTopping)) Declaration(Class(p:VegetarianPizza))
Declaration(Class(p:VegetarianPizzaEquivalent1)) Declaration(Class(p:VegetarianPizzaEquivalent2))
Declaration(Class(p:VegetarianTopping)) Declaration(ObjectProperty(p:hasTopping))
Declaration(Class(<https://w3id.org/sulo/TimeInstant>)) Declaration(DataProperty(<https://w3id.org/sulo/hasValue>))
EquivalentClasses(p:InterestingPizza ObjectIntersectionOf(p:Pizza ObjectMinCardinality(3 p:hasTopping)))
EquivalentClasses(p:VegetarianPizza ObjectIntersectionOf(p:Pizza ObjectComplementOf(ObjectSomeValuesFrom(p:hasTopping p:FishTopping)) ObjectComplementOf(ObjectSomeValuesFrom(p:hasTopping p:MeatTopping))))
EquivalentClasses(p:VegetarianPizzaEquivalent1 ObjectIntersectionOf(p:Pizza ObjectAllValuesFrom(p:hasTopping p:VegetarianTopping)))
EquivalentClasses(p:VegetarianPizzaEquivalent2 ObjectIntersectionOf(p:Pizza ObjectAllValuesFrom(p:hasTopping ObjectUnionOf(p:CheeseTopping p:FruitTopping p:HerbSpiceTopping p:NutTopping p:SauceTopping p:VegetableTopping))))
EquivalentClasses(p:VegetarianTopping ObjectIntersectionOf(p:PizzaTopping ObjectUnionOf(p:CheeseTopping p:FruitTopping p:HerbSpiceTopping p:NutTopping p:SauceTopping p:VegetableTopping)))
SubClassOf(<https://w3id.org/sulo/TimeInstant> DataAllValuesFrom(<https://w3id.org/sulo/hasValue> DataUnionOf(xsd:dateTime xsd:dateTimeStamp)))
)
"#;

fn expected_subs() -> BTreeSet<(String, String)> {
    [
        ("InterestingPizza", "Pizza"),
        ("VegetarianPizza", "Pizza"),
        ("VegetarianPizzaEquivalent1", "Pizza"),
        ("VegetarianPizzaEquivalent1", "VegetarianPizzaEquivalent2"),
        ("VegetarianPizzaEquivalent2", "Pizza"),
        ("VegetarianTopping", "PizzaTopping"),
    ]
    .into_iter()
    .map(|(a, b)| (a.to_string(), b.to_string()))
    .collect()
}

#[test]
fn five_and_six_axioms_fast_and_exact_on_all_cb_routes() {
    let expected = (true, expected_subs(), BTreeSet::new());
    for route in [
        "auto",
        "ht_bridge",
        "cb_plain1",
        "cb_absorb1",
        "cb_trigger1",
        "cb_portfolio16",
        "lean",
    ] {
        let (ans, elapsed) = classify_timed(FIVE_OFN, route, Duration::from_secs(10));
        assert_eq!(ans, expected, "five.ofn mismatch on route={route}");
        assert!(
            elapsed < Duration::from_secs(5),
            "five.ofn too slow on route={route}: {elapsed:?}"
        );
    }
    for route in ["auto", "ht_bridge", "cb_plain1", "cb_absorb1", "cb_trigger1", "lean"] {
        let (ans, elapsed) = classify_timed(SIX_OFN, route, Duration::from_secs(10));
        assert_eq!(ans, expected, "six.ofn mismatch on route={route}");
        assert!(
            elapsed < Duration::from_secs(5),
            "six.ofn too slow on route={route}: {elapsed:?}"
        );
    }
}

#[test]
fn pizza_like_atmost_and_negated_forall_match_across_ht_and_cb() {
    let ofn = r#"
Prefix(:=<http://example.org/p#>)
Ontology(
  Declaration(ObjectProperty(:r))
  Declaration(Class(:Base)) Declaration(Class(:T1)) Declaration(Class(:T2))
  Declaration(Class(:T3)) Declaration(Class(:T4)) Declaration(Class(:T5))
  Declaration(Class(:Bad)) Declaration(Class(:Simple)) Declaration(Class(:Rich))
  Declaration(Class(:Pure)) Declaration(Class(:Clash))
  DisjointClasses(:Bad :T1 :T2 :T3 :T4 :T5)

  EquivalentClasses(:Simple ObjectIntersectionOf(:Base ObjectMaxCardinality(2 :r)))
  EquivalentClasses(:Rich ObjectIntersectionOf(:Base ObjectMinCardinality(3 :r)))
  EquivalentClasses(:Pure ObjectIntersectionOf(:Base ObjectAllValuesFrom(:r ObjectUnionOf(:T1 :T2 :T3 :T4 :T5))))
  EquivalentClasses(:Clash ObjectIntersectionOf(:Simple :Rich))
  SubClassOf(:Pure ObjectComplementOf(ObjectSomeValuesFrom(:r :Bad)))
)
"#;
    let (ht, _) = classify_timed(ofn, "ht_bridge", Duration::from_secs(10));
    let (cb_plain, _) = classify_timed(ofn, "cb_plain1", Duration::from_secs(10));
    let (cb_absorb, _) = classify_timed(ofn, "cb_absorb1", Duration::from_secs(10));
    assert_eq!(ht, cb_plain, "cb_plain1 must match ht_bridge");
    assert_eq!(ht, cb_absorb, "cb_absorb1 must match ht_bridge");
    assert!(ht.0);
    assert!(ht.2.contains("Clash"), "Simple ∩ Rich must be unsatisfiable");
}

/// Kills M3B: directly exercises the `(Some(xa), Some(xb))` tie-breaker in
/// `cb_emelim::prepare` in both alphabetical orientations (`Q_1` vs `Q_2`),
/// verifying that the Skolem-emitter side (`fun_body_clauses > 0`) is always
/// the side eliminated regardless of lexical name order.
#[test]
fn cb_emelim_tiebreaker_prefers_eliminating_skolem_emitter() {
    use kobayashi_marust::json_io::{JAtom, JClause, JTerm};

    let vx = || JTerm::Var { name: "x".into() };
    let fx = || JTerm::Fun {
        function: "f_1".into(),
        arg: Box::new(vx()),
    };
    let conc = |c: &str, t: JTerm| JAtom::Concept {
        concept: c.into(),
        term: t,
    };
    let role = |r: &str, s: JTerm, t: JTerm| JAtom::Role {
        role: r.into(),
        source: s,
        target: t,
    };

    for (keep, elim) in [("Q_1", "Q_2"), ("Q_2", "Q_1")] {
        // Both sides are eligible (neither guards a role body): `keep` has 0
        // Fun-body clauses, while `elim` emits Skolem witnesses (`fun_body_clauses > 0`).
        let input = vec![
            JClause {
                body: vec![],
                head: vec![conc(keep, vx()), conc(elim, vx())],
            },
            JClause {
                body: vec![conc(keep, vx()), conc(elim, vx())],
                head: vec![],
            },
            JClause {
                body: vec![conc("http://ex/A", vx())],
                head: vec![conc(keep, vx())],
            },
            JClause {
                body: vec![conc(elim, vx())],
                head: vec![role("http://ex/r", vx(), fx())],
            },
            JClause {
                body: vec![conc(elim, vx())],
                head: vec![conc("http://ex/D", fx())],
            },
        ];
        let out = kobayashi_marust::cb_emelim::prepare(&input)
            .expect("pair must be eliminated");
        let mentions = |sym: &str| {
            out.iter().any(|cl| {
                cl.body.iter().chain(&cl.head).any(|a| {
                    matches!(a, JAtom::Concept { concept, .. } if concept == sym)
                })
            })
        };
        assert!(
            !mentions(elim),
            "Skolem-emitter side {elim} must be eliminated (keep={keep})"
        );
        assert!(
            mentions(keep),
            "non-Skolem side {keep} must be retained (elim={elim})"
        );
    }
}

/// Kills M3C: isolates intermediate `fwd_subsumed` pruning inside `engine.rs`
/// `pred_local` / `pred_from_neighbor_ordered` by setting `KM_NO_CB_EMELIM=1`
/// on a simultaneous AtMost + AtLeast + 4-way disjoint union witness. With
/// pruning this finishes in ~0.1 s; without pruning it blows up (>20 s).
#[test]
fn pred_join_pruning_keeps_simultaneous_card_and_union_fast() {
    let ofn = r#"
Prefix(:=<http://example.org/m3c#>)
Ontology(
  Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s))
  Declaration(Class(:P)) Declaration(Class(:Q)) Declaration(Class(:X)) Declaration(Class(:Y))
  Declaration(Class(:T1)) Declaration(Class(:T2)) Declaration(Class(:T3)) Declaration(Class(:T4))
  DisjointClasses(:T1 :T2 :T3 :T4)
  EquivalentClasses(:P ObjectIntersectionOf(ObjectAllValuesFrom(:r ObjectUnionOf(:T1 :T2)) ObjectMinCardinality(2 :r)))
  EquivalentClasses(:Q ObjectIntersectionOf(ObjectAllValuesFrom(:r ObjectUnionOf(:T2 :T3)) ObjectMaxCardinality(1 :r :T2)))
  EquivalentClasses(:X ObjectIntersectionOf(:P :Q ObjectAllValuesFrom(:r ObjectComplementOf(:T1))))
  EquivalentClasses(:Y ObjectIntersectionOf(ObjectAllValuesFrom(:s :X) ObjectSomeValuesFrom(:s ObjectIntersectionOf(:P :Q))))
  SubClassOf(:T1 ObjectSomeValuesFrom(:s :T2))
  SubClassOf(:T2 ObjectAllValuesFrom(:s ObjectUnionOf(:T3 :T4)))
)
"#;
    let (ht, _) = classify_timed(ofn, "ht_bridge", Duration::from_secs(10));
    let (cb, elapsed) = classify_timed_env(
        ofn,
        "cb_plain1",
        &[("KM_NO_CB_EMELIM", "1")],
        Duration::from_secs(5),
    );
    assert_eq!(cb, ht, "cb_plain1 (no cb_emelim) must match ht_bridge");
    assert!(
        elapsed < Duration::from_secs(5),
        "Pred join pruning stress exceeded 5s cap: {elapsed:?}"
    );
}
