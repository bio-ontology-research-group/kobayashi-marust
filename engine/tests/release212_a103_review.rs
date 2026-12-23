//! Independent adversarial review tests for agent a94's BIPON commits
//! (`a1fa18d89..f3b7a5b77`, commits `98278d66c` and `f3b7a5b77`), authored by
//! agent a103.
//!
//! Active tests verify invariants across native DL-safe rule execution, DDB
//! merge-chain dependency tracking, detached consistency-leaf cache/index
//! isolation, retained-base `AtMost` deferral, fail-closed non-simple head-role
//! guards, and `idle_rules` forced-nominal-edge fast decline, killing surviving
//! mutants left uncovered by `release212_a94` and `rule_taxonomy_nominal`.
//!
//! Confirmed production defects on `f3b7a5b77` are recorded at the bottom under
//! `#[ignore = "CONFIRMED DEFECT on f3b7a5b77 ..."]` so default test runs stay
//! green for mutation verification while `-- --ignored` reproduces every defect.

use std::collections::{BTreeSet, HashMap, HashSet};
use std::process::{Command, Output, Stdio};
use std::time::{Duration, Instant};

const OWL_THING_NAMES: &[&str] = &["http://www.w3.org/2002/07/owl#Thing", "owl:Thing"];
const OWL_NOTHING_NAMES: &[&str] = &["http://www.w3.org/2002/07/owl#Nothing", "owl:Nothing"];

const HDR: &str = "\
Prefix(:=<http://example.org/a103#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a103/test>
";

fn wrap(body: &str) -> String {
    format!("{HDR}{body}\n)\n")
}

fn is_top_or_bot(s: &str) -> bool {
    OWL_THING_NAMES.contains(&s) || OWL_NOTHING_NAMES.contains(&s)
}

fn short_name(iri: &str) -> String {
    let s = iri.trim().trim_start_matches('<').trim_end_matches('>');
    if let Some(rest) = s.strip_prefix("http://example.org/a103#") {
        format!(":{rest}")
    } else {
        s.to_string()
    }
}

fn run_km(name: &str, ofn: &str, extra_args: &[&str], extra_env: &[(&str, &str)]) -> Output {
    let dir = std::env::temp_dir().join(format!("km-rel212-a103-{}", std::process::id()));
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

fn check_native_and_auto(
    name: &str,
    ofn: &str,
    check: impl Fn(&str, bool, &BTreeSet<String>, &BTreeSet<(String, String)>),
) {
    for (tag, env) in [
        ("auto", &[][..]),
        ("native_t1", &[("KM_NATIVE_BRIDGE_RULES", "1"), ("KM_THREADS", "1")][..]),
    ] {
        let lbl = format!("{name}_{tag}");
        let out = run_km(&lbl, ofn, &[], env);
        let (cons, unsat, subs) = parse_ans(&out, &lbl);
        check(&lbl, cons, &unsat, &subs);
    }
}

/// Kills M01 (`node_distinct_deps` symmetric lookup on `v` for `¬{nom_u}`).
/// Asserts ONLY `¬{:a}` on `:b` (asymmetric, not `DifferentIndividuals`) and a
/// rule with `DifferentIndividualsAtom(?x, ?y)` where `?x = :a` and `?y = :b`.
/// Clean code resolves distinctness deterministically (`decisions=0` / no
/// diff branch); dropping the `v`-side lookup forces a spurious OR branch.
#[test]
fn a103_m01_asymmetric_neg_nominal_diff_resolves_deterministically() {
    let ofn = wrap(
        r#"
  Declaration(Class(:A))
  Declaration(Class(:B))
  Declaration(Class(:C))
  Declaration(Class(:Na))
  Declaration(Class(:Nb))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  EquivalentClasses(:Na ObjectOneOf(:a))
  EquivalentClasses(:Nb ObjectOneOf(:b))
  ClassAssertion(:A :a)
  ClassAssertion(:B :b)
  ClassAssertion(ObjectComplementOf(ObjectOneOf(:a)) :b)
  DLSafeRule(
    Body(ClassAtom(:A Variable(:x)) ClassAtom(:B Variable(:y)) DifferentIndividualsAtom(Variable(:x) Variable(:y)))
    Head(ClassAtom(:C Variable(:x)))
  )
"#,
    );
    check_native_and_auto("m01_asym_diff", &ofn, |lbl, cons, unsat, subs| {
        assert!(cons && unsat.is_empty(), "{lbl}: cons={cons} unsat={unsat:?}");
        assert!(subs.contains(&(":Na".into(), ":C".into())), "{lbl}: {subs:?}");
    });

    // Under native rules with progress trace, consistency MUST be deterministic
    // (0 diff branches opened because ¬{:a} ∈ L(:b) already witnesses Diff(:a, :b)).
    let out = run_km(
        "m01_asym_diff_det",
        &ofn,
        &[],
        &[
            ("KM_NATIVE_BRIDGE_RULES", "1"),
            ("KM_BRIDGE_PROGRESS", "1"),
            ("KM_BRIDGE_SEARCH_LOG", "1"),
        ],
    );
    let (cons, unsat, subs) = parse_ans(&out, "m01_asym_diff_det");
    assert!(cons && unsat.is_empty() && subs.contains(&(":Na".into(), ":C".into())));
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        !stderr.contains("decisions=1") && !stderr.contains("open or "),
        "asymmetric ¬{{:a}} ∈ L(:b) must resolve Diff(:a, :b) without opening a diff branch:\n{stderr}"
    );
}

/// Kills M04 (`build_live_nominal_index` `resolve_native_merge_chain`).
/// Dynamically merges `:a` and `:b` via `FunctionalObjectProperty(:f)` (not
/// static `SameIndividual`, which is quotiented upfront) and references BOTH
/// `:a` and `:b` as constants in rule bodies. Whichever node merges away, its
/// raw slot loses survivor labels unless `resolve_native_merge_chain` follows it.
#[test]
fn a103_m04_dynamic_merge_chain_resolves_rule_constants_both_directions() {
    let ofn = wrap(
        r#"
  Declaration(Class(:A))
  Declaration(Class(:B))
  Declaration(Class(:HitA))
  Declaration(Class(:HitB))
  Declaration(Class(:Na))
  Declaration(Class(:Nb))
  Declaration(ObjectProperty(:f))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  Declaration(NamedIndividual(:c))
  EquivalentClasses(:Na ObjectOneOf(:a))
  EquivalentClasses(:Nb ObjectOneOf(:b))
  FunctionalObjectProperty(:f)
  ObjectPropertyAssertion(:f :c :a)
  ObjectPropertyAssertion(:f :c :b)
  ClassAssertion(:A :a)
  ClassAssertion(:B :b)
  DLSafeRule(Body(ClassAtom(:B :a)) Head(ClassAtom(:HitA :a)))
  DLSafeRule(Body(ClassAtom(:A :b)) Head(ClassAtom(:HitB :b)))
"#,
    );
    check_native_and_auto("m04_merge_const", &ofn, |lbl, cons, unsat, subs| {
        assert!(cons && unsat.is_empty(), "{lbl}: cons={cons} unsat={unsat:?}");
        assert!(subs.contains(&(":Na".into(), ":Nb".into())), "{lbl}");
        assert!(subs.contains(&(":Nb".into(), ":Na".into())), "{lbl}");
        assert!(
            subs.contains(&(":Na".into(), ":HitA".into()))
                && subs.contains(&(":Nb".into(), ":HitB".into())),
            "{lbl}: merged-away rule constant missed survivor label: {subs:?}"
        );
    });
}

/// Exercises nondeterministic role-target merge dependency tracking under DDB
/// (also kills M10 empty-head clash; M05 itself is masked because
/// `merge_individual_node_into` relocates edges onto the survivor with the
/// merge dependency).
/// Level-0 edge `:r(:c, :x)` reaches `:y` ONLY when `:x` merges into `:y` on
/// branch 0 of `{:y} ⊔ {:d}`. Rule `:r(:c, :y) -> ⊥` clashes on branch 0;
/// losing the merge dependency turns that clash into a level-0 root
/// cancellation and falsely declares the consistent ontology inconsistent.
#[test]
fn a103_m05_nondet_role_target_merge_dep_tracked_under_ddb() {
    // Test both individual declaration orders so whichever direction the
    // completion graph merges (:x -> :y or :y -> :x), one case puts the
    // nondeterministic merge hop on the role edge's target!
    for (tag, decl_order) in [
        ("x_after_y", ":y :d :c :x"),
        ("y_after_x", ":x :d :c :y"),
    ] {
        let mut decls = String::new();
        for ind in decl_order.split_whitespace() {
            decls.push_str(&format!("  Declaration(NamedIndividual({ind}))\n"));
        }
        let ofn = wrap(&format!(
            r#"
  Declaration(Class(:Flag))
  Declaration(Class(:Nx))
  Declaration(Class(:Nd))
  Declaration(ObjectProperty(:r))
{decls}
  EquivalentClasses(:Nx ObjectOneOf(:x))
  EquivalentClasses(:Nd ObjectOneOf(:d))
  DifferentIndividuals(:y :d :c)
  ObjectPropertyAssertion(:r :c :x)
  ClassAssertion(:Flag :y)
  ClassAssertion(ObjectUnionOf(ObjectOneOf(:y) ObjectOneOf(:d)) :x)
  DLSafeRule(
    Body(ObjectPropertyAtom(:r Variable(:s) Variable(:t)) ClassAtom(:Flag Variable(:t)))
    Head(ClassAtom(owl:Nothing Variable(:s)))
  )
"#
        ));
        check_native_and_auto(&format!("m05_target_merge_tp_{tag}"), &ofn, |lbl, cons, unsat, subs| {
            assert!(cons, "{lbl}: consistent ontology falsely declared inconsistent (DDB lost target_merge_tp)");
            assert!(unsat.is_empty(), "{lbl}: {unsat:?}");
            assert!(
                subs.contains(&(":Nx".into(), ":Nd".into())),
                "{lbl}: refuting :x=:y must force :x=:d: {subs:?}"
            );
        });
    }
}

/// Exercises inverse and symmetric role body dispatch over asserted forward
/// edges (`InverseObjectProperties`, `SubObjectPropertyOf(ObjectInverseOf)`,
/// `SymmetricObjectProperty`). Note: `M06` is equivalent on bridge-compiled
/// inputs because `create_new_individuals_links_reapplyed` physically mirrors
/// negated indirect super-roles onto `dst -> src`.
#[test]
fn a103_m06_asserted_role_inverse_and_symmetric_body_dispatch() {
    let ofn = wrap(
        r#"
  Declaration(Class(:CInv))
  Declaration(Class(:CSubInv))
  Declaration(Class(:CSym))
  Declaration(Class(:Na))
  Declaration(Class(:Nb))
  Declaration(ObjectProperty(:r))
  Declaration(ObjectProperty(:invr))
  Declaration(ObjectProperty(:s))
  Declaration(ObjectProperty(:sym))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  EquivalentClasses(:Na ObjectOneOf(:a))
  EquivalentClasses(:Nb ObjectOneOf(:b))
  DifferentIndividuals(:a :b)
  InverseObjectProperties(:r :invr)
  SubObjectPropertyOf(ObjectInverseOf(:r) :s)
  SymmetricObjectProperty(:sym)
  ObjectPropertyAssertion(:r :a :b)
  ObjectPropertyAssertion(:sym :a :b)
  DLSafeRule(Body(ObjectPropertyAtom(:invr Variable(:x) Variable(:y))) Head(ClassAtom(:CInv Variable(:x))))
  DLSafeRule(Body(ObjectPropertyAtom(:s Variable(:x) Variable(:y))) Head(ClassAtom(:CSubInv Variable(:x))))
  DLSafeRule(Body(ObjectPropertyAtom(:sym :b Variable(:y))) Head(ClassAtom(:CSym Variable(:y))))
"#,
    );
    check_native_and_auto("m06_inv_dispatch", &ofn, |lbl, cons, unsat, subs| {
        assert!(cons && unsat.is_empty(), "{lbl}: cons={cons} unsat={unsat:?}");
        assert!(subs.contains(&(":Nb".into(), ":CInv".into())), "{lbl}: missed InverseObjectProperties body match: {subs:?}");
        assert!(subs.contains(&(":Nb".into(), ":CSubInv".into())), "{lbl}: missed SubObjectPropertyOf(ObjectInverseOf) body match: {subs:?}");
        assert!(subs.contains(&(":Na".into(), ":CSym".into())), "{lbl}: missed SymmetricObjectProperty body match: {subs:?}");
    });
}

/// Kills M09 (`eval_rule` `if sv == tv && u != v { continue; }`).
/// A non-self edge `:r(:a, :b)` with `DifferentIndividuals(:a :b)` MUST NOT
/// satisfy `ObjectPropertyAtom(:r ?x ?x)`, whereas a genuine self-edge
/// `:r(:c, :c)` MUST satisfy it.
#[test]
fn a103_m09_self_role_atom_rejects_non_self_edges() {
    let ofn = wrap(
        r#"
  Declaration(Class(:Hit))
  Declaration(Class(:Na))
  Declaration(Class(:Nb))
  Declaration(Class(:Nc))
  Declaration(ObjectProperty(:r))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  Declaration(NamedIndividual(:c))
  EquivalentClasses(:Na ObjectOneOf(:a))
  EquivalentClasses(:Nb ObjectOneOf(:b))
  EquivalentClasses(:Nc ObjectOneOf(:c))
  DifferentIndividuals(:a :b :c)
  ObjectPropertyAssertion(:r :a :b)
  ObjectPropertyAssertion(:r :c :c)
  DLSafeRule(Body(ObjectPropertyAtom(:r Variable(:x) Variable(:x))) Head(ClassAtom(:Hit Variable(:x))))
"#,
    );
    check_native_and_auto("m09_self_role_atom", &ofn, |lbl, cons, unsat, subs| {
        assert!(cons && unsat.is_empty(), "{lbl}: cons={cons} unsat={unsat:?}");
        assert!(subs.contains(&(":Nc".into(), ":Hit".into())), "{lbl}: missed genuine self-loop: {subs:?}");
        assert!(!subs.contains(&(":Na".into(), ":Hit".into())), "{lbl}: spurious self-role firing on :a: {subs:?}");
        assert!(!subs.contains(&(":Nb".into(), ":Hit".into())), "{lbl}: spurious self-role firing on :b: {subs:?}");
    });
}

/// Tests `DifferentIndividualsAtom` and `SameIndividualAtom` in rule heads
/// (including reflexive `DifferentIndividualsAtom(?x ?x)` -> clash, and
/// `SameIndividualAtom` triggering downstream rule & TBox merges).
#[test]
fn a103_m11_diff_and_same_in_rule_heads_exact() {
    let ofn_diff_self = wrap(
        r#"
  Declaration(Class(:A))
  Declaration(Class(:B))
  Declaration(Class(:Na))
  Declaration(NamedIndividual(:a))
  EquivalentClasses(:Na ObjectOneOf(:a))
  ClassAssertion(ObjectUnionOf(:A :B) :a)
  DLSafeRule(Body(ClassAtom(:A Variable(:x))) Head(DifferentIndividualsAtom(Variable(:x) Variable(:x))))
"#,
    );
    check_native_and_auto("m11_diff_head_self", &ofn_diff_self, |lbl, cons, unsat, subs| {
        assert!(cons && unsat.is_empty(), "{lbl}: cons={cons} unsat={unsat:?}");
        assert!(subs.contains(&(":Na".into(), ":B".into())), "{lbl}: Diff(?x,?x) head must refute :A branch: {subs:?}");
    });

    let ofn_same_head = wrap(
        r#"
  Declaration(Class(:A))
  Declaration(Class(:B))
  Declaration(Class(:Na))
  Declaration(Class(:Nb))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  EquivalentClasses(:Na ObjectOneOf(:a))
  EquivalentClasses(:Nb ObjectOneOf(:b))
  ClassAssertion(:A :a)
  ClassAssertion(:B :b)
  DLSafeRule(Body(ClassAtom(:A Variable(:x)) ClassAtom(:B Variable(:y))) Head(SameIndividualAtom(Variable(:x) Variable(:y))))
"#,
    );
    check_native_and_auto("m11_same_head", &ofn_same_head, |lbl, cons, unsat, subs| {
        assert!(cons && unsat.is_empty(), "{lbl}");
        assert!(
            subs.contains(&(":Na".into(), ":Nb".into()))
                && subs.contains(&(":Nb".into(), ":Na".into())),
            "{lbl}: SameIndividualAtom head must merge :a and :b: {subs:?}"
        );
    });
}

/// Kills M12 (`ht_install_rule_role_edge` dropping `indirect_super_role_list`).
/// A rule head derives `:r(:a, :b)` with `SubObjectPropertyOf(:r :s)`. TBox
/// restrictions (`ObjectAllValuesFrom(:s :C)`, `FunctionalObjectProperty(:s)`)
/// depend on the super-role `:s` directly (not via another rule).
#[test]
fn a103_m12_rule_head_role_propagates_super_roles_to_tbox() {
    let ofn = wrap(
        r#"
  Declaration(Class(:A))
  Declaration(Class(:B))
  Declaration(Class(:C))
  Declaration(Class(:Nb))
  Declaration(Class(:Nc))
  Declaration(ObjectProperty(:r))
  Declaration(ObjectProperty(:s))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  Declaration(NamedIndividual(:c))
  EquivalentClasses(:Nb ObjectOneOf(:b))
  EquivalentClasses(:Nc ObjectOneOf(:c))
  SubObjectPropertyOf(:r :s)
  FunctionalObjectProperty(:s)
  ClassAssertion(:A :a)
  ClassAssertion(:B :b)
  ClassAssertion(ObjectAllValuesFrom(:s :C) :a)
  ObjectPropertyAssertion(:s :a :c)
  DLSafeRule(Body(ClassAtom(:A Variable(:x)) ClassAtom(:B Variable(:y))) Head(ObjectPropertyAtom(:r Variable(:x) Variable(:y))))
"#,
    );
    check_native_and_auto("m12_super_role_tbox", &ofn, |lbl, cons, unsat, subs| {
        assert!(cons && unsat.is_empty(), "{lbl}: cons={cons} unsat={unsat:?}");
        assert!(subs.contains(&(":Nb".into(), ":C".into())), "{lbl}: ∀:s.:C missed rule-derived :r sub-role: {subs:?}");
        assert!(
            subs.contains(&(":Nb".into(), ":Nc".into()))
                && subs.contains(&(":Nc".into(), ":Nb".into())),
            "{lbl}: FunctionalObjectProperty(:s) missed rule-derived :r sub-role: {subs:?}"
        );
    });
}

/// Kills M17 (`cb_to_ht` fail-closed guard on rule head role interacting with a
/// proper role chain or reaching a non-simple `NegativeObjectPropertyAssertion`).
#[test]
fn a103_m17_head_role_proper_chain_and_neg_non_simple_fail_closed() {
    let ofn_chain = wrap(
        r#"
  Declaration(Class(:A))
  Declaration(Class(:B))
  Declaration(Class(:C))
  Declaration(ObjectProperty(:r))
  Declaration(ObjectProperty(:s))
  Declaration(ObjectProperty(:t))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  Declaration(NamedIndividual(:c))
  SubObjectPropertyOf(ObjectPropertyChain(:r :s) :t)
  ClassAssertion(:A :a)
  ClassAssertion(:B :b)
  ObjectPropertyAssertion(:s :b :c)
  DLSafeRule(Body(ClassAtom(:A Variable(:x)) ClassAtom(:B Variable(:y))) Head(ObjectPropertyAtom(:r Variable(:x) Variable(:y))))
"#,
    );
    let out_chain = run_km(
        "m17_head_proper_chain",
        &ofn_chain,
        &[],
        &[("KM_NATIVE_BRIDGE_RULES", "1")],
    );
    assert!(
        !out_chain.status.success(),
        "native rules MUST fail closed when head role participates in a proper role chain; got stdout={}",
        String::from_utf8_lossy(&out_chain.stdout)
    );

    let ofn_neg_trans = wrap(
        r#"
  Declaration(Class(:A))
  Declaration(Class(:B))
  Declaration(ObjectProperty(:r))
  Declaration(ObjectProperty(:t))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  Declaration(NamedIndividual(:c))
  SubObjectPropertyOf(:r :t)
  TransitiveObjectProperty(:t)
  NegativeObjectPropertyAssertion(:t :a :c)
  ClassAssertion(:A :a)
  ClassAssertion(:B :b)
  ObjectPropertyAssertion(:t :b :c)
  DLSafeRule(Body(ClassAtom(:A Variable(:x)) ClassAtom(:B Variable(:y))) Head(ObjectPropertyAtom(:r Variable(:x) Variable(:y))))
"#,
    );
    let out_neg = run_km(
        "m17_head_neg_non_simple",
        &ofn_neg_trans,
        &[],
        &[("KM_NATIVE_BRIDGE_RULES", "1")],
    );
    assert!(
        !out_neg.status.success(),
        "native rules MUST fail closed when head role reaches non-simple NegativeObjectPropertyAssertion; got stdout={}",
        String::from_utf8_lossy(&out_neg.stdout)
    );
}

/// Exercises shared-cache isolation between a nondeterministic consistency
/// leaf (`decisions >= 1`) and fallback base probes (note: `M21` is masked by
/// `write_clash_descriptors_to_cache` rejecting nominal/multi-node clashes and
/// `sat_exp_cache` being disabled whenever singletons are non-inert).
#[test]
fn a103_m21_detached_leaf_decisions_do_not_poison_shared_caches() {
    let ofn = wrap(
        r#"
  Declaration(Class(:P))
  Declaration(Class(:Q))
  Declaration(Class(:M1))
  Declaration(Class(:M2))
  Declaration(Class(:X1))
  Declaration(Class(:X2))
  Declaration(Class(:Y1))
  Declaration(Class(:Y2))
  Declaration(Class(:Na))
  Declaration(Class(:Tag1))
  Declaration(Class(:Tag2))
  Declaration(ObjectProperty(:r))
  Declaration(ObjectProperty(:s))
  Declaration(NamedIndividual(:a))
  EquivalentClasses(:Na ObjectOneOf(:a))
  DisjointClasses(:P :Q)
  ClassAssertion(ObjectUnionOf(:P :Q) :a)
  EquivalentClasses(:M1 ObjectIntersectionOf(:Na :P))
  EquivalentClasses(:M2 ObjectIntersectionOf(:Na :Q))
  SubClassOf(:X1 ObjectSomeValuesFrom(:r :M1))
  SubClassOf(:X2 ObjectSomeValuesFrom(:r :M2))
  SubClassOf(:Y1 ObjectIntersectionOf(:Tag1 ObjectSomeValuesFrom(:s :X1)))
  SubClassOf(:Y2 ObjectIntersectionOf(:Tag2 ObjectSomeValuesFrom(:s :X2)))
"#,
    );
    for (tag, env) in [
        ("ht_bridge_default", &[("KM_ROUTE", "ht_bridge")][..]),
        (
            "ht_bridge_no_detached",
            &[("KM_ROUTE", "ht_bridge"), ("KM_BRIDGE_NO_DETACHED_LEAF", "1")][..],
        ),
    ] {
        let lbl = format!("m21_cache_iso_{tag}");
        let out = run_km(&lbl, &ofn, &[], env);
        let (cons, unsat, _) = parse_ans(&out, &lbl);
        assert!(cons, "{lbl}: ontology must be consistent");
        assert!(
            unsat.is_empty(),
            "{lbl}: detached leaf with decisions>0 poisoned shared unsat cache! unsat={unsat:?}"
        );
    }
}

/// Exercises detached-leaf fallback parity against `KM_BRIDGE_NO_DETACHED_LEAF=1`
/// with cyclic existential chains and singletons (note: `M22` is semantically
/// equivalent because `restore_retained_classification_base_with` resets
/// `blocking_base_index` and `retained_singleton_base` to `None`, falling back
/// to full node scans with identical semantics).
#[test]
fn a103_m22_leaf_fallback_restores_base_blocking_and_singleton_index() {
    let ofn = wrap(
        r#"
  Declaration(Class(:P))
  Declaration(Class(:Q))
  Declaration(Class(:E1))
  Declaration(Class(:E2))
  Declaration(Class(:E3))
  Declaration(Class(:S1))
  Declaration(Class(:S2))
  Declaration(Class(:ProbeP))
  Declaration(Class(:ProbeQ))
  Declaration(Class(:Na))
  Declaration(Class(:Nb))
  Declaration(Class(:Nc))
  Declaration(ObjectProperty(:r))
  Declaration(ObjectProperty(:t))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  Declaration(NamedIndividual(:c))
  EquivalentClasses(:Na ObjectOneOf(:a))
  EquivalentClasses(:Nb ObjectOneOf(:b))
  EquivalentClasses(:Nc ObjectOneOf(:c))
  DifferentIndividuals(:a :b :c)
  DisjointClasses(:P :Q)
  ClassAssertion(ObjectUnionOf(:P :Q) :a)
  SubClassOf(:P ObjectSomeValuesFrom(:r :E1))
  SubClassOf(:E1 ObjectSomeValuesFrom(:r :E2))
  SubClassOf(:E2 ObjectSomeValuesFrom(:r :E1))
  SubClassOf(:E1 ObjectSomeValuesFrom(:t :Nb))
  SubClassOf(:Q ObjectSomeValuesFrom(:r :E3))
  SubClassOf(:E3 ObjectSomeValuesFrom(:r :E3))
  SubClassOf(:E3 ObjectSomeValuesFrom(:t :Nc))
  SubClassOf(:S1 ObjectOneOf(:b))
  SubClassOf(:S2 ObjectOneOf(:c))
  SubClassOf(:ProbeP ObjectIntersectionOf(:Na :P ObjectSomeValuesFrom(:r :E1)))
  SubClassOf(:ProbeQ ObjectIntersectionOf(:Na :Q ObjectSomeValuesFrom(:r :E3)))
"#,
    );
    let out_det = run_km("m22_detached", &ofn, &[], &[("KM_ROUTE", "ht_bridge")]);
    let ans_det = parse_ans(&out_det, "m22_detached");
    let out_no = run_km(
        "m22_no_detached",
        &ofn,
        &[],
        &[("KM_ROUTE", "ht_bridge"), ("KM_BRIDGE_NO_DETACHED_LEAF", "1")],
    );
    let ans_no = parse_ans(&out_no, "m22_no_detached");
    assert!(ans_det.0 && ans_det.1.is_empty(), "detached: {ans_det:?}");
    assert_eq!(ans_det, ans_no, "detached leaf fallback must match non-detached answer");
}

/// Kills M23 (`u08.rs:3348` dropping `con_des` from `deferred_or_branchings`
/// when deferring a complex-qualifier `AtMost` choose branch during retained-
/// base `drain`).
#[test]
fn a103_m23_drain_atmost_complex_qualifier_deferral_preserved() {
    let ofn = wrap(
        r#"
  Declaration(Class(:A))
  Declaration(Class(:B))
  Declaration(Class(:U1))
  Declaration(Class(:U2))
  Declaration(Class(:ProbeBoth))
  Declaration(Class(:ProbeOne))
  Declaration(Class(:Na))
  Declaration(Class(:Nb))
  Declaration(Class(:Nc))
  Declaration(ObjectProperty(:r))
  Declaration(ObjectProperty(:q))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  Declaration(NamedIndividual(:c))
  Declaration(NamedIndividual(:d))
  EquivalentClasses(:Na ObjectOneOf(:a))
  EquivalentClasses(:Nb ObjectOneOf(:b))
  EquivalentClasses(:Nc ObjectOneOf(:c))
  DifferentIndividuals(:a :b :c :d)
  ClassAssertion(ObjectUnionOf(:U1 :U2) :d)
  ClassAssertion(ObjectMaxCardinality(1 :r ObjectIntersectionOf(:A :B)) :a)
  ObjectPropertyAssertion(:r :a :b)
  ObjectPropertyAssertion(:r :a :c)
  ClassAssertion(:A :b)
  ClassAssertion(:A :c)
  SubClassOf(:ProbeBoth ObjectIntersectionOf(:Nb :B ObjectSomeValuesFrom(:q ObjectIntersectionOf(:Nc :B))))
  SubClassOf(:ProbeOne ObjectIntersectionOf(:Nb :B ObjectSomeValuesFrom(:q ObjectIntersectionOf(:Nc ObjectComplementOf(:B)))))
"#,
    );
    let out = run_km(
        "m23_drain_atmost_choose",
        &ofn,
        &[],
        &[("KM_ROUTE", "ht_bridge")],
    );
    let (cons, unsat, _) = parse_ans(&out, "m23_drain_atmost_choose");
    assert!(cons, "ontology must be consistent");
    assert!(
        unsat.contains(":ProbeBoth"),
        "deferred complex-qualifier ≤1 r.(A ⊓ B) must render :ProbeBoth unsatisfiable; unsat={unsat:?}"
    );
    assert!(
        !unsat.contains(":ProbeOne"),
        ":ProbeOne must remain satisfiable; unsat={unsat:?}"
    );
}

/// Kills M26 (`frontend/idle_rules.rs` forced-nominal-edge fast decline).
/// On a BIPON-shaped singleton-nominal existential edge `Na ≡ {:a}`, `Nb ≡ {:b}`,
/// `Na ⊑ ∃r.Nb` feeding a rule over `:r`, `idle_rules::encode_sandwich` MUST
/// decline immediately instead of stripping the rule and launching a doomed
/// `weak`/`strong` sandwich classification.
#[test]
fn a103_m26_idle_rules_forced_nominal_edge_fast_decline() {
    let ofn = wrap(
        r#"
  Declaration(Class(:Na))
  Declaration(Class(:Nb))
  Declaration(Class(:C))
  Declaration(ObjectProperty(:r))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  EquivalentClasses(:Na ObjectOneOf(:a))
  EquivalentClasses(:Nb ObjectOneOf(:b))
  SubClassOf(:Na ObjectSomeValuesFrom(:r :Nb))
  DLSafeRule(Body(ObjectPropertyAtom(:r Variable(:x) Variable(:y))) Head(ClassAtom(:C Variable(:y))))
"#,
    );
    let out = run_km("m26_idle_fast_decline", &ofn, &[], &[("KM_TIMING", "1")]);
    let (cons, unsat, subs) = parse_ans(&out, "m26_idle_fast_decline");
    assert!(cons && unsat.is_empty());
    assert!(subs.contains(&(":Nb".into(), ":C".into())), "subs={subs:?}");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        !stderr.contains("idle rules (sandwich):"),
        "forced nominal edge must decline idle_rules sandwich immediately without stripping rules:\n{stderr}"
    );
}

/// Verifies DL-safety with anonymous individuals (`_:anon`) and `SameIndividual`
/// constant quotient renaming in `cb_to_ht` + `native_rules`.
#[test]
fn a103_dlsafety_anon_individual_and_same_constant_quotient() {
    let ofn = wrap(
        r#"
  Declaration(Class(:A))
  Declaration(Class(:Hit))
  Declaration(Class(:Na))
  Declaration(Class(:Nb))
  Declaration(ObjectProperty(:r))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  EquivalentClasses(:Na ObjectOneOf(:a))
  EquivalentClasses(:Nb ObjectOneOf(:b))
  SameIndividual(:a :b)
  ClassAssertion(:A _:anon1)
  ObjectPropertyAssertion(:r :a :b)
  DLSafeRule(Body(ObjectPropertyAtom(:r :b Variable(:x))) Head(ClassAtom(:Hit Variable(:x))))
"#,
    );
    check_native_and_auto("dlsafety_quotient", &ofn, |lbl, cons, unsat, subs| {
        assert!(cons && unsat.is_empty(), "{lbl}: cons={cons} unsat={unsat:?}");
        assert!(
            subs.contains(&(":Na".into(), ":Hit".into()))
                && subs.contains(&(":Nb".into(), ":Hit".into())),
            "{lbl}: SameIndividual constant quotient missed rule firing: {subs:?}"
        );
    });
}

/// Kills M07 (`build_live_nominal_index` ignoring `is_bindable` for non-bindable
/// constant nodes): `_:anon0` is referenced as a constant in Rule 1 (so it
/// enters `constant_tags` with `is_bindable = false`), while Rule 2 quantifies
/// over variables `?x, ?y`. Under DL-safety, `?x` MUST NOT bind to `_:anon0`;
/// ignoring `is_bindable` binds `?x = _:anon0`, derives `:Hit(_:anon0)`, and
/// falsely clashes with `¬:Hit(_:anon0)`.
#[test]
fn a103_m07_anon_constant_in_rule_stays_non_bindable() {
    let ofn = wrap(
        r#"
  Declaration(Class(:A))
  Declaration(Class(:B))
  Declaration(Class(:Hit))
  Declaration(Class(:Na))
  Declaration(ObjectProperty(:r))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  EquivalentClasses(:Na ObjectOneOf(:a))
  ClassAssertion(:A _:anon0)
  ClassAssertion(:B _:anon0)
  ClassAssertion(ObjectComplementOf(:Hit) _:anon0)
  ObjectPropertyAssertion(:r :a _:anon0)
  ObjectPropertyAssertion(:r :a :b)
  DLSafeRule(Body(ObjectPropertyAtom(:r Variable(:x) _:anon0) ClassAtom(:A _:anon0)) Head(ClassAtom(:B Variable(:x))))
  DLSafeRule(Body(ClassAtom(:B Variable(:x)) ObjectPropertyAtom(:r Variable(:y) Variable(:x))) Head(ClassAtom(:Hit Variable(:x))))
"#,
    );
    let out = run_km(
        "m07_anon_const",
        &ofn,
        &[],
        &[("KM_NATIVE_BRIDGE_RULES", "1"), ("KM_THREADS", "1")],
    );
    let (cons, unsat, subs) = parse_ans(&out, "m07_anon_const");
    assert!(cons && unsat.is_empty(), "DL-safe native rules must not bind ?x to _:anon0: cons={cons} unsat={unsat:?}");
    assert!(subs.contains(&(":Na".into(), ":B".into())), "Rule 1 must still fire on :a: {subs:?}");
}

/// Exercises three-step chained role-head rules `:r0 -> :r1 -> :r2 -> :Hit`
/// where `:r1` and `:r2` carry no TBox triggers (note: `M15` is semantically
/// equivalent because `ht_install_rule_role_edge` calls
/// `add_individual_to_processing_queue`, so `take_next_process_individual`
/// re-enters the outer saturation loop even on a single inner iteration).
#[test]
fn a103_m15_chained_role_head_rules_reach_fixpoint_without_tbox_triggers() {
    let ofn = wrap(
        r#"
  Declaration(Class(:Hit))
  Declaration(Class(:Na))
  Declaration(ObjectProperty(:r0))
  Declaration(ObjectProperty(:r1))
  Declaration(ObjectProperty(:r2))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  EquivalentClasses(:Na ObjectOneOf(:a))
  ObjectPropertyAssertion(:r0 :a :b)
  DLSafeRule(Body(ObjectPropertyAtom(:r0 Variable(:x) Variable(:y))) Head(ObjectPropertyAtom(:r1 Variable(:x) Variable(:y))))
  DLSafeRule(Body(ObjectPropertyAtom(:r1 Variable(:x) Variable(:y))) Head(ObjectPropertyAtom(:r2 Variable(:x) Variable(:y))))
  DLSafeRule(Body(ObjectPropertyAtom(:r2 Variable(:x) Variable(:y))) Head(ClassAtom(:Hit Variable(:x))))
"#,
    );
    check_native_and_auto("m15_chained_roles", &ofn, |lbl, cons, unsat, subs| {
        assert!(cons && unsat.is_empty(), "{lbl}: cons={cons} unsat={unsat:?}");
        assert!(subs.contains(&(":Na".into(), ":Hit".into())), "{lbl}: missed 3-step chained role rules: {subs:?}");
    });
}

/// Verifies `TransitiveObjectProperty` in rule heads (propagating `∀t.D`,
/// `∃t.C ⊑ E`, sub-role `r ⊑ t`, two-rule chaining, and symmetric transitive),
/// `ReflexiveObjectProperty` / `ObjectHasSelf` in rule bodies, `HasKey` merges
/// feeding rules, and super-role / inverse / head-only `forced_nonempty_roles`
/// clashes.
#[test]
fn a103_transitive_head_reflexive_body_haskey_and_head_only_clashes() {
    let ofn_trans = wrap(
        r#"
  Declaration(Class(:A))
  Declaration(Class(:B))
  Declaration(Class(:C))
  Declaration(Class(:D))
  Declaration(Class(:E))
  Declaration(Class(:Na))
  Declaration(Class(:Nc))
  Declaration(ObjectProperty(:r))
  Declaration(ObjectProperty(:t))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  Declaration(NamedIndividual(:c))
  EquivalentClasses(:Na ObjectOneOf(:a))
  EquivalentClasses(:Nc ObjectOneOf(:c))
  SubObjectPropertyOf(:r :t)
  TransitiveObjectProperty(:t)
  SubClassOf(ObjectSomeValuesFrom(:t :C) :E)
  ClassAssertion(:A :a)
  ClassAssertion(:B :b)
  ClassAssertion(:C :c)
  ClassAssertion(ObjectAllValuesFrom(:t :D) :a)
  DLSafeRule(Body(ClassAtom(:A Variable(:x)) ClassAtom(:B Variable(:y))) Head(ObjectPropertyAtom(:r Variable(:x) Variable(:y))))
  DLSafeRule(Body(ClassAtom(:B Variable(:x)) ClassAtom(:C Variable(:y))) Head(ObjectPropertyAtom(:t Variable(:x) Variable(:y))))
"#,
    );
    check_native_and_auto("trans_head_all_some", &ofn_trans, |lbl, cons, unsat, subs| {
        assert!(cons && unsat.is_empty(), "{lbl}");
        assert!(subs.contains(&(":Nc".into(), ":D".into())), "{lbl}: ∀t.D missed transitive rule-head chain: {subs:?}");
        assert!(subs.contains(&(":Na".into(), ":E".into())), "{lbl}: ∃t.C ⊑ E missed transitive rule-head chain: {subs:?}");
    });

    let ofn_refl = wrap(
        r#"
  Declaration(Class(:B))
  Declaration(Class(:Na))
  Declaration(ObjectProperty(:r))
  Declaration(ObjectProperty(:s))
  Declaration(NamedIndividual(:a))
  EquivalentClasses(:Na ObjectOneOf(:a))
  ReflexiveObjectProperty(:r)
  SubObjectPropertyOf(:r :s)
  DLSafeRule(Body(ObjectPropertyAtom(:s Variable(:x) Variable(:y)) SameIndividualAtom(Variable(:x) Variable(:y))) Head(ClassAtom(:B Variable(:x))))
"#,
    );
    check_native_and_auto("refl_subrole_declared_only", &ofn_refl, |lbl, cons, unsat, subs| {
        assert!(cons && unsat.is_empty(), "{lbl}");
        assert!(subs.contains(&(":Na".into(), ":B".into())), "{lbl}: reflexive sub-role on declared-only individual missed: {subs:?}");
    });

    let ofn_super_irref = wrap(
        r#"
  Declaration(Class(:A))
  Declaration(ObjectProperty(:r))
  Declaration(ObjectProperty(:s))
  Declaration(NamedIndividual(:a))
  SubObjectPropertyOf(:r :s)
  IrreflexiveObjectProperty(:s)
  ClassAssertion(:A :a)
  DLSafeRule(Body(ClassAtom(:A Variable(:x)) SameIndividualAtom(Variable(:x) Variable(:y))) Head(ObjectPropertyAtom(:r Variable(:x) Variable(:y))))
"#,
    );
    check_native_and_auto("super_irref_head_only", &ofn_super_irref, |lbl, cons, _, _| {
        assert!(!cons, "{lbl}: super-role IrreflexiveObjectProperty clash on rule-head-only :r must be INCONSISTENT");
    });

    let ofn_haskey = wrap(
        r#"
  Declaration(Class(:K))
  Declaration(Class(:A))
  Declaration(Class(:B))
  Declaration(Class(:Hit))
  Declaration(Class(:Na))
  Declaration(ObjectProperty(:k))
  Declaration(ObjectProperty(:r))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  Declaration(NamedIndividual(:c))
  EquivalentClasses(:Na ObjectOneOf(:a))
  HasKey(:K (:k) ())
  ClassAssertion(:K :a)
  ClassAssertion(:K :b)
  ObjectPropertyAssertion(:k :a :c)
  ObjectPropertyAssertion(:k :b :c)
  ObjectPropertyAssertion(:r :a :c)
  ClassAssertion(:A :a)
  ClassAssertion(:B :b)
  DLSafeRule(Body(ClassAtom(:A Variable(:x)) ClassAtom(:B Variable(:x)) ObjectPropertyAtom(:r Variable(:x) Variable(:y))) Head(ClassAtom(:Hit Variable(:x))))
"#,
    );
    check_native_and_auto("haskey_merge_rule", &ofn_haskey, |lbl, cons, unsat, subs| {
        assert!(cons && unsat.is_empty(), "{lbl}");
        assert!(subs.contains(&(":Na".into(), ":Hit".into())), "{lbl}: HasKey merge did not trigger rule: {subs:?}");
    });
}

// ============================================================================
// Confirmed production defect witnesses on f3b7a5b77 (ignored by default so
// `cargo test --test release212_a103_review` passes on f3b7a5b77 for mutation
// verification; run `cargo test --test release212_a103_review -- --ignored`
// to reproduce every defect found by agent a103).
// ============================================================================

/// CONFIRMED DEFECT #1 (Soundness, 100% ZERO-ENV, `f3b7a5b77`,
/// `orchestrate/mod.rs:7449-7534`):
/// When `tbox_axioms == 0`, `try_native_bridge_for_rules` skips re-parsing with
/// `KM_TRIGGER_ABSORB=1` and pushes a dummy `⊥ ⊑ ⊤` into `source_axioms`,
/// activating `source_mode = true` in `konclude_ht::bridge` and silently
/// dropping complex `ObjectPropertyDomain` / `ObjectPropertyRange` /
/// `DataPropertyDomain` axioms (counted as `rbox_axioms`, not `tbox_axioms`).
/// Reproduces with ZERO `KM_*` env vars (plain `km classify witness.ofn`)!
#[test]
#[ignore = "CONFIRMED DEFECT #1 on f3b7a5b77 (ZERO-ENV SOUNDNESS): zero-TBox silently drops complex ObjectPropertyDomain/Range"]
fn defect_1_zero_tbox_drops_complex_domain_and_range_soundness() {
    let ofn = wrap(
        r#"
  Declaration(Class(:Q))
  Declaration(Class(:A))
  Declaration(ObjectProperty(:p))
  Declaration(ObjectProperty(:q))
  Declaration(ObjectProperty(:qinv))
  Declaration(ObjectProperty(:r))
  Declaration(NamedIndividual(:i0))
  Declaration(NamedIndividual(:i1))
  Declaration(NamedIndividual(:i2))
  Declaration(NamedIndividual(:i3))
  Declaration(NamedIndividual(:i4))
  Declaration(NamedIndividual(:i5))
  Declaration(NamedIndividual(:i6))
  Declaration(NamedIndividual(:i7))
  Declaration(NamedIndividual(:i8))
  Declaration(NamedIndividual(:i9))
  InverseObjectProperties(:q :qinv)
  ObjectPropertyDomain(:q ObjectOneOf(:i0))
  ClassAssertion(ObjectExactCardinality(1 :q :Q) :i0)
  ObjectPropertyAssertion(:p :i0 :i1)
  ObjectPropertyAssertion(:p :i1 :i2)
  ObjectPropertyAssertion(:p :i2 :i3)
  ObjectPropertyAssertion(:p :i3 :i4)
  ObjectPropertyAssertion(:p :i4 :i5)
  ObjectPropertyAssertion(:p :i5 :i0)
  DifferentIndividuals(:i0 :i1 :i2 :i3 :i4 :i5 :i6 :i7 :i8 :i9)
  ObjectPropertyDomain(:r ObjectComplementOf(:A))
  ObjectPropertyAssertion(:r :i0 :i1)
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
      ClassAtom(:Q Variable(:v1))
      ClassAtom(:Q Variable(:v2))
      ClassAtom(:Q Variable(:v3))
      ClassAtom(:Q Variable(:v4))
      ClassAtom(:Q Variable(:v5))
      ClassAtom(:A Variable(:v0))
    )
  )
"#,
    );
    // ZERO env vars (default auto route): HermiT 1.4.5.519 reports consistent=false,
    // while f3b7a5b77 returns consistent=true!
    let out = run_km("defect1_zero_tbox_zero_env", &ofn, &[], &[]);
    let (cons, _, _) = parse_ans(&out, "defect1_zero_tbox_zero_env");
    assert!(
        !cons,
        "ObjectPropertyDomain(:r ¬:A) + :r(:i0,:i1) + rule-derived :A(:i0) is INCONSISTENT, but f3b7a5b77 returns consistent=true with ZERO env vars"
    );
}

/// CONFIRMED DEFECT #2 (Soundness regression, `98278d66c`, `bridge.rs:23575`):
/// Pure SHOIQ ontology (no rules): `parent` (`a1fa18d89`) passes under
/// `KM_BRIDGE_FORK_DRAIN=konclude` (drain aborts on `AtMost` branch), whereas
/// `98278d66c` defers `AtMost` during drain and then omits queueing the
/// individual under `drain_mode == "konclude"`, silently dropping the `AtMost`
/// constraint.
#[test]
#[ignore = "CONFIRMED DEFECT #2 on 98278d66c/f3b7a5b77: KM_BRIDGE_FORK_DRAIN=konclude drops deferred AtMost"]
fn defect_2_fork_drain_konclude_drops_deferred_atmost_regression() {
    let ofn = wrap(
        r#"
  Declaration(Class(:A))
  Declaration(Class(:B))
  Declaration(Class(:C))
  Declaration(Class(:D))
  Declaration(Class(:E))
  Declaration(Class(:F))
  Declaration(Class(:Na))
  Declaration(Class(:Nb))
  Declaration(Class(:Nc))
  Declaration(ObjectProperty(:r))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  Declaration(NamedIndividual(:c))
  EquivalentClasses(:Na ObjectOneOf(:a))
  EquivalentClasses(:Nb ObjectOneOf(:b))
  EquivalentClasses(:Nc ObjectOneOf(:c))
  DifferentIndividuals(:a :b :c)
  SubClassOf(:Na ObjectMaxCardinality(1 :r ObjectUnionOf(:A :B)))
  ObjectPropertyAssertion(:r :a :b)
  ObjectPropertyAssertion(:r :a :c)
  ClassAssertion(ObjectUnionOf(:A :C) :b)
  ClassAssertion(ObjectUnionOf(:B :C) :c)
  SubClassOf(:F ObjectIntersectionOf(:Nb :A ObjectSomeValuesFrom(:r ObjectIntersectionOf(:Nc :B))))
  SubClassOf(:D ObjectUnionOf(:A :B))
  SubClassOf(:E ObjectIntersectionOf(:Nb :A))
"#,
    );
    let out = run_km(
        "defect2_drain_konclude",
        &ofn,
        &[],
        &[("KM_ROUTE", "ht_bridge"), ("KM_BRIDGE_FORK_DRAIN", "konclude")],
    );
    let (cons, unsat, _) = parse_ans(&out, "defect2_drain_konclude");
    assert!(cons && unsat.contains(":F"), "expected :F unsat under drain=konclude; got unsat={unsat:?}");
}

/// CONFIRMED DEFECT #3 (Debug-assertion SIGABRT, `f3b7a5b77`, `u02.rs:4181` +
/// `bridge.rs:23078/23643/24472`):
/// With native rules active (`precomputation_replay_disabled`), initial
/// consistency eagerly installs `seed.role_assertions` without setting
/// `role_assertions_initialized` / `reverse_role_assertions_initialized`, while
/// a rule-head edge on a role participating in `DisjointObjectProperties` sets
/// `disjoint_role_connections = true`. After consistency, `bridge.rs:23643` and
/// `24472` unconditionally call `install_native_nominal_backend_replay`,
/// causing the first classification probe to panic with SIGABRT at `u02.rs:4181`
/// under `-C debug-assertions=on`.
#[test]
#[ignore = "CONFIRMED DEFECT #3 on f3b7a5b77: debug_assert SIGABRT at u02.rs:4181 on DisjointObjectProperties + role assertion + native rules"]
fn defect_3_native_rules_disjoint_prop_unmaterialized_debug_assert_abort() {
    let ofn = wrap(
        r#"
  Declaration(Class(:C0))
  Declaration(Class(:C1))
  Declaration(Class(:C2))
  Declaration(Class(:C3))
  Declaration(Class(:C4))
  Declaration(ObjectProperty(:r0))
  Declaration(ObjectProperty(:r1))
  Declaration(ObjectProperty(:r2))
  Declaration(NamedIndividual(:i0))
  Declaration(NamedIndividual(:i1))
  Declaration(NamedIndividual(:i2))
  Declaration(NamedIndividual(:i3))
  SubClassOf(:C1 ObjectOneOf(:i0 :i1))
  EquivalentClasses(:C0 ObjectOneOf(:i0))
  ClassAssertion(:C3 :i2)
  ObjectPropertyAssertion(:r2 :i1 :i1)
  ObjectPropertyDomain(:r1 ObjectUnionOf(:C0 :C3))
  DisjointObjectProperties(:r0 :r1)
  ObjectPropertyRange(:r1 ObjectComplementOf(:C4))
  DLSafeRule(
    Body(SameIndividualAtom(Variable(:y) Variable(:y)) ClassAtom(:C3 Variable(:y)))
    Head(ObjectPropertyAtom(:r0 Variable(:x) Variable(:x)))
  )
"#,
    );
    let out = run_km(
        "defect3_dbg_u02_4181",
        &ofn,
        &[],
        &[("KM_NATIVE_BRIDGE_RULES", "1")],
    );
    let (cons, unsat, _) = parse_ans(&out, "defect3_dbg_u02_4181");
    assert!(cons && unsat.is_empty());
}

/// CONFIRMED DEFECT #4 (Broken explicit route, `f3b7a5b77`, `frontend/mod.rs:2547`
/// + `orchestrate/mod.rs:5367`):
/// `frontend/mod.rs:2547` populates `rule_domain_individuals` only when
/// `ht_rules == true`, so `KM_ROUTE=ht_bridge` leaves `rule_domain_individuals`
/// empty and refuses every rule ontology (`rc=3`).
#[test]
#[ignore = "CONFIRMED DEFECT #4 on f3b7a5b77: explicit KM_ROUTE=ht_bridge refuses rule ontologies"]
fn defect_4_explicit_route_ht_bridge_refuses_native_rules() {
    let ofn = wrap(
        r#"
  Declaration(Class(:A))
  Declaration(Class(:B))
  Declaration(Class(:Na))
  Declaration(NamedIndividual(:a))
  EquivalentClasses(:Na ObjectOneOf(:a))
  ClassAssertion(:A :a)
  DLSafeRule(Body(ClassAtom(:A Variable(:x))) Head(ClassAtom(:B Variable(:x))))
"#,
    );
    let out = run_km("defect4_ht_bridge_route", &ofn, &[], &[("KM_ROUTE", "ht_bridge")]);
    let (cons, unsat, subs) = parse_ans(&out, "defect4_ht_bridge_route");
    assert!(cons && unsat.is_empty() && subs.contains(&(":Na".into(), ":B".into())));
}
