//! Regression tests for ORE 2015 release 2.1.0/2.1.1 regressions (agent a76).
//!
//! Each test constructs a small, self-contained OWL 2 DL ontology in a unique
//! scratch path under `std::env::temp_dir()` and checks exact consistency,
//! unsatisfiable class set, and transitive subsumption closure across routes.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

type Answer = (bool, BTreeSet<(String, String)>, BTreeSet<String>);

static COUNTER: AtomicUsize = AtomicUsize::new(0);

struct TempOfn(PathBuf);

impl TempOfn {
    fn new(tag: &str, body: &str) -> Self {
        let n = COUNTER.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "km_release211_a76_{}_{}_{}.ofn",
            tag,
            std::process::id(),
            n
        ));
        std::fs::write(&path, body).expect("write temp ofn");
        Self(path)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempOfn {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

fn short_name(raw: &str) -> String {
    let trimmed = raw.trim_start_matches('<').trim_end_matches('>');
    if let Some((_, local)) = trimmed.rsplit_once('#') {
        local.to_string()
    } else {
        trimmed.trim_start_matches(':').to_string()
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
    let subs = transitive_closure(&edges, &unsat);
    (true, subs, unsat)
}

fn classify_ofn(name: &str, body: &str, env: &[(&str, &str)]) -> Answer {
    let f = TempOfn::new(name, body);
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
    cmd.arg("classify").arg(f.path());
    let out = cmd.output().expect("run km classify");
    assert!(
        out.status.success(),
        "{name} ({env:?}) failed with {:?}: {}",
        out.status.code(),
        String::from_utf8_lossy(&out.stderr)
    );
    let val: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap_or_else(|e| {
        panic!(
            "{name}: invalid JSON ({e}): {}",
            String::from_utf8_lossy(&out.stdout)
        )
    });
    assert_eq!(val["dropped"], 0, "{name}: unexpected dropped axioms: {val}");
    normalise(&val)
}

fn build_nested_empty_refutation_ontology(
    range_on_r3: bool,
    with_abox: bool,
    num_unrelated_or: usize,
) -> String {
    let mut s = String::from(
        "Prefix(:=<http://example.org/a76#>)\n\
         Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n\
         Ontology(<http://example.org/a76>\n\
           Declaration(Class(:Target))\n\
           Declaration(Class(:Block))\n\
           Declaration(Class(:Seed))\n\
           Declaration(Class(:Good))\n\
           Declaration(Class(:R1))\n\
           Declaration(Class(:R2))\n\
           Declaration(Class(:R3))\n\
           Declaration(ObjectProperty(:r1))\n\
           Declaration(ObjectProperty(:r2))\n\
           Declaration(ObjectProperty(:r3))\n\
           ObjectPropertyRange(:r1 :R1)\n\
           ObjectPropertyRange(:r2 :R2)\n",
    );
    if range_on_r3 {
        s.push_str("  ObjectPropertyRange(:r3 :R3)\n");
    }
    // EquivalentClasses(:Target, ∀r1.R1 ⊓ ∀r2.R2 ⊓ ∀r3.R3) forces the
    // nested disjunction `owl:Thing ⊑ Target ⊔ (∃r1.¬R1 ⊔ ∃r2.¬R2 ⊔ ∃r3.¬R3)`
    // onto every node. When all three ranges hold, each inner disjunct clashes
    // unconditionally with an empty filtered DDB refutation; inductive
    // empty-alternative witnesses prove the inner disjuncts and then the
    // nested disjunction unsatisfiable, avoiding 2^N chronological backtracking
    // over the unrelated disjunctions below.
    s.push_str(
        "  EquivalentClasses(:Target ObjectIntersectionOf(\
             ObjectAllValuesFrom(:r1 :R1) \
             ObjectAllValuesFrom(:r2 :R2) \
             ObjectAllValuesFrom(:r3 :R3)))\n\
           DisjointClasses(:Target :Block)\n\
           SubClassOf(:Good :Seed)\n",
    );
    for i in 0..num_unrelated_or {
        s.push_str(&format!(
            "  Declaration(Class(:P{i}))\n\
               Declaration(Class(:Q{i}))\n\
               SubClassOf(:Seed ObjectUnionOf(:P{i} :Q{i}))\n"
        ));
    }
    if with_abox {
        s.push_str(
            "  Declaration(NamedIndividual(:a1))\n\
               ClassAssertion(:Seed :a1)\n\
               ClassAssertion(:Block :a1)\n",
        );
    } else {
        s.push_str(
            "  Declaration(Class(:Bad))\n\
               SubClassOf(:Bad :Seed)\n\
               SubClassOf(:Bad :Block)\n",
        );
    }
    s.push_str(")\n");
    s
}

/// Regression for ore_ont_1123: nested empty-stored-refutation disjunctions
/// inside `native_nominal_consistency` behind 24 unrelated disjunctions must
/// prove inconsistency quickly without chronological blow-up.
#[test]
fn ore1123_nested_empty_refutation_inconsistent_abox() {
    let ofn = build_nested_empty_refutation_ontology(true, true, 24);
    for env in [
        &[][..],
        &[("KM_ROUTE", "ht_bridge"), ("KM_BRIDGE_PROBE_BUDGET_S", "10")][..],
    ] {
        let (cons, _, _) = classify_ofn("ore1123_inconsistent", &ofn, env);
        assert!(!cons, "expected inconsistent ontology for env={env:?}");
    }
}

/// Soundness control for ore_ont_1123: dropping `Range(r3, R3)` makes the
/// third inner disjunct `∃r3.¬R3` satisfiable, so the ontology is consistent
/// and witness probing must NOT falsely refute `¬Target`.
#[test]
fn ore1123_nested_empty_refutation_satisfiable_control() {
    let ofn = build_nested_empty_refutation_ontology(false, true, 10);
    for env in [
        &[][..],
        &[("KM_ROUTE", "ht_bridge"), ("KM_BRIDGE_PROBE_BUDGET_S", "10")][..],
    ] {
        let (cons, subs, unsat) = classify_ofn("ore1123_sat_control", &ofn, env);
        assert!(cons, "expected consistent ontology for env={env:?}");
        assert!(
            unsat.is_empty(),
            "expected no unsatisfiable classes for env={env:?}, got {unsat:?}"
        );
        assert!(
            !subs.contains(&("Good".into(), "Target".into())),
            "Good must not be subsumed by Target without Range(r3, R3)"
        );
    }
}

/// TBox-only variant of the ore_ont_1123 motif: `Bad` is unsatisfiable behind
/// 24 unrelated disjunctions while `Good ⊑ Target` holds and the ontology is
/// consistent.
#[test]
fn ore1123_nested_empty_refutation_tbox_unsat_class() {
    let ofn = build_nested_empty_refutation_ontology(true, false, 24);
    for env in [
        &[][..],
        &[("KM_ROUTE", "ht_bridge"), ("KM_BRIDGE_PROBE_BUDGET_S", "10")][..],
    ] {
        let (cons, subs, unsat) = classify_ofn("ore1123_tbox", &ofn, env);
        assert!(cons, "expected consistent TBox ontology for env={env:?}");
        assert_eq!(
            unsat,
            BTreeSet::from(["Bad".to_string(), "Block".to_string()]),
            "unexpected unsat classes for env={env:?}"
        );
        assert!(
            subs.contains(&("Good".into(), "Target".into())),
            "expected Good <= Target for env={env:?}, got {subs:?}"
        );
    }
}

/// Regression for F11 rework: nested empty-refutation motif WITH named
/// individuals (`n0` at individual_tag 0) and a satisfiable `¬{n0}` disjunct
/// behind unrelated disjunctions. Every route must stay consistent and agree
/// on the exact subsumption closure, never colliding query-root id 1 with
/// nominal `n0` (`-0 == 0`).
#[test]
fn ore1123_nominal_zero_and_mixed_false_witness_soundness() {
    let mut ofn = String::from(
        "Prefix(:=<http://example.org/a76nom#>)\n\
         Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n\
         Ontology(<http://example.org/a76nom>\n\
           Declaration(Class(:Target))\n\
           Declaration(Class(:R1))\n\
           Declaration(Class(:R2))\n\
           Declaration(Class(:Seed))\n\
           Declaration(Class(:C))\n\
           Declaration(Class(:B))\n\
           Declaration(ObjectProperty(:r1))\n\
           Declaration(ObjectProperty(:r2))\n\
           Declaration(NamedIndividual(:n0))\n\
           Declaration(NamedIndividual(:n1))\n\
           Declaration(NamedIndividual(:n2))\n\
           ObjectPropertyRange(:r1 :R1)\n\
           ObjectPropertyRange(:r2 :R2)\n\
           EquivalentClasses(:Target ObjectIntersectionOf(\
             ObjectAllValuesFrom(:r1 :R1) \
             ObjectAllValuesFrom(:r2 :R2) \
             ObjectComplementOf(ObjectOneOf(:n0))))\n\
           SubClassOf(:Target ObjectHasValue(:r1 :n1))\n\
           SubClassOf(:Target ObjectComplementOf(:R1))\n\
           ClassAssertion(:C :n1)\n\
           ClassAssertion(:B :n2)\n\
           ClassAssertion(:Seed :n2)\n\
           DisjointClasses(:B :C)\n",
    );
    for i in 0..8 {
        ofn.push_str(&format!(
            "  Declaration(Class(:P{i}))\n\
               Declaration(Class(:Q{i}))\n\
               SubClassOf(:Seed ObjectUnionOf(:P{i} :Q{i}))\n"
        ));
    }
    ofn.push_str(")\n");
    for env in [
        &[][..],
        &[("KM_ROUTE", "ht_bridge"), ("KM_BRIDGE_PROBE_BUDGET_S", "10")][..],
        &[
            ("KM_ROUTE", "ht_bridge"),
            ("KM_BRIDGE_NO_SATURATION", "1"),
            ("KM_BRIDGE_PROBE_BUDGET_S", "10"),
        ][..],
    ] {
        let (cons, subs, unsat) = classify_ofn("ore1123_nom0_mixed", &ofn, env);
        assert!(cons, "must remain consistent for env={env:?}");
        assert!(unsat.is_empty(), "expected no unsat classes, got {unsat:?}");
        assert!(
            subs.contains(&("R1".into(), "C".into())),
            "expected R1 <= C for env={env:?}, got {subs:?}"
        );
        assert!(
            subs.contains(&("B".into(), "Target".into())),
            "expected B <= Target for env={env:?}, got {subs:?}"
        );
        assert!(
            !subs.contains(&("B".into(), "C".into()))
                && !subs.contains(&("C".into(), "B".into())),
            "spurious B/C collapse for env={env:?}: {subs:?}"
        );
    }
}

/// Regression for F11 rework: nominal-bearing inconsistent ABox where
/// `owl:Thing ⊑ Target ⊔ (∃r1.¬R1 ⊔ ∃r2.¬R2)` sits behind 24 unrelated
/// disjunctions AND an explicit nominal `{n0}` is referenced in the TBox
/// (exercising the non-elided nominal consistency witness loop).
#[test]
fn ore1123_nominal_tbox_inconsistent_abox_witness_loop() {
    let mut ofn = String::from(
        "Prefix(:=<http://example.org/a76nominc#>)\n\
         Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n\
         Ontology(<http://example.org/a76nominc>\n\
           Declaration(Class(:Target))\n\
           Declaration(Class(:Block))\n\
           Declaration(Class(:Seed))\n\
           Declaration(Class(:Tag))\n\
           Declaration(Class(:R1))\n\
           Declaration(Class(:R2))\n\
           Declaration(ObjectProperty(:r1))\n\
           Declaration(ObjectProperty(:r2))\n\
           Declaration(NamedIndividual(:n0))\n\
           Declaration(NamedIndividual(:n1))\n\
           ObjectPropertyRange(:r1 :R1)\n\
           ObjectPropertyRange(:r2 :R2)\n\
           EquivalentClasses(:Target ObjectIntersectionOf(\
             ObjectAllValuesFrom(:r1 :R1) \
             ObjectAllValuesFrom(:r2 :R2)))\n\
           DisjointClasses(:Target :Block)\n\
           SubClassOf(ObjectOneOf(:n0) :Tag)\n\
           ClassAssertion(:Seed :n1)\n\
           ClassAssertion(:Block :n1)\n",
    );
    for i in 0..24 {
        ofn.push_str(&format!(
            "  Declaration(Class(:P{i}))\n\
               Declaration(Class(:Q{i}))\n\
               SubClassOf(:Seed ObjectUnionOf(:P{i} :Q{i}))\n"
        ));
    }
    ofn.push_str(")\n");
    for env in [
        &[][..],
        &[("KM_ROUTE", "ht_bridge"), ("KM_BRIDGE_PROBE_BUDGET_S", "10")][..],
    ] {
        let (cons, _, _) = classify_ofn("ore1123_nom_tbox_inc", &ofn, env);
        assert!(!cons, "expected inconsistent ontology for env={env:?}");
    }
}

/// Regression for F11 rework: closed object domain `owl:Thing ⊑ {n0}` with
/// data-property axioms and `DataUnionOf` must never return an unsound answer
/// (auto solves cleanly; forced `ht_bridge` defers on the blank-data-node gate),
/// and a non-closed nominal+datatype ontology that enters `ht_bridge` directly
/// must keep object-domain witness elimination separated from concrete data nodes.
#[test]
fn ore1123_closed_domain_with_data_union_soundness() {
    let closed_ofn = "\
Prefix(:=<http://example.org/a76dt#>)\n\
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n\
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n\
Ontology(<http://example.org/a76dt>\n\
  Declaration(Class(:A))\n\
  Declaration(Class(:B))\n\
  Declaration(DataProperty(:dp))\n\
  Declaration(NamedIndividual(:n0))\n\
  SubClassOf(owl:Thing ObjectOneOf(:n0))\n\
  ClassAssertion(:A :n0)\n\
  SubClassOf(:A DataSomeValuesFrom(:dp DataUnionOf(xsd:integer xsd:string)))\n\
  SubClassOf(:B DataAllValuesFrom(:dp xsd:boolean))\n\
  DisjointClasses(:A :B)\n\
)\n";
    let (cons, subs, unsat) = classify_ofn("ore1123_closed_dt_auto", closed_ofn, &[]);
    assert!(cons, "closed domain + DataUnionOf must be consistent");
    assert_eq!(
        unsat,
        BTreeSet::from(["B".to_string()]),
        "only B must be unsatisfiable, got {unsat:?}"
    );
    assert!(subs.is_empty(), "expected no non-trivial subs, got {subs:?}");

    let open_dt_ofn = "\
Prefix(:=<http://example.org/a76dt2#>)\n\
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n\
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n\
Ontology(<http://example.org/a76dt2>\n\
  Declaration(Class(:A))\n\
  Declaration(Class(:B))\n\
  Declaration(Class(:C))\n\
  Declaration(Class(:E))\n\
  Declaration(Class(:R0))\n\
  Declaration(Class(:Target))\n\
  Declaration(Class(:U))\n\
  Declaration(ObjectProperty(:r0))\n\
  Declaration(DataProperty(:dp))\n\
  Declaration(NamedIndividual(:n0))\n\
  Declaration(NamedIndividual(:n1))\n\
  Declaration(NamedIndividual(:n2))\n\
  ObjectPropertyRange(:r0 :R0)\n\
  SubClassOf(:U ObjectUnionOf(ObjectIntersectionOf(ObjectAllValuesFrom(:r0 :R0) ObjectComplementOf(ObjectOneOf(:n0))) :E))\n\
  SubClassOf(:U ObjectUnionOf(:B :Target))\n\
  SubClassOf(:E ObjectIntersectionOf(:B :C))\n\
  SubClassOf(:Target ObjectHasValue(:r0 :n1))\n\
  SubClassOf(:Target ObjectComplementOf(:R0))\n\
  SubClassOf(:A DataSomeValuesFrom(:dp DataUnionOf(xsd:integer xsd:string)))\n\
  ClassAssertion(:A :n0)\n\
  ClassAssertion(:C :n1)\n\
  ClassAssertion(:B :n2)\n\
  ClassAssertion(:U :n2)\n\
  DisjointClasses(:B :C)\n\
)\n";
    for env in [&[][..], &[("KM_ROUTE", "ht_bridge")][..]] {
        let (cons, subs, unsat) = classify_ofn("ore1123_open_dt", open_dt_ofn, env);
        assert!(cons, "open nominal + DataUnionOf must be consistent for env={env:?}");
        assert_eq!(
            unsat,
            BTreeSet::from(["E".to_string()]),
            "only E must be unsatisfiable for env={env:?}, got {unsat:?}"
        );
        assert!(
            subs.is_empty(),
            "expected no non-trivial subsumptions for env={env:?}, got {subs:?}"
        );
    }
}

/// Regression for ore_ont_3794 (OpenGALEN7 motif): a functional role `statusAttr`
/// with sub-role `hasAbnormality`, inverse super-role `invStatusAttr`, and
/// `CCIMPLALL` ALL-resolution on `isAbnormalityOf` that leaves the superseded
/// successor active under `invStatusAttr` must not mark `RichBearer` insufficient
/// and must produce exact route-independent classification (including across
/// DP-3 shuffle seeds).
#[test]
fn ore3794_functional_inverse_all_resolution_ghost_successor() {
    let ofn = "\
Prefix(:=<http://example.org/galen7#>)\n\
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n\
Ontology(<http://example.org/galen7>\n\
  Declaration(Class(:Bearer))\n\
  Declaration(Class(:RichBearer))\n\
  Declaration(Class(:Status))\n\
  Declaration(Class(:SpecialStatus))\n\
  Declaration(Class(:OtherStatus))\n\
  Declaration(Class(:Detected))\n\
  Declaration(ObjectProperty(:statusAttr))\n\
  Declaration(ObjectProperty(:invStatusAttr))\n\
  Declaration(ObjectProperty(:hasAbnormality))\n\
  Declaration(ObjectProperty(:isAbnormalityOf))\n\
  Declaration(ObjectProperty(:hasFeature))\n\
  Declaration(ObjectProperty(:isFeatureOf))\n\
  FunctionalObjectProperty(:statusAttr)\n\
  InverseObjectProperties(:statusAttr :invStatusAttr)\n\
  InverseObjectProperties(:hasAbnormality :isAbnormalityOf)\n\
  InverseObjectProperties(:hasFeature :isFeatureOf)\n\
  SubObjectPropertyOf(:hasAbnormality :statusAttr)\n\
  SubObjectPropertyOf(:hasFeature :statusAttr)\n\
  SubClassOf(:Status ObjectSomeValuesFrom(:hasAbnormality :Bearer))\n\
  SubClassOf(:OtherStatus ObjectSomeValuesFrom(:hasFeature :Bearer))\n\
  SubClassOf(:Bearer ObjectSomeValuesFrom(:invStatusAttr :Status))\n\
  SubClassOf(:Bearer ObjectSomeValuesFrom(:invStatusAttr :OtherStatus))\n\
  SubClassOf(:RichBearer :Bearer)\n\
  SubClassOf(:RichBearer ObjectAllValuesFrom(:isAbnormalityOf :SpecialStatus))\n\
  EquivalentClasses(:Detected ObjectIntersectionOf(:Bearer ObjectSomeValuesFrom(:invStatusAttr :SpecialStatus)))\n\
)\n";
    let baseline = classify_ofn(
        "ore3794_nosat",
        ofn,
        &[("KM_ROUTE", "ht_bridge"), ("KM_HT_NO_SATURATION", "1")],
    );
    assert!(baseline.0, "ontology must be consistent");
    assert!(baseline.2.is_empty(), "no unsatisfiable classes expected");
    assert!(
        baseline
            .1
            .contains(&("RichBearer".into(), "Detected".into())),
        "RichBearer <= Detected must hold, got {:?}",
        baseline.1
    );
    for env in [
        &[][..],
        &[("KM_ROUTE", "ht_bridge")][..],
        &[("KM_ROUTE", "ht_bridge"), ("KM_SAT_PRED_VERIFY_SHUFFLE", "1")][..],
        &[("KM_ROUTE", "ht_bridge"), ("KM_SAT_PRED_VERIFY_SHUFFLE", "7")][..],
    ] {
        let ans = classify_ofn("ore3794_motif", ofn, env);
        assert_eq!(ans, baseline, "answer mismatch for env={env:?}");
    }
}

/// Soundness control for ore_ont_3794 Case (e): making `isAbnormalityOf`
/// functional forbids duplicating its edges; the resulting clash on
/// `RichBearer` MUST be detected identically with and without saturation.
#[test]
fn ore3794_functional_inv_role_soundness_control() {
    let ofn = "\
Prefix(:=<http://example.org/galen7f#>)\n\
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n\
Ontology(<http://example.org/galen7f>\n\
  Declaration(Class(:Bearer))\n\
  Declaration(Class(:RichBearer))\n\
  Declaration(Class(:Status))\n\
  Declaration(Class(:SpecialStatus))\n\
  Declaration(Class(:DisjStatus))\n\
  Declaration(ObjectProperty(:statusAttr))\n\
  Declaration(ObjectProperty(:invStatusAttr))\n\
  Declaration(ObjectProperty(:hasAbnormality))\n\
  Declaration(ObjectProperty(:isAbnormalityOf))\n\
  FunctionalObjectProperty(:statusAttr)\n\
  FunctionalObjectProperty(:isAbnormalityOf)\n\
  InverseObjectProperties(:statusAttr :invStatusAttr)\n\
  InverseObjectProperties(:hasAbnormality :isAbnormalityOf)\n\
  SubObjectPropertyOf(:hasAbnormality :statusAttr)\n\
  SubClassOf(:Status ObjectSomeValuesFrom(:hasAbnormality :Bearer))\n\
  SubClassOf(:Bearer ObjectSomeValuesFrom(:invStatusAttr :Status))\n\
  SubClassOf(:RichBearer :Bearer)\n\
  SubClassOf(:RichBearer ObjectAllValuesFrom(:isAbnormalityOf :SpecialStatus))\n\
  SubClassOf(:RichBearer ObjectSomeValuesFrom(:isAbnormalityOf :DisjStatus))\n\
  DisjointClasses(:SpecialStatus :DisjStatus)\n\
)\n";
    let baseline = classify_ofn(
        "ore3794_func_nosat",
        ofn,
        &[("KM_ROUTE", "ht_bridge"), ("KM_HT_NO_SATURATION", "1")],
    );
    assert!(baseline.0);
    assert!(
        baseline.2.contains("RichBearer"),
        "RichBearer must be unsatisfiable when isAbnormalityOf is functional, got {:?}",
        baseline.2
    );
    for env in [&[][..], &[("KM_ROUTE", "ht_bridge")][..]] {
        let ans = classify_ofn("ore3794_func_ctrl", ofn, env);
        assert_eq!(ans, baseline, "answer mismatch for env={env:?}");
    }
}

/// Soundness control for ore_ont_3794 Case (e): an at-most cardinality
/// restriction on `dep` forbids duplicating edges; `RichBearer` MUST stay
/// unsatisfiable identically with and without saturation.
#[test]
fn ore3794_atmost_on_dep_soundness_control() {
    let ofn = "\
Prefix(:=<http://example.org/galen7c#>)\n\
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n\
Ontology(<http://example.org/galen7c>\n\
  Declaration(Class(:Bearer))\n\
  Declaration(Class(:RichBearer))\n\
  Declaration(Class(:Status))\n\
  Declaration(Class(:SpecialStatus))\n\
  Declaration(Class(:DisjStatus))\n\
  Declaration(ObjectProperty(:statusAttr))\n\
  Declaration(ObjectProperty(:invStatusAttr))\n\
  Declaration(ObjectProperty(:hasAbnormality))\n\
  Declaration(ObjectProperty(:isAbnormalityOf))\n\
  FunctionalObjectProperty(:statusAttr)\n\
  InverseObjectProperties(:statusAttr :invStatusAttr)\n\
  InverseObjectProperties(:hasAbnormality :isAbnormalityOf)\n\
  SubObjectPropertyOf(:hasAbnormality :statusAttr)\n\
  SubClassOf(:Status ObjectSomeValuesFrom(:hasAbnormality :Bearer))\n\
  SubClassOf(:Bearer ObjectSomeValuesFrom(:invStatusAttr :Status))\n\
  SubClassOf(:RichBearer :Bearer)\n\
  SubClassOf(:RichBearer ObjectAllValuesFrom(:isAbnormalityOf :SpecialStatus))\n\
  SubClassOf(:RichBearer ObjectSomeValuesFrom(:invStatusAttr :DisjStatus))\n\
  SubClassOf(:RichBearer ObjectMaxCardinality(1 :invStatusAttr owl:Thing))\n\
  DisjointClasses(:SpecialStatus :DisjStatus)\n\
)\n";
    let baseline = classify_ofn(
        "ore3794_card_nosat",
        ofn,
        &[("KM_ROUTE", "ht_bridge"), ("KM_HT_NO_SATURATION", "1")],
    );
    assert!(baseline.0);
    assert!(
        baseline.2.contains("RichBearer"),
        "RichBearer must be unsatisfiable under <=1 invStatusAttr, got {:?}",
        baseline.2
    );
    for env in [&[][..], &[("KM_ROUTE", "ht_bridge")][..]] {
        let ans = classify_ofn("ore3794_card_ctrl", ofn, env);
        assert_eq!(ans, baseline, "answer mismatch for env={env:?}");
    }
}

/// Regression for ore_ont_3794 backward-link repair on copy-dependent nodes:
/// a copy-dependent subclass `SubBearer ⊑ Bearer` inherits `(invStatusAttr, Status)`
/// from `Bearer` while adding `∀isAbnormalityOf.SpecialStatus` (and a second
/// sibling `UnsatSubBearer` adds `∀isAbnormalityOf.DisjStatus` disjoint from
/// `Status`). Both must match `KM_HT_NO_SATURATION=1` across routes and shuffle seeds.
#[test]
fn ore3794_copy_dependent_missing_backlink_all_propagation() {
    let ofn = "\
Prefix(:=<http://example.org/galen7dep#>)\n\
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n\
Ontology(<http://example.org/galen7dep>\n\
  Declaration(Class(:Bearer))\n\
  Declaration(Class(:MidBearer))\n\
  Declaration(Class(:SubBearer))\n\
  Declaration(Class(:UnsatSubBearer))\n\
  Declaration(Class(:Status))\n\
  Declaration(Class(:SpecialStatus))\n\
  Declaration(Class(:DisjStatus))\n\
  Declaration(Class(:Extra))\n\
  Declaration(Class(:DetectedSub))\n\
  Declaration(ObjectProperty(:statusAttr))\n\
  Declaration(ObjectProperty(:invStatusAttr))\n\
  Declaration(ObjectProperty(:hasAbnormality))\n\
  Declaration(ObjectProperty(:isAbnormalityOf))\n\
  FunctionalObjectProperty(:statusAttr)\n\
  InverseObjectProperties(:statusAttr :invStatusAttr)\n\
  InverseObjectProperties(:hasAbnormality :isAbnormalityOf)\n\
  SubObjectPropertyOf(:hasAbnormality :statusAttr)\n\
  SubClassOf(:Status ObjectSomeValuesFrom(:hasAbnormality :Bearer))\n\
  SubClassOf(:Bearer ObjectSomeValuesFrom(:invStatusAttr :Status))\n\
  SubClassOf(:MidBearer :Bearer)\n\
  SubClassOf(:MidBearer :Extra)\n\
  SubClassOf(:SubBearer :MidBearer)\n\
  SubClassOf(:SubBearer ObjectAllValuesFrom(:isAbnormalityOf :SpecialStatus))\n\
  SubClassOf(:UnsatSubBearer :MidBearer)\n\
  SubClassOf(:UnsatSubBearer ObjectAllValuesFrom(:isAbnormalityOf :DisjStatus))\n\
  DisjointClasses(:Status :DisjStatus)\n\
  EquivalentClasses(:DetectedSub ObjectIntersectionOf(:Extra ObjectSomeValuesFrom(:invStatusAttr :SpecialStatus)))\n\
)\n";
    let baseline = classify_ofn(
        "ore3794_dep_nosat",
        ofn,
        &[("KM_ROUTE", "ht_bridge"), ("KM_HT_NO_SATURATION", "1")],
    );
    assert!(baseline.0, "ontology must be consistent");
    assert!(
        baseline.2.contains("UnsatSubBearer"),
        "UnsatSubBearer must be unsatisfiable, got {:?}",
        baseline.2
    );
    assert!(
        baseline
            .1
            .contains(&("SubBearer".into(), "DetectedSub".into())),
        "SubBearer <= DetectedSub must hold, got {:?}",
        baseline.1
    );
    for env in [
        &[][..],
        &[("KM_ROUTE", "ht_bridge")][..],
        &[("KM_ROUTE", "ht_bridge"), ("KM_SAT_PRED_VERIFY_SHUFFLE", "1")][..],
        &[("KM_ROUTE", "ht_bridge"), ("KM_SAT_PRED_VERIFY_SHUFFLE", "7")][..],
    ] {
        let ans = classify_ofn("ore3794_dep", ofn, env);
        assert_eq!(ans, baseline, "answer mismatch for env={env:?}");
    }
}

/// Regression + soundness control for Case (e) multi-sub-role bundles:
/// 1. When `Status` carries BOTH sub-roles `hasAbnormality` and `hasFeature`
///    under `Functional(statusAttr)`, `RichBearer` classifies identically with
///    and without saturation.
/// 2. Adding `DisjointObjectProperties(isAbnormalityOf, isFeatureOf)` makes
///    `Status` and `Bearer` unsatisfiable identically with and without saturation.
#[test]
fn ore3794_multi_subrole_bundle_and_disjoint_soundness_control() {
    let base_ofn = "\
Prefix(:=<http://example.org/galen7m#>)\n\
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n\
Ontology(<http://example.org/galen7m>\n\
  Declaration(Class(:Bearer))\n\
  Declaration(Class(:RichBearer))\n\
  Declaration(Class(:Status))\n\
  Declaration(Class(:SpecialStatus))\n\
  Declaration(Class(:Detected))\n\
  Declaration(ObjectProperty(:statusAttr))\n\
  Declaration(ObjectProperty(:invStatusAttr))\n\
  Declaration(ObjectProperty(:hasAbnormality))\n\
  Declaration(ObjectProperty(:isAbnormalityOf))\n\
  Declaration(ObjectProperty(:hasFeature))\n\
  Declaration(ObjectProperty(:isFeatureOf))\n\
  FunctionalObjectProperty(:statusAttr)\n\
  InverseObjectProperties(:statusAttr :invStatusAttr)\n\
  InverseObjectProperties(:hasAbnormality :isAbnormalityOf)\n\
  InverseObjectProperties(:hasFeature :isFeatureOf)\n\
  SubObjectPropertyOf(:hasAbnormality :statusAttr)\n\
  SubObjectPropertyOf(:hasFeature :statusAttr)\n\
  SubClassOf(:Status ObjectSomeValuesFrom(:hasAbnormality :Bearer))\n\
  SubClassOf(:Status ObjectSomeValuesFrom(:hasFeature :Bearer))\n\
  SubClassOf(:Bearer ObjectSomeValuesFrom(:invStatusAttr :Status))\n\
  SubClassOf(:RichBearer :Bearer)\n\
  SubClassOf(:RichBearer ObjectAllValuesFrom(:isAbnormalityOf :SpecialStatus))\n\
  EquivalentClasses(:Detected ObjectIntersectionOf(:Bearer ObjectSomeValuesFrom(:invStatusAttr :SpecialStatus)))\n";
    let sat_ofn = format!("{base_ofn})\n");
    let disj_ofn = format!("{base_ofn}  DisjointObjectProperties(:isAbnormalityOf :isFeatureOf)\n)\n");

    let sat_base = classify_ofn(
        "ore3794_multi_nosat",
        &sat_ofn,
        &[("KM_ROUTE", "ht_bridge"), ("KM_HT_NO_SATURATION", "1")],
    );
    assert!(sat_base.0 && sat_base.2.is_empty());
    assert!(sat_base.1.contains(&("RichBearer".into(), "Detected".into())));
    for env in [&[][..], &[("KM_ROUTE", "ht_bridge")][..]] {
        assert_eq!(classify_ofn("ore3794_multi", &sat_ofn, env), sat_base);
    }

    let disj_base = classify_ofn(
        "ore3794_disj_nosat",
        &disj_ofn,
        &[("KM_ROUTE", "ht_bridge"), ("KM_HT_NO_SATURATION", "1")],
    );
    assert!(disj_base.0);
    assert!(
        disj_base.2.contains("Status") && disj_base.2.contains("Bearer"),
        "DisjointObjectProperties on functional sub-roles must make Status & Bearer unsat, got {:?}",
        disj_base.2
    );
    for env in [&[][..], &[("KM_ROUTE", "ht_bridge")][..]] {
        assert_eq!(classify_ofn("ore3794_disj", &disj_ofn, env), disj_base);
    }
}
