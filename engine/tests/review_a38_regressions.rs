//! Regression suite for a38 saturation completeness, bridge at-most,
//! inverse-only cardinality role handoff, and inverse-functional / super-role
//! hardening:
//! - OLDER-1: copy-dependent saturation nodes inheriting predecessor-merge
//!   extension links (`min_a37_f1_0269` + non-self-loop copy sibling).
//! - OLDER-2: `ObjectMaxCardinality(1 :f)` / `¬≥2 f.⊤` top-filler normalization,
//!   sub-role `qualification_representitive_successor_indi` guard (`≤1` and `≤2`),
//!   `≤0` ancestor criticality, and representative `last_successor_node` guard.
//! - OLDER-3: source-axiom role interning for inverse-only cardinality roles
//!   (`a37_f6_0013` no longer defers out of `ht_bridge`).
//! - MINOR-1: `InverseFunctionalObjectProperty` combined with `FunctionalObjectProperty`
//!   and completion leaf-only saturation caching.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

struct TempOfn(PathBuf);

impl TempOfn {
    fn new(stem: &str, body: &str) -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "km_review_a38_{}_{}_{}.ofn",
            std::process::id(),
            id,
            stem
        ));
        std::fs::write(&path, body).unwrap();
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

fn clean_km() -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_km"));
    for (k, _) in std::env::vars_os() {
        if k.to_string_lossy().starts_with("KM_") {
            cmd.env_remove(k);
        }
    }
    cmd.env("KM_THREADS", "1");
    cmd
}

#[derive(Debug, PartialEq, Eq)]
struct ClassifyAns {
    consistent: bool,
    unsat: BTreeSet<String>,
    subs: BTreeSet<(String, String)>,
}

fn run_classify(file: &Path, extra_env: &[(&str, &str)]) -> (ClassifyAns, String) {
    let mut cmd = clean_km();
    for &(k, v) in extra_env {
        cmd.env(k, v);
    }
    let out = cmd
        .args(["classify", "--lenient"])
        .arg(file)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "km classify {:?} {:?} failed (rc={:?}):\nstdout={}\nstderr={}",
        extra_env,
        file,
        out.status.code(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8(out.stdout).unwrap();
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    let v: serde_json::Value =
        serde_json::from_str(&stdout).unwrap_or_else(|e| panic!("bad json ({e}):\n{stdout}"));
    let consistent = v["consistent"].as_bool().unwrap();
    let unsat = v["unsatisfiable"]
        .as_array()
        .unwrap()
        .iter()
        .map(|s| s.as_str().unwrap().to_string())
        .collect();
    let subs = v["subsumptions"]
        .as_array()
        .unwrap()
        .iter()
        .map(|pair| {
            let a = pair.as_array().unwrap();
            (
                a[0].as_str().unwrap().to_string(),
                a[1].as_str().unwrap().to_string(),
            )
        })
        .collect();
    (
        ClassifyAns {
            consistent,
            unsat,
            subs,
        },
        stderr,
    )
}

fn assert_modes_match(stem: &str, ofn: &str) -> ClassifyAns {
    let f = TempOfn::new(stem, ofn);
    let (auto, _) = run_classify(f.path(), &[]);
    let (ht, _) = run_classify(f.path(), &[("KM_HT_FIRST_S", "30")]);
    let (nosat, _) = run_classify(
        f.path(),
        &[("KM_HT_FIRST_S", "30"), ("KM_HT_NO_SATURATION", "1")],
    );
    assert_eq!(auto, nosat, "{stem}: auto != nosat");
    assert_eq!(ht, nosat, "{stem}: ht_bridge != nosat");
    auto
}

#[test]
fn older1_min_a37_f1_0269_hub_entails_s1() {
    let ofn = r#"
Prefix(:=<http://example.org/a38o1#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/a38o1#min_a37_f1_0269>
  Declaration(Class(:Bad))
  Declaration(Class(:Hub))
  Declaration(Class(:S0))
  Declaration(Class(:S1))
  Declaration(Class(:S2))
  Declaration(ObjectProperty(:f0))
  Declaration(ObjectProperty(:f1))
  Declaration(ObjectProperty(:g))
  Declaration(ObjectProperty(:q0))
  Declaration(ObjectProperty(:q1))
  Declaration(ObjectProperty(:q2))
  Declaration(ObjectProperty(:r1))
  Declaration(ObjectProperty(:v))
  FunctionalObjectProperty(:f0)
  FunctionalObjectProperty(:f1)
  FunctionalObjectProperty(:g)
  SubObjectPropertyOf(:r1 ObjectInverseOf(:f0))
  SubObjectPropertyOf(:q0 :f0)
  SubObjectPropertyOf(:q0 ObjectInverseOf(:f1))
  SubObjectPropertyOf(:q1 :f1)
  SubObjectPropertyOf(:q1 ObjectInverseOf(:g))
  SubObjectPropertyOf(:q2 :f0)
  SubObjectPropertyOf(:q2 ObjectInverseOf(:g))
  SubClassOf(:Hub ObjectSomeValuesFrom(:r1 :Hub))
  SubClassOf(:Hub ObjectSomeValuesFrom(:q0 :S0))
  SubClassOf(:Hub ObjectSomeValuesFrom(:q1 :S1))
  SubClassOf(:S0 ObjectSomeValuesFrom(:v :S2))
  SubClassOf(:S2 ObjectAllValuesFrom(ObjectInverseOf(:v) ObjectAllValuesFrom(ObjectInverseOf(:q0) ObjectSomeValuesFrom(:q2 :Bad))))
)
"#;
    let ans = assert_modes_match("older1_min_a37_f1_0269", ofn);
    assert!(ans.consistent);
    assert!(ans.unsat.is_empty());
    assert!(ans.subs.contains(&(":Hub".into(), ":S1".into())));
    assert!(ans.subs.contains(&(":Hub".into(), ":S0".into())));
    assert!(ans.subs.contains(&(":Hub".into(), ":Bad".into())));
}

#[test]
fn older1_non_self_loop_copy_dependent_extension() {
    // 8-axiom non-self-loop witness where B is saturated before Z creates
    // copy(B) + E: without propagating B's predecessor-merge link q0⁻ (⊑ g)
    // to copy(B) + E, ∀g.¬Y sees zero g-successors and misses Z ⊑ ⊥.
    let ofn = r#"
Prefix(:=<http://example.org/a38o1c#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/a38o1c#copy_8ax>
  Declaration(Class(:B))
  Declaration(Class(:E))
  Declaration(Class(:S0))
  Declaration(Class(:Y))
  Declaration(Class(:Z))
  Declaration(ObjectProperty(:f0))
  Declaration(ObjectProperty(:g))
  Declaration(ObjectProperty(:p))
  Declaration(ObjectProperty(:q0))
  Declaration(ObjectProperty(:r1))
  FunctionalObjectProperty(:f0)
  SubObjectPropertyOf(:r1 ObjectInverseOf(:f0))
  SubObjectPropertyOf(:q0 :f0)
  SubObjectPropertyOf(:q0 ObjectInverseOf(:g))
  SubClassOf(:Y ObjectSomeValuesFrom(:q0 :S0))
  SubClassOf(:B ObjectSomeValuesFrom(:r1 :Y))
  SubClassOf(:E ObjectAllValuesFrom(:g ObjectComplementOf(:Y)))
  SubClassOf(:Z ObjectIntersectionOf(ObjectSomeValuesFrom(:p :B) ObjectAllValuesFrom(:p :E)))
)
"#;
    let ans = assert_modes_match("older1_copy_8ax", ofn);
    assert!(ans.consistent);
    assert!(ans.unsat.contains(":Z"));
    assert!(ans.subs.contains(&(":B".into(), ":S0".into())));
}

#[test]
fn older2_min_c1_12_local_atmost1_and_negated_atleast2() {
    let ofn_atmost = r#"
Prefix(:=<http://example.org/a38o2#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/a38o2#min_c1_12>
  Declaration(Class(:Base))
  Declaration(Class(:D1))
  Declaration(Class(:D2))
  Declaration(Class(:E))
  Declaration(Class(:K1))
  Declaration(Class(:NotK1))
  Declaration(Class(:Z_Test))
  Declaration(ObjectProperty(:f))
  Declaration(ObjectProperty(:r1))
  Declaration(ObjectProperty(:r2))
  Declaration(ObjectProperty(:w))
  Declaration(ObjectProperty(:w1))
  Declaration(ObjectProperty(:w2))
  SubObjectPropertyOf(:r1 :f)
  SubObjectPropertyOf(:r2 :f)
  SubObjectPropertyOf(:w1 :w)
  SubObjectPropertyOf(:w2 :w)
  SubObjectPropertyOf(:w2 ObjectInverseOf(:r2))
  SubClassOf(:E ObjectIntersectionOf(ObjectMaxCardinality(1 :f) ObjectSomeValuesFrom(:r1 :K1)))
  SubClassOf(:Z_Test ObjectIntersectionOf(:NotK1 ObjectMaxCardinality(1 :w :Base) ObjectSomeValuesFrom(:w1 :Base) ObjectAllValuesFrom(:w1 :E)))
  SubClassOf(:Z_Test ObjectUnionOf(ObjectIntersectionOf(:D1 ObjectSomeValuesFrom(:w2 :Base)) ObjectIntersectionOf(:D2 ObjectSomeValuesFrom(:w2 :Base))))
)
"#;
    let ans = assert_modes_match("older2_min_c1_12", ofn_atmost);
    assert!(ans.consistent);
    assert!(ans.subs.contains(&(":Z_Test".into(), ":K1".into())));

    // Same logic written with ¬(≥2 f.⊤) instead of ≤1 f.⊤.
    let ofn_neg_atleast = ofn_atmost.replace(
        "ObjectMaxCardinality(1 :f)",
        "ObjectComplementOf(ObjectMinCardinality(2 :f owl:Thing))",
    );
    let ans2 = assert_modes_match("older2_neg_atleast2", &ofn_neg_atleast);
    assert!(ans2.consistent);
    assert!(ans2.subs.contains(&(":Z_Test".into(), ":K1".into())));
}

#[test]
fn older2_subrole_representative_atmost1_and_atmost2() {
    // Qualified ≤1 w.Base with sub-role w2 ⊑ w pointing to the representative
    // node Base (no functional property at all, only ∀r2.K1).
    let ofn1 = r#"
Prefix(:=<http://example.org/a38o2s1#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/a38o2s1#sib1>
  Declaration(Class(:Base))
  Declaration(Class(:E))
  Declaration(Class(:K1))
  Declaration(Class(:Z))
  Declaration(ObjectProperty(:r2))
  Declaration(ObjectProperty(:w))
  Declaration(ObjectProperty(:w1))
  Declaration(ObjectProperty(:w2))
  SubObjectPropertyOf(:w1 :w)
  SubObjectPropertyOf(:w2 :w)
  SubObjectPropertyOf(:w2 ObjectInverseOf(:r2))
  SubClassOf(:E ObjectAllValuesFrom(:r2 :K1))
  SubClassOf(:Z ObjectIntersectionOf(ObjectMaxCardinality(1 :w :Base) ObjectSomeValuesFrom(:w1 :Base) ObjectAllValuesFrom(:w1 :E) ObjectSomeValuesFrom(:w2 :Base)))
)
"#;
    let ans1 = assert_modes_match("older2_subrole_rep_1", ofn1);
    assert!(ans1.subs.contains(&(":Z".into(), ":K1".into())));

    // Qualified ≤2 w.Base (3 successors, two disjoint E1/E2 plus sub-role w2 to Base).
    let ofn2 = r#"
Prefix(:=<http://example.org/a38o2s2#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/a38o2s2#sib2>
  Declaration(Class(:Base))
  Declaration(Class(:E1))
  Declaration(Class(:E2))
  Declaration(Class(:K1))
  Declaration(Class(:Z))
  Declaration(ObjectProperty(:r2))
  Declaration(ObjectProperty(:w))
  Declaration(ObjectProperty(:w1a))
  Declaration(ObjectProperty(:w1b))
  Declaration(ObjectProperty(:w2))
  SubObjectPropertyOf(:w1a :w)
  SubObjectPropertyOf(:w1b :w)
  SubObjectPropertyOf(:w2 :w)
  SubObjectPropertyOf(:w2 ObjectInverseOf(:r2))
  DisjointClasses(:E1 :E2)
  SubClassOf(:E1 ObjectAllValuesFrom(:r2 :K1))
  SubClassOf(:E2 ObjectAllValuesFrom(:r2 :K1))
  SubClassOf(:Z ObjectIntersectionOf(
    ObjectMaxCardinality(2 :w :Base)
    ObjectSomeValuesFrom(:w1a :Base) ObjectAllValuesFrom(:w1a :E1)
    ObjectSomeValuesFrom(:w1b :Base) ObjectAllValuesFrom(:w1b :E2)
    ObjectSomeValuesFrom(:w2 :Base)
  ))
)
"#;
    let ans2 = assert_modes_match("older2_subrole_rep_2", ofn2);
    assert!(ans2.subs.contains(&(":Z".into(), ":K1".into())));
}

#[test]
fn older2_atmost1_representative_does_not_clobber_last_successor() {
    // E has ≤1 f.⊤, ∃r1.K1 (r1 ⊑ f), AND ∃f.⊤ (the representative of ⊤ via f).
    // Under Z ⊑ ∃w2.E with w2 ⊑ f⁻, Z must merge with K1 (not be exempted via ⊤).
    let ofn = r#"
Prefix(:=<http://example.org/a38o2rep#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/a38o2rep#rep_last>
  Declaration(Class(:E))
  Declaration(Class(:K1))
  Declaration(Class(:Z))
  Declaration(ObjectProperty(:f))
  Declaration(ObjectProperty(:r1))
  Declaration(ObjectProperty(:w2))
  SubObjectPropertyOf(:r1 :f)
  SubObjectPropertyOf(:w2 ObjectInverseOf(:f))
  SubClassOf(:E ObjectIntersectionOf(ObjectMaxCardinality(1 :f) ObjectSomeValuesFrom(:r1 :K1) ObjectSomeValuesFrom(:f owl:Thing)))
  SubClassOf(:Z ObjectSomeValuesFrom(:w2 :E))
)
"#;
    let ans = assert_modes_match("older2_rep_last_succ", ofn);
    assert!(ans.consistent);
    assert!(ans.subs.contains(&(":Z".into(), ":K1".into())));
}

#[test]
fn older3_inverse_only_cardinality_role_classifies_in_ht_bridge() {
    // Exact a37_f6_0013 ontology: `:g` appears solely inside
    // `ObjectMinCardinality(2 ObjectInverseOf(:g) :C5)`.
    let ofn = r#"
Prefix(:=<http://example.org/a37f#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/a37f#a37_f6_0013>
  Declaration(Class(:C0))
  Declaration(Class(:C1))
  Declaration(Class(:C2))
  Declaration(Class(:C3))
  Declaration(Class(:C4))
  Declaration(Class(:C5))
  Declaration(ObjectProperty(:f))
  Declaration(ObjectProperty(:g))
  Declaration(ObjectProperty(:p))
  Declaration(ObjectProperty(:r1))
  Declaration(ObjectProperty(:r2))
  Declaration(NamedIndividual(:a0))
  Declaration(NamedIndividual(:a1))
  FunctionalObjectProperty(:f)
  SubObjectPropertyOf(:r1 ObjectInverseOf(:f))
  SubObjectPropertyOf(:r2 ObjectInverseOf(:f))
  DifferentIndividuals(:a0 :a1)
  DisjointClasses(:C2 :C3)
  DisjointClasses(:C0 :C3)
  DisjointClasses(:C0 :C2)
  ClassAssertion(ObjectComplementOf(:C5) :a0)
  ClassAssertion(ObjectComplementOf(:C2) :a1)
  ObjectPropertyAssertion(:f :a0 :a1)
  SubClassOf(:C2 ObjectMaxCardinality(2 :p :C2))
  SubClassOf(:C5 ObjectSomeValuesFrom(ObjectInverseOf(:r1) ObjectIntersectionOf(ObjectOneOf(:a0) :C3)))
  SubClassOf(:C3 ObjectHasValue(:f :a1))
  SubClassOf(:C5 ObjectMaxCardinality(1 :p :C5))
  SubClassOf(:C5 ObjectSomeValuesFrom(ObjectInverseOf(:r1) :C3))
  SubClassOf(:C3 ObjectSomeValuesFrom(:r1 ObjectIntersectionOf(ObjectOneOf(:a0) ObjectComplementOf(:C3))))
  SubClassOf(:C4 ObjectMaxCardinality(2 ObjectInverseOf(:f) :C1))
  SubClassOf(:C2 ObjectUnionOf(:C1 :C0))
  SubClassOf(:C3 ObjectSomeValuesFrom(ObjectInverseOf(:p) ObjectIntersectionOf(ObjectOneOf(:a1) :C1)))
  SubClassOf(:C5 ObjectMinCardinality(2 ObjectInverseOf(:g) :C5))
  SubClassOf(:C3 ObjectMaxCardinality(1 ObjectInverseOf(:p)))
  SubClassOf(:C3 ObjectMaxCardinality(1 :f :C4))
)
"#;
    let f = TempOfn::new("older3_a37_f6_0013", ofn);
    let (auto, _) = run_classify(f.path(), &[]);
    let (ht, stderr) = run_classify(f.path(), &[("KM_HT_FIRST_S", "30"), ("KM_HT_STATS", "1")]);
    let (nosat, _) = run_classify(
        f.path(),
        &[("KM_HT_FIRST_S", "30"), ("KM_HT_NO_SATURATION", "1")],
    );
    assert!(
        !stderr.contains("unsupported=1"),
        "ht_bridge must not defer on inverse-only cardinality role: {stderr}"
    );
    assert_eq!(auto, nosat);
    assert_eq!(ht, nosat);
    assert!(auto.consistent);
}

#[test]
fn minor1_inverse_functional_with_leaf_cache_and_functional_super() {
    let ofn = r#"
Prefix(:=<http://example.org/a38m1#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/a38m1#minor1>
  Declaration(Class(:A1))
  Declaration(Class(:A2))
  Declaration(Class(:B))
  Declaration(Class(:C))
  Declaration(Class(:D))
  Declaration(Class(:K))
  Declaration(Class(:P))
  Declaration(Class(:Q))
  Declaration(Class(:Z))
  Declaration(ObjectProperty(:f))
  Declaration(ObjectProperty(:p))
  Declaration(ObjectProperty(:r))
  Declaration(ObjectProperty(:w))
  InverseFunctionalObjectProperty(:r)
  FunctionalObjectProperty(:f)
  SubObjectPropertyOf(:w ObjectInverseOf(:f))
  SubClassOf(:Q ObjectSomeValuesFrom(:p :P))
  SubClassOf(:P ObjectIntersectionOf(ObjectSomeValuesFrom(:r :C) ObjectSomeValuesFrom(:f :D)))
  SubClassOf(:C ObjectUnionOf(
    ObjectIntersectionOf(:A1 ObjectSomeValuesFrom(ObjectInverseOf(:r) ObjectIntersectionOf(:K ObjectAllValuesFrom(:f :B))))
    ObjectIntersectionOf(:A2 ObjectSomeValuesFrom(ObjectInverseOf(:r) ObjectIntersectionOf(:K ObjectAllValuesFrom(:f :B))))
  ))
  SubClassOf(:Z ObjectIntersectionOf(ObjectSomeValuesFrom(:w :P) ObjectComplementOf(:B)))
)
"#;
    let ans = assert_modes_match("minor1_invfunc_leaf", ofn);
    assert!(ans.consistent);
    assert!(ans.unsat.contains(":Z"));
    assert!(ans.subs.contains(&(":P".into(), ":K".into())));
}

#[test]
fn a10_r1_f_a_0358_reflexive_unqualified_atmost_terminates() {
    // Regression from a18/a10_r1/f_A_0358.ofn: unqualified `<=1 :r4.T` on the
    // left of a GCI plus reflexive `:r1 <= :r4` and `ObjectHasSelf(:r2)` with
    // `Functional(:r2)` + `exists :r2.:C6` relies on OPT B4a counting the
    // blocker's live self-loop so A-blocking terminates.
    let ofn = r#"
Prefix(:=<http://example.org/a10#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/a10/f_A_10359>
  Declaration(Class(:C0)) Declaration(Class(:C1)) Declaration(Class(:C2))
  Declaration(Class(:C3)) Declaration(Class(:C4)) Declaration(Class(:C5))
  Declaration(Class(:C6)) Declaration(Class(:C7)) Declaration(Class(:C8))
  Declaration(Class(:C9)) Declaration(Class(:C10))
  Declaration(ObjectProperty(:r0)) Declaration(ObjectProperty(:r1))
  Declaration(ObjectProperty(:r2)) Declaration(ObjectProperty(:r3))
  Declaration(ObjectProperty(:r4))
  SubObjectPropertyOf(:r0 :r1)
  SubObjectPropertyOf(:r0 :r2)
  SubObjectPropertyOf(:r0 :r4)
  SubObjectPropertyOf(:r1 :r2)
  SubObjectPropertyOf(ObjectInverseOf(:r1) :r3)
  SubObjectPropertyOf(:r1 :r4)
  InverseFunctionalObjectProperty(:r1)
  ReflexiveObjectProperty(:r1)
  FunctionalObjectProperty(:r2)
  ObjectPropertyDomain(:r2 :C8)
  DisjointClasses(:C9 :C7)
  DisjointClasses(:C1 :C10)
  SubClassOf(:C0 ObjectIntersectionOf(:C3 ObjectSomeValuesFrom(:r2 :C6)))
  SubClassOf(:C5 ObjectMaxCardinality(0 ObjectInverseOf(:r4) :C4))
  SubClassOf(:C2 ObjectSomeValuesFrom(ObjectInverseOf(:r3) :C8))
  SubClassOf(ObjectMaxCardinality(1 :r4) :C2)
  SubClassOf(:C3 ObjectAllValuesFrom(:r4 :C0))
  SubClassOf(:C1 ObjectUnionOf(ObjectAllValuesFrom(ObjectInverseOf(:r4) :C2) ObjectComplementOf(:C5)))
  SubClassOf(:C3 ObjectHasSelf(:r3))
  SubClassOf(:C7 ObjectIntersectionOf(:C5 ObjectHasSelf(:r1)))
  SubClassOf(ObjectSomeValuesFrom(:r4 :C3) :C7)
  SubClassOf(:C3 ObjectSomeValuesFrom(:r4 :C8))
  SubClassOf(:C5 ObjectSomeValuesFrom(ObjectInverseOf(:r2) :C8))
  SubClassOf(:C2 ObjectIntersectionOf(:C8 ObjectSomeValuesFrom(:r0 :C5)))
  SubClassOf(:C1 ObjectAllValuesFrom(:r2 ObjectComplementOf(:C2)))
  SubClassOf(:C0 ObjectHasSelf(:r2))
  SubClassOf(:C9 ObjectMaxCardinality(1 :r1 :C6))
  SubClassOf(ObjectHasSelf(:r0) :C10)
  SubClassOf(:C5 ObjectUnionOf(ObjectAllValuesFrom(:r4 ObjectComplementOf(:C1)) :C9 ObjectComplementOf(ObjectHasSelf(:r4))))
  SubClassOf(:C4 ObjectAllValuesFrom(:r2 :C4))
)
"#;
    let ans = assert_modes_match("a10_f_a_0358", ofn);
    assert!(ans.consistent);
}

#[test]
fn blocker1_a43_bare_orig_func_atmost3_and_no_or_witnesses() {
    // a43 BLOCKER-1 witnesses (`b1_bare_10ax`, `b1_orig_10ax`, `b1_bare_func`,
    // `b1_atmost3_10ax`, `b1_thing_10ax`, `b1_no_or_9ax`) plus OLDER-1
    // (`older1_f03_1457_10ax`, `older_s08_2714_6ax`).
    let bare = r#"
Prefix(:=<http://example.org/a43f#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/a43f#b1_bare>
  Declaration(Class(:Base)) Declaration(Class(:D1)) Declaration(Class(:D2))
  Declaration(Class(:E)) Declaration(Class(:K1)) Declaration(Class(:Z))
  Declaration(ObjectProperty(:f)) Declaration(ObjectProperty(:r1)) Declaration(ObjectProperty(:r2))
  Declaration(ObjectProperty(:w)) Declaration(ObjectProperty(:w1)) Declaration(ObjectProperty(:w2))
  SubObjectPropertyOf(:r1 :f) SubObjectPropertyOf(:r2 :f)
  SubObjectPropertyOf(:w1 :w) SubObjectPropertyOf(:w2 :w)
  SubObjectPropertyOf(:w2 ObjectInverseOf(:r2))
  SubClassOf(:E ObjectIntersectionOf(ObjectMaxCardinality(1 :f) ObjectSomeValuesFrom(:r1 :K1)))
  SubClassOf(:Z ObjectIntersectionOf(ObjectComplementOf(ObjectMinCardinality(4 :w)) ObjectSomeValuesFrom(:w1 :Base) ObjectAllValuesFrom(:w1 :E)))
  SubClassOf(:Z ObjectUnionOf(ObjectIntersectionOf(:D1 ObjectSomeValuesFrom(:w2 :Base)) ObjectIntersectionOf(:D2 ObjectSomeValuesFrom(:w2 :Base))))
  SubClassOf(:Z ObjectMinCardinality(3 :w1))
  SubClassOf(:E ObjectSomeValuesFrom(:r2 :D2))
)
"#;
    let ans_bare = assert_modes_match("b1_bare_10ax", bare);
    assert!(ans_bare.consistent);
    assert!(ans_bare.subs.contains(&(":Z".into(), ":D2".into())));
    assert!(ans_bare.subs.contains(&(":Z".into(), ":K1".into())));

    // `ObjectComplementOf(owl:Nothing)` spelling (`b1_orig_10ax`), direct `ObjectMaxCardinality(3 :w)`
    // (`b1_atmost3_10ax`), and `owl:Thing` filler (`b1_thing_10ax`).
    let orig = bare
        .replace(
            "ObjectMaxCardinality(1 :f)",
            "ObjectMaxCardinality(1 :f ObjectComplementOf(owl:Nothing))",
        )
        .replace(
            "ObjectMinCardinality(4 :w)",
            "ObjectMinCardinality(4 :w ObjectComplementOf(owl:Nothing))",
        )
        .replace(
            "ObjectMinCardinality(3 :w1)",
            "ObjectMinCardinality(3 :w1 ObjectComplementOf(owl:Nothing))",
        );
    assert_eq!(assert_modes_match("b1_orig_10ax", &orig), ans_bare);

    let atmost3 = orig.replace(
        "ObjectComplementOf(ObjectMinCardinality(4 :w ObjectComplementOf(owl:Nothing)))",
        "ObjectMaxCardinality(3 :w)",
    );
    assert_eq!(assert_modes_match("b1_atmost3_10ax", &atmost3), ans_bare);

    let thing = bare
        .replace(
            "ObjectMaxCardinality(1 :f)",
            "ObjectMaxCardinality(1 :f owl:Thing)",
        )
        .replace(
            "ObjectMinCardinality(4 :w)",
            "ObjectMinCardinality(4 :w owl:Thing)",
        )
        .replace(
            "ObjectMinCardinality(3 :w1)",
            "ObjectMinCardinality(3 :w1 owl:Thing)",
        );
    assert_eq!(assert_modes_match("b1_thing_10ax", &thing), ans_bare);

    // FunctionalObjectProperty spelling (also failed on base a40-base).
    let func = bare.replace(
        "ObjectMaxCardinality(1 :f)",
        "owl:Thing",
    ).replace(
        "SubObjectPropertyOf(:r1 :f)",
        "FunctionalObjectProperty(:f)\n  SubObjectPropertyOf(:r1 :f)",
    );
    let ans_func = assert_modes_match("b1_bare_func", &func);
    assert!(ans_func.subs.contains(&(":Z".into(), ":D2".into())));
    assert!(ans_func.subs.contains(&(":Z".into(), ":K1".into())));

    // Disjunction-free 7-axiom witness (`b1_no_or_9ax`).
    let no_or = r#"
Prefix(:=<http://example.org/a43#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/a43#b1_no_or>
  Declaration(Class(:Base)) Declaration(Class(:D2)) Declaration(Class(:E))
  Declaration(Class(:K1)) Declaration(Class(:Z))
  Declaration(ObjectProperty(:f)) Declaration(ObjectProperty(:r1)) Declaration(ObjectProperty(:r2))
  Declaration(ObjectProperty(:w)) Declaration(ObjectProperty(:w1)) Declaration(ObjectProperty(:w2))
  SubObjectPropertyOf(:r1 :f) SubObjectPropertyOf(:r2 :f)
  SubObjectPropertyOf(:w1 :w) SubObjectPropertyOf(:w2 :w)
  SubObjectPropertyOf(:w2 ObjectInverseOf(:r2))
  SubClassOf(:E ObjectIntersectionOf(ObjectMaxCardinality(1 :f) ObjectSomeValuesFrom(:r1 :K1) ObjectSomeValuesFrom(:r2 :D2)))
  SubClassOf(:Z ObjectIntersectionOf(ObjectMaxCardinality(3 :w) ObjectMinCardinality(3 :w1) ObjectSomeValuesFrom(:w1 :Base) ObjectAllValuesFrom(:w1 :E) ObjectSomeValuesFrom(:w2 :Base)))
)
"#;
    let ans_no_or = assert_modes_match("b1_no_or_9ax", no_or);
    assert!(ans_no_or.subs.contains(&(":Z".into(), ":D2".into())));
    assert!(ans_no_or.subs.contains(&(":Z".into(), ":K1".into())));

    // 4-logical-axiom OLDER-1 isolation witness (`older_s08_2714_6ax`).
    let older_6ax = r#"
Prefix(:=<http://example.org/a43#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/a43#older_s08_2714_6ax>
  Declaration(Class(:Base)) Declaration(Class(:E)) Declaration(Class(:K)) Declaration(Class(:Z))
  Declaration(ObjectProperty(:w)) Declaration(ObjectProperty(:w1)) Declaration(ObjectProperty(:w2))
  SubObjectPropertyOf(:w1 :w) SubObjectPropertyOf(:w2 :w)
  SubClassOf(:E ObjectAllValuesFrom(ObjectInverseOf(:w2) :K))
  SubClassOf(:Z ObjectIntersectionOf(ObjectMaxCardinality(3 :w) ObjectMinCardinality(3 :w1) ObjectSomeValuesFrom(:w1 :Base) ObjectAllValuesFrom(:w1 :E) ObjectSomeValuesFrom(:w2 :Base)))
)
"#;
    let ans_6ax = assert_modes_match("older_s08_2714_6ax", older_6ax);
    assert!(ans_6ax.subs.contains(&(":Z".into(), ":K".into())));

    // a43 Wave 2 OLDER-1 hit (`older1_f03_1457_10ax`).
    let older_1457 = r#"
Prefix(:=<http://example.org/a43f#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/a43f#a43_f03_1457>
  Declaration(Class(:Base)) Declaration(Class(:C)) Declaration(Class(:D1)) Declaration(Class(:D2))
  Declaration(Class(:E)) Declaration(Class(:TopA)) Declaration(Class(:Z))
  Declaration(ObjectProperty(:f)) Declaration(ObjectProperty(:r1)) Declaration(ObjectProperty(:r2))
  Declaration(ObjectProperty(:w)) Declaration(ObjectProperty(:w1)) Declaration(ObjectProperty(:w2))
  SubClassOf(owl:Thing :TopA)
  SubObjectPropertyOf(:r2 :f) SubObjectPropertyOf(:w1 :w) SubObjectPropertyOf(:w2 :w)
  SubObjectPropertyOf(:w2 ObjectInverseOf(:r2))
  SubClassOf(:E ObjectIntersectionOf(ObjectMaxCardinality(1 :f) ObjectMinCardinality(1 :r1)))
  SubClassOf(:E ObjectSomeValuesFrom(:f :C))
  SubClassOf(:Z ObjectIntersectionOf(ObjectMaxCardinality(3 :w) ObjectSomeValuesFrom(:w1 :Base) ObjectAllValuesFrom(:w1 :E)))
  SubClassOf(:Z ObjectUnionOf(ObjectIntersectionOf(:D1 ObjectSomeValuesFrom(:w2 :Base)) ObjectIntersectionOf(:D2 ObjectSomeValuesFrom(:w2 :Base))))
  SubClassOf(:TopA ObjectMinCardinality(3 :w1))
)
"#;
    let ans_1457 = assert_modes_match("older1_f03_1457", older_1457);
    assert!(ans_1457.subs.contains(&(":Z".into(), ":C".into())));
}

#[test]
fn blocker1_sibling_phase1_distinctness_propagation_witnesses() {
    // Both failed in default `auto` on base `a40-base` and `a38-v6`:
    // Phase-1 folding of `EA -> EAB` must propagate distinctness `(EA, EB)` onto `EAB`
    // so `EB` cannot also fold into `EAB`.
    let p1_v1 = r#"
Prefix(:=<http://example.org/a38r2#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/a38r2#b1_phase1_distint_v1>
  Declaration(Class(:E)) Declaration(Class(:EA)) Declaration(Class(:EB))
  Declaration(Class(:EAB)) Declaration(Class(:C)) Declaration(Class(:K)) Declaration(Class(:Z))
  Declaration(ObjectProperty(:w)) Declaration(ObjectProperty(:w1)) Declaration(ObjectProperty(:w2))
  SubObjectPropertyOf(:w1 :w) SubObjectPropertyOf(:w2 :w)
  SubClassOf(:EA :E) SubClassOf(:EB :E) SubClassOf(:EAB :EA) SubClassOf(:EAB :EB)
  SubClassOf(:E ObjectAllValuesFrom(ObjectInverseOf(:w2) :K))
  SubClassOf(:Z ObjectIntersectionOf(
    ObjectMaxCardinality(2 :w)
    ObjectMinCardinality(2 :w1 :E)
    ObjectSomeValuesFrom(:w1 :EA)
    ObjectSomeValuesFrom(:w1 :EB)
    ObjectSomeValuesFrom(:w1 :EAB)
    ObjectSomeValuesFrom(:w2 :C)
  ))
)
"#;
    let ans_v1 = assert_modes_match("b1_phase1_distint_v1", p1_v1);
    assert!(ans_v1.consistent);
    assert!(ans_v1.subs.contains(&(":Z".into(), ":K".into())));

    let p1_card3 = r#"
Prefix(:=<http://example.org/a38r2#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/a38r2#b1_phase1_distint_card3>
  Declaration(Class(:E)) Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C))
  Declaration(Class(:ABC)) Declaration(Class(:X)) Declaration(Class(:K)) Declaration(Class(:Z))
  Declaration(ObjectProperty(:w)) Declaration(ObjectProperty(:w1)) Declaration(ObjectProperty(:w2))
  SubObjectPropertyOf(:w1 :w) SubObjectPropertyOf(:w2 :w)
  SubClassOf(:A :E) SubClassOf(:B :E) SubClassOf(:C :E)
  SubClassOf(:ABC ObjectIntersectionOf(:A :B :C))
  SubClassOf(:E ObjectAllValuesFrom(ObjectInverseOf(:w2) :K))
  SubClassOf(:Z ObjectIntersectionOf(
    ObjectMaxCardinality(3 :w)
    ObjectMinCardinality(3 :w1 :E)
    ObjectSomeValuesFrom(:w1 :A)
    ObjectSomeValuesFrom(:w1 :B)
    ObjectSomeValuesFrom(:w1 :C)
    ObjectMinCardinality(2 :w1 :ABC)
    ObjectSomeValuesFrom(:w2 :X)
  ))
)
"#;
    let ans_c3 = assert_modes_match("b1_phase1_distint_card3", p1_card3);
    assert!(ans_c3.consistent);
    assert!(ans_c3.subs.contains(&(":Z".into(), ":K".into())));
}

#[test]
fn blocker2_and_older2_singleton_datatype_cardinality_witnesses() {
    // a43 BLOCKER-2 (`b2_min_3ax`, `b2_orig_5ax`), OLDER-2 (`older2_f10_0399_2ax`),
    // plus delayed cardinality bump, sub-data-property, OR-branch, and size-2 pigeonhole.
    let b2_min = r#"
Prefix(:=<http://example.org/a43#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a43#b2_min_3ax>
  Declaration(Class(:C2)) Declaration(ObjectProperty(:g)) Declaration(DataProperty(:dp2))
  SubClassOf(:C2 DataMinCardinality(2 :dp2 xsd:integer))
  SubClassOf(:C2 DataAllValuesFrom(:dp2 DataOneOf("2"^^xsd:integer)))
  SubClassOf(:C2 ObjectComplementOf(ObjectMaxCardinality(1 ObjectInverseOf(:g))))
)
"#;
    let ans = assert_modes_match("b2_min_3ax", b2_min);
    assert!(ans.consistent);
    assert!(ans.unsat.contains(":C2"));

    let b2_orig = r#"
Prefix(:=<http://example.org/a43f#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a43f#a43_f10_0112>
  Declaration(Class(:C0)) Declaration(Class(:C2)) Declaration(Class(:C4))
  Declaration(ObjectProperty(:g)) Declaration(ObjectProperty(:r1)) Declaration(DataProperty(:dp2))
  SubClassOf(:C2 DataMinCardinality(2 :dp2 xsd:integer))
  SubClassOf(:C0 DataAllValuesFrom(:dp2 DataOneOf("2"^^xsd:integer)))
  SubClassOf(:C4 ObjectAllValuesFrom(:r1 :C2))
  SubClassOf(:C2 ObjectComplementOf(ObjectMaxCardinality(1 ObjectInverseOf(:g))))
  SubClassOf(:C4 ObjectSomeValuesFrom(:r1 :C0))
)
"#;
    let ans_orig = assert_modes_match("b2_orig_5ax", b2_orig);
    assert!(ans_orig.consistent);
    assert!(ans_orig.unsat.contains(":C4"));

    let older2 = r#"
Prefix(:=<http://example.org/a43f#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a43f#older2_f10_0399_2ax>
  Declaration(Class(:C2)) Declaration(DataProperty(:dp2))
  SubClassOf(:C2 DataAllValuesFrom(:dp2 DataOneOf("3"^^xsd:integer)))
  SubClassOf(:C2 DataMinCardinality(2 :dp2))
)
"#;
    let ans_o2 = assert_modes_match("older2_f10_0399_2ax", older2);
    assert!(ans_o2.consistent);
    assert!(ans_o2.unsat.contains(":C2"));

    // Delayed cardinality bump (`∃ + ∀` at card 1, then subclass adds `≥2`),
    // sub-data-property, and OR-branches.
    let delayed = r#"
Prefix(:=<http://example.org/a38r2#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a38r2#dt_delayed_bump>
  Declaration(Class(:C)) Declaration(Class(:D)) Declaration(DataProperty(:dp))
  Declaration(ObjectProperty(:g))
  SubClassOf(:D DataSomeValuesFrom(:dp xsd:integer))
  SubClassOf(:D DataAllValuesFrom(:dp DataOneOf("2"^^xsd:integer)))
  SubClassOf(:C :D)
  SubClassOf(:C DataMinCardinality(2 :dp xsd:integer))
  SubClassOf(:C ObjectComplementOf(ObjectMaxCardinality(1 ObjectInverseOf(:g))))
)
"#;
    let ans_del = assert_modes_match("dt_delayed_bump", delayed);
    assert!(ans_del.unsat.contains(":C"));

    let subdp = r#"
Prefix(:=<http://example.org/a38r2#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a38r2#dt_oneof1_subdp>
  Declaration(Class(:C)) Declaration(DataProperty(:dp1)) Declaration(DataProperty(:dp2))
  Declaration(ObjectProperty(:g))
  SubDataPropertyOf(:dp1 :dp2)
  SubClassOf(:C DataMinCardinality(2 :dp1 xsd:integer))
  SubClassOf(:C DataAllValuesFrom(:dp2 DataOneOf("2"^^xsd:integer)))
  SubClassOf(:C ObjectComplementOf(ObjectMaxCardinality(1 ObjectInverseOf(:g))))
)
"#;
    let ans_subdp = assert_modes_match("dt_oneof1_subdp", subdp);
    assert!(ans_subdp.unsat.contains(":C"));

    let or_branches = r#"
Prefix(:=<http://example.org/a38r2#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a38r2#dt_or_branches>
  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C))
  Declaration(DataProperty(:dp)) Declaration(ObjectProperty(:g))
  SubClassOf(:C DataMinCardinality(2 :dp xsd:integer))
  SubClassOf(:C ObjectUnionOf(
    ObjectIntersectionOf(:A DataAllValuesFrom(:dp DataOneOf("1"^^xsd:integer)))
    ObjectIntersectionOf(:B DataAllValuesFrom(:dp DataOneOf("2"^^xsd:integer)))
  ))
  SubClassOf(:C ObjectComplementOf(ObjectMaxCardinality(1 ObjectInverseOf(:g))))
)
"#;
    let ans_or = assert_modes_match("dt_or_branches", or_branches);
    assert!(ans_or.unsat.contains(":C"));

    // Size-2 DataOneOf pigeonhole entailment (`C ⊑ F`) with inverse-only role,
    // also verified with OR-lookahead disabled so `s06` multi-card tracking alone decides it.
    let pigeon = r#"
Prefix(:=<http://example.org/a38r2#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a38r2#dt_pigeonhole>
  Declaration(Class(:C)) Declaration(Class(:F))
  Declaration(DataProperty(:dp)) Declaration(ObjectProperty(:g))
  EquivalentClasses(:F DataHasValue(:dp "1"^^xsd:integer))
  SubClassOf(:C DataMinCardinality(2 :dp xsd:integer))
  SubClassOf(:C DataAllValuesFrom(:dp DataOneOf("1"^^xsd:integer "2"^^xsd:integer)))
  SubClassOf(:C ObjectComplementOf(ObjectMaxCardinality(1 ObjectInverseOf(:g))))
)
"#;
    let ans_pig = assert_modes_match("dt_pigeonhole", pigeon);
    assert!(ans_pig.subs.contains(&(":C".into(), ":F".into())));
    let f = TempOfn::new("dt_pigeonhole_nola", pigeon);
    let (ht_nola, _) = run_classify(
        f.path(),
        &[("KM_HT_FIRST_S", "30"), ("KM_BRIDGE_SAT_NO_OR_LOOKAHEAD", "1")],
    );
    assert_eq!(ht_nola, ans_pig);
}

#[test]
fn a45_blocker1_and_older1_shared_atmost_and_data_witnesses() {
    // a45 BLOCKER-1 (w02, w04, w05, w06, w11, w12) and OLDER-1 (w03, w08, w09).
    let w02 = r#"
Prefix(:=<http://example.org/a45w#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/a45w#w02_alcq_min6>
  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:D))
  Declaration(Class(:D2)) Declaration(Class(:E)) Declaration(Class(:Q))
  Declaration(Class(:X)) Declaration(Class(:Y)) Declaration(Class(:Z))
  Declaration(ObjectProperty(:f)) Declaration(ObjectProperty(:p)) Declaration(ObjectProperty(:w))
  DisjointClasses(:D :E)
  SubClassOf(:D ObjectAllValuesFrom(:p :X))
  SubClassOf(:D2 ObjectSomeValuesFrom(:p :Y))
  SubClassOf(:A ObjectIntersectionOf(:Q ObjectMaxCardinality(1 :f) ObjectSomeValuesFrom(:f :D) ObjectSomeValuesFrom(:f :D2)))
  SubClassOf(:B ObjectIntersectionOf(:Q ObjectMaxCardinality(1 :f) ObjectSomeValuesFrom(:f :E)))
  SubClassOf(:Z ObjectIntersectionOf(ObjectMaxCardinality(1 :w :Q) ObjectSomeValuesFrom(:w :A) ObjectSomeValuesFrom(:w :B)))
)
"#;
    let ans = assert_modes_match("a45_w02_alcq_min6", w02);
    assert!(ans.consistent);
    assert!(ans.unsat.contains(":Z"));

    let w03 = r#"
Prefix(:=<http://example.org/a45w#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/a45w#w03_alcq_1succ_check_older>
  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:D))
  Declaration(Class(:E)) Declaration(Class(:Q)) Declaration(Class(:Z))
  Declaration(ObjectProperty(:f)) Declaration(ObjectProperty(:w))
  DisjointClasses(:D :E)
  SubClassOf(:A ObjectIntersectionOf(:Q ObjectMaxCardinality(1 :f) ObjectSomeValuesFrom(:f :D)))
  SubClassOf(:B ObjectIntersectionOf(:Q ObjectMaxCardinality(1 :f) ObjectSomeValuesFrom(:f :E)))
  SubClassOf(:Z ObjectIntersectionOf(ObjectMaxCardinality(1 :w :Q) ObjectSomeValuesFrom(:w :A) ObjectSomeValuesFrom(:w :B)))
)
"#;
    let ans = assert_modes_match("a45_w03_alcq_1succ", w03);
    assert!(ans.consistent);
    assert!(ans.unsat.contains(":Z"));

    let w04 = w02.replace(
        "ObjectMaxCardinality(1 :f)",
        "ObjectComplementOf(ObjectMinCardinality(2 :f))",
    );
    let ans = assert_modes_match("a45_w04_alcq_neg_ge2", &w04);
    assert!(ans.unsat.contains(":Z"));

    let w05 = w02.replace("ObjectMaxCardinality(1 :f)", "ObjectExactCardinality(1 :f)");
    let ans = assert_modes_match("a45_w05_alcq_exact1", &w05);
    assert!(ans.unsat.contains(":Z"));

    let w06 = r#"
Prefix(:=<http://example.org/a45w#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/a45w#w06_sat_class_missing_sub>
  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:D))
  Declaration(Class(:D2)) Declaration(Class(:E)) Declaration(Class(:K))
  Declaration(Class(:Q)) Declaration(Class(:W)) Declaration(Class(:X))
  Declaration(Class(:Y)) Declaration(Class(:Z))
  Declaration(ObjectProperty(:f)) Declaration(ObjectProperty(:p)) Declaration(ObjectProperty(:w))
  DisjointClasses(:D :E)
  SubClassOf(:D ObjectAllValuesFrom(:p :X))
  SubClassOf(:D2 ObjectSomeValuesFrom(:p :Y))
  SubClassOf(:A ObjectIntersectionOf(:Q ObjectMaxCardinality(1 :f) ObjectSomeValuesFrom(:f :D) ObjectSomeValuesFrom(:f :D2)))
  SubClassOf(:B ObjectIntersectionOf(:Q ObjectMaxCardinality(1 :f) ObjectSomeValuesFrom(:f :E)))
  SubClassOf(:Z ObjectIntersectionOf(ObjectMaxCardinality(1 :w :Q) ObjectSomeValuesFrom(:w :A) ObjectSomeValuesFrom(:w :B)))
  SubClassOf(:W ObjectUnionOf(:Z :K))
)
"#;
    let ans = assert_modes_match("a45_w06_sat_class_missing_sub", w06);
    assert!(ans.unsat.contains(":Z"));
    assert!(ans.subs.contains(&(":W".into(), ":K".into())));

    let w08 = r#"
Prefix(:=<http://example.org/a45w#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/a45w#w08_older_qual_min4>
  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:D))
  Declaration(Class(:E)) Declaration(Class(:Q)) Declaration(Class(:Z))
  Declaration(ObjectProperty(:f)) Declaration(ObjectProperty(:w))
  DisjointClasses(:D :E)
  SubClassOf(:A ObjectIntersectionOf(:Q ObjectMaxCardinality(1 :f :Q) ObjectSomeValuesFrom(:f ObjectIntersectionOf(:Q :D))))
  SubClassOf(:B ObjectIntersectionOf(:Q ObjectMaxCardinality(1 :f :Q) ObjectSomeValuesFrom(:f ObjectIntersectionOf(:Q :E))))
  SubClassOf(:Z ObjectIntersectionOf(ObjectMaxCardinality(1 :w :Q) ObjectSomeValuesFrom(:w :A) ObjectSomeValuesFrom(:w :B)))
)
"#;
    let ans = assert_modes_match("a45_w08_older_qual_min4", w08);
    assert!(ans.unsat.contains(":Z"));

    let w09 = r#"
Prefix(:=<http://example.org/a45w#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a45w#w09_data_atmost1>
  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:Q)) Declaration(Class(:Z))
  Declaration(ObjectProperty(:w)) Declaration(DataProperty(:dp))
  SubClassOf(:A ObjectIntersectionOf(:Q DataMaxCardinality(1 :dp) DataHasValue(:dp "1"^^xsd:integer)))
  SubClassOf(:B ObjectIntersectionOf(:Q DataMaxCardinality(1 :dp) DataHasValue(:dp "2"^^xsd:integer)))
  SubClassOf(:Z ObjectIntersectionOf(ObjectMaxCardinality(1 :w :Q) ObjectSomeValuesFrom(:w :A) ObjectSomeValuesFrom(:w :B)))
)
"#;
    let ans = assert_modes_match("a45_w09_data_atmost1", w09);
    assert!(ans.unsat.contains(":Z"));

    let w11 = r#"
Prefix(:=<http://example.org/a45f#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/a45f#a45_f01_0807>
  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C))
  Declaration(Class(:D)) Declaration(Class(:D2)) Declaration(Class(:E))
  Declaration(Class(:K)) Declaration(Class(:Q)) Declaration(Class(:X))
  Declaration(Class(:Y)) Declaration(Class(:Z))
  Declaration(ObjectProperty(:f)) Declaration(ObjectProperty(:p))
  Declaration(ObjectProperty(:s1)) Declaration(ObjectProperty(:s2))
  Declaration(ObjectProperty(:w)) Declaration(ObjectProperty(:w1))
  Declaration(ObjectProperty(:w2)) Declaration(ObjectProperty(:w3))
  SubObjectPropertyOf(:w1 :w) SubObjectPropertyOf(:w2 :w)
  SubObjectPropertyOf(:s1 :f) SubObjectPropertyOf(:s2 :f)
  SubObjectPropertyOf(:w3 :w)
  DisjointClasses(:D :E)
  SubClassOf(:D ObjectAllValuesFrom(:p :X))
  SubClassOf(:D2 ObjectSomeValuesFrom(:p :Y))
  SubClassOf(:A ObjectIntersectionOf(ObjectComplementOf(ObjectMinCardinality(2 :f)) :Q ObjectSomeValuesFrom(:s1 :D) ObjectSomeValuesFrom(:s1 :D2)))
  SubClassOf(:B ObjectIntersectionOf(ObjectComplementOf(ObjectMinCardinality(2 :f)) :Q ObjectSomeValuesFrom(:s2 :E)))
  SubClassOf(:Z ObjectIntersectionOf(ObjectMaxCardinality(2 :w :Q) ObjectMinCardinality(2 :w :A) ObjectMinCardinality(1 :w :B)))
  SubClassOf(:E ObjectAllValuesFrom(ObjectInverseOf(:w2) :K))
)
"#;
    let ans = assert_modes_match("a45_w11_f01_0807_exact", w11);
    assert!(ans.unsat.contains(":Z"));

    let w12 = w11.replace("  SubClassOf(:E ObjectAllValuesFrom(ObjectInverseOf(:w2) :K))\n", "");
    let ans = assert_modes_match("a45_w12_f01_0807_no_inv", &w12);
    assert!(ans.unsat.contains(":Z"));
}

#[test]
fn a45_blocker2_cyclic_func_chain_terminates_fast() {
    // a45 BLOCKER-2: cyclic functional + inverse-functional chains previously
    // blew up exponentially (>60s, 1.86 GiB) under copy-dependent extension-link
    // propagation. Conservative marking finishes each well under 1s.
    let b2_01 = r#"
Prefix(:=<http://example.org/a45t#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/a45t#a45_t3_0645>
  Declaration(Class(:C0)) Declaration(Class(:C1)) Declaration(Class(:C2))
  Declaration(Class(:C3)) Declaration(Class(:C4)) Declaration(Class(:C5))
  Declaration(Class(:C6)) Declaration(Class(:C7)) Declaration(Class(:C8))
  Declaration(Class(:C9)) Declaration(Class(:C10))
  Declaration(Class(:D1)) Declaration(Class(:D2)) Declaration(Class(:F))
  Declaration(Class(:G)) Declaration(Class(:K))
  Declaration(ObjectProperty(:f0)) Declaration(ObjectProperty(:f1))
  Declaration(ObjectProperty(:g)) Declaration(ObjectProperty(:q0))
  Declaration(ObjectProperty(:q1)) Declaration(ObjectProperty(:r1))
  Declaration(ObjectProperty(:r2))
  FunctionalObjectProperty(:f0) FunctionalObjectProperty(:f1) FunctionalObjectProperty(:g)
  SubObjectPropertyOf(:r1 ObjectInverseOf(:f0))
  SubObjectPropertyOf(:r2 ObjectInverseOf(:f1))
  SubObjectPropertyOf(:q0 :f0) SubObjectPropertyOf(:q0 ObjectInverseOf(:f1))
  SubObjectPropertyOf(:q1 :f1) SubObjectPropertyOf(:q1 ObjectInverseOf(:g))
  SubClassOf(:C0 ObjectIntersectionOf(ObjectMinCardinality(1 :r1 :C1) ObjectSomeValuesFrom(:q0 :C2) ObjectAllValuesFrom(:f1 :F) ObjectSomeValuesFrom(:q1 :G) ObjectUnionOf(:D1 :D2) ObjectMaxCardinality(1 :g)))
  SubClassOf(:C1 ObjectIntersectionOf(ObjectMinCardinality(1 :r1 :C2) ObjectSomeValuesFrom(:q0 :C3)))
  SubClassOf(:C2 ObjectIntersectionOf(ObjectMinCardinality(1 :r1 :C3) ObjectSomeValuesFrom(:q0 :C4) ObjectAllValuesFrom(:f1 :F) ObjectSomeValuesFrom(:q1 :G)))
  SubClassOf(:C3 ObjectIntersectionOf(ObjectMinCardinality(1 :r1 :C4) ObjectSomeValuesFrom(:q0 :C5) ObjectUnionOf(:D1 :D2) ObjectMaxCardinality(2 :g)))
  SubClassOf(:C4 ObjectIntersectionOf(ObjectMinCardinality(1 :r1 :C5) ObjectSomeValuesFrom(:q0 :C6) ObjectAllValuesFrom(:f1 :F) ObjectSomeValuesFrom(:q1 :G)))
  SubClassOf(:C5 ObjectIntersectionOf(ObjectMinCardinality(1 :r1 :C6) ObjectSomeValuesFrom(:q0 :C7)))
  SubClassOf(:C6 ObjectIntersectionOf(ObjectMinCardinality(1 :r1 :C7) ObjectSomeValuesFrom(:q0 :C8) ObjectAllValuesFrom(:f1 :F) ObjectSomeValuesFrom(:q1 :G) ObjectUnionOf(:D1 :D2) ObjectMaxCardinality(1 :g)))
  SubClassOf(:C7 ObjectIntersectionOf(ObjectMinCardinality(1 :r1 :C8) ObjectSomeValuesFrom(:q0 :C9)))
  SubClassOf(:C8 ObjectIntersectionOf(ObjectMinCardinality(1 :r1 :C9) ObjectSomeValuesFrom(:q0 :C10) ObjectAllValuesFrom(:f1 :F) ObjectSomeValuesFrom(:q1 :G)))
  SubClassOf(:C9 ObjectIntersectionOf(ObjectMinCardinality(1 :r1 :C10) ObjectSomeValuesFrom(:q0 :C0) ObjectUnionOf(:D1 :D2) ObjectMaxCardinality(1 :g)))
  SubClassOf(:C10 ObjectIntersectionOf(ObjectMinCardinality(1 :r1 :C0) ObjectSomeValuesFrom(:q0 :C1) ObjectAllValuesFrom(:f1 :F) ObjectSomeValuesFrom(:q1 :G)))
  SubClassOf(:D1 ObjectMinCardinality(2 :r1 :C0))
  SubClassOf(:D2 ObjectAllValuesFrom(:g :K))
)
"#;
    let b2_04 = r#"
Prefix(:=<http://example.org/a45b2#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/a45b2#b2_04_scale13_no_or>
  Declaration(Class(:C0)) Declaration(Class(:C1)) Declaration(Class(:C2))
  Declaration(Class(:C3)) Declaration(Class(:C4)) Declaration(Class(:C5))
  Declaration(Class(:C6)) Declaration(Class(:C7)) Declaration(Class(:C8))
  Declaration(Class(:C9)) Declaration(Class(:C10)) Declaration(Class(:C11))
  Declaration(Class(:C12)) Declaration(Class(:D1)) Declaration(Class(:D2))
  Declaration(Class(:F)) Declaration(Class(:G)) Declaration(Class(:K))
  Declaration(ObjectProperty(:f0)) Declaration(ObjectProperty(:f1))
  Declaration(ObjectProperty(:g)) Declaration(ObjectProperty(:q0))
  Declaration(ObjectProperty(:q1)) Declaration(ObjectProperty(:r1))
  FunctionalObjectProperty(:f0) FunctionalObjectProperty(:f1) FunctionalObjectProperty(:g)
  SubObjectPropertyOf(:r1 ObjectInverseOf(:f0))
  SubObjectPropertyOf(:q0 :f0) SubObjectPropertyOf(:q0 ObjectInverseOf(:f1))
  SubObjectPropertyOf(:q1 :f1) SubObjectPropertyOf(:q1 ObjectInverseOf(:g))
  SubClassOf(:C0 ObjectIntersectionOf(ObjectMinCardinality(1 :r1 :C1) ObjectSomeValuesFrom(:q0 :C2) ObjectAllValuesFrom(:f1 :F) ObjectSomeValuesFrom(:q1 :G) ObjectMaxCardinality(1 :g)))
  SubClassOf(:C1 ObjectIntersectionOf(ObjectMinCardinality(1 :r1 :C2) ObjectSomeValuesFrom(:q0 :C3)))
  SubClassOf(:C2 ObjectIntersectionOf(ObjectMinCardinality(1 :r1 :C3) ObjectSomeValuesFrom(:q0 :C4) ObjectAllValuesFrom(:f1 :F) ObjectSomeValuesFrom(:q1 :G)))
  SubClassOf(:C3 ObjectIntersectionOf(ObjectMinCardinality(1 :r1 :C4) ObjectSomeValuesFrom(:q0 :C5) ObjectMaxCardinality(2 :g)))
  SubClassOf(:C4 ObjectIntersectionOf(ObjectMinCardinality(1 :r1 :C5) ObjectSomeValuesFrom(:q0 :C6) ObjectAllValuesFrom(:f1 :F) ObjectSomeValuesFrom(:q1 :G)))
  SubClassOf(:C5 ObjectIntersectionOf(ObjectMinCardinality(1 :r1 :C6) ObjectSomeValuesFrom(:q0 :C7)))
  SubClassOf(:C6 ObjectIntersectionOf(ObjectMinCardinality(1 :r1 :C7) ObjectSomeValuesFrom(:q0 :C8) ObjectAllValuesFrom(:f1 :F) ObjectSomeValuesFrom(:q1 :G) ObjectMaxCardinality(1 :g)))
  SubClassOf(:C7 ObjectIntersectionOf(ObjectMinCardinality(1 :r1 :C8) ObjectSomeValuesFrom(:q0 :C9)))
  SubClassOf(:C8 ObjectIntersectionOf(ObjectMinCardinality(1 :r1 :C9) ObjectSomeValuesFrom(:q0 :C10) ObjectAllValuesFrom(:f1 :F) ObjectSomeValuesFrom(:q1 :G)))
  SubClassOf(:C9 ObjectIntersectionOf(ObjectMinCardinality(1 :r1 :C10) ObjectSomeValuesFrom(:q0 :C11) ObjectMaxCardinality(2 :g)))
  SubClassOf(:C10 ObjectIntersectionOf(ObjectMinCardinality(1 :r1 :C11) ObjectSomeValuesFrom(:q0 :C12) ObjectAllValuesFrom(:f1 :F) ObjectSomeValuesFrom(:q1 :G)))
  SubClassOf(:C11 ObjectIntersectionOf(ObjectMinCardinality(1 :r1 :C12) ObjectSomeValuesFrom(:q0 :C0)))
  SubClassOf(:C12 ObjectIntersectionOf(ObjectMinCardinality(1 :r1 :C0) ObjectSomeValuesFrom(:q0 :C1) ObjectAllValuesFrom(:f1 :F) ObjectSomeValuesFrom(:q1 :G) ObjectMaxCardinality(1 :g)))
)
"#;
    let b2_09 = r#"
Prefix(:=<http://example.org/a45b2#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/a45b2#b2_09_scale13_only_atmost1g>
  Declaration(Class(:C0)) Declaration(Class(:C1)) Declaration(Class(:C2))
  Declaration(Class(:C3)) Declaration(Class(:C4)) Declaration(Class(:C5))
  Declaration(Class(:C6)) Declaration(Class(:C7)) Declaration(Class(:C8))
  Declaration(Class(:C9)) Declaration(Class(:C10)) Declaration(Class(:C11))
  Declaration(Class(:C12)) Declaration(Class(:D1)) Declaration(Class(:D2))
  Declaration(Class(:F)) Declaration(Class(:G)) Declaration(Class(:K))
  Declaration(ObjectProperty(:f0)) Declaration(ObjectProperty(:f1))
  Declaration(ObjectProperty(:g)) Declaration(ObjectProperty(:q0))
  Declaration(ObjectProperty(:q1)) Declaration(ObjectProperty(:r1))
  FunctionalObjectProperty(:f0) FunctionalObjectProperty(:f1)
  SubObjectPropertyOf(:r1 ObjectInverseOf(:f0))
  SubObjectPropertyOf(:q0 :f0) SubObjectPropertyOf(:q0 ObjectInverseOf(:f1))
  SubObjectPropertyOf(:q1 :f1) SubObjectPropertyOf(:q1 ObjectInverseOf(:g))
  SubClassOf(:C0 ObjectIntersectionOf(ObjectMinCardinality(1 :r1 :C1) ObjectSomeValuesFrom(:q0 :C2) ObjectSomeValuesFrom(:q1 :G) ObjectMaxCardinality(1 :g)))
  SubClassOf(:C1 ObjectIntersectionOf(ObjectMinCardinality(1 :r1 :C2) ObjectSomeValuesFrom(:q0 :C3)))
  SubClassOf(:C2 ObjectIntersectionOf(ObjectMinCardinality(1 :r1 :C3) ObjectSomeValuesFrom(:q0 :C4) ObjectSomeValuesFrom(:q1 :G)))
  SubClassOf(:C3 ObjectIntersectionOf(ObjectMinCardinality(1 :r1 :C4) ObjectSomeValuesFrom(:q0 :C5) ObjectMaxCardinality(2 :g)))
  SubClassOf(:C4 ObjectIntersectionOf(ObjectMinCardinality(1 :r1 :C5) ObjectSomeValuesFrom(:q0 :C6) ObjectSomeValuesFrom(:q1 :G)))
  SubClassOf(:C5 ObjectIntersectionOf(ObjectMinCardinality(1 :r1 :C6) ObjectSomeValuesFrom(:q0 :C7)))
  SubClassOf(:C6 ObjectIntersectionOf(ObjectMinCardinality(1 :r1 :C7) ObjectSomeValuesFrom(:q0 :C8) ObjectSomeValuesFrom(:q1 :G) ObjectMaxCardinality(1 :g)))
  SubClassOf(:C7 ObjectIntersectionOf(ObjectMinCardinality(1 :r1 :C8) ObjectSomeValuesFrom(:q0 :C9)))
  SubClassOf(:C8 ObjectIntersectionOf(ObjectMinCardinality(1 :r1 :C9) ObjectSomeValuesFrom(:q0 :C10) ObjectSomeValuesFrom(:q1 :G)))
  SubClassOf(:C9 ObjectIntersectionOf(ObjectMinCardinality(1 :r1 :C10) ObjectSomeValuesFrom(:q0 :C11) ObjectMaxCardinality(2 :g)))
  SubClassOf(:C10 ObjectIntersectionOf(ObjectMinCardinality(1 :r1 :C11) ObjectSomeValuesFrom(:q0 :C12) ObjectSomeValuesFrom(:q1 :G)))
  SubClassOf(:C11 ObjectIntersectionOf(ObjectMinCardinality(1 :r1 :C12) ObjectSomeValuesFrom(:q0 :C0)))
  SubClassOf(:C12 ObjectIntersectionOf(ObjectMinCardinality(1 :r1 :C0) ObjectSomeValuesFrom(:q0 :C1) ObjectSomeValuesFrom(:q1 :G) ObjectMaxCardinality(1 :g)))
)
"#;
    for (name, ofn) in [
        ("a45_b2_01_t3_0645", b2_01),
        ("a45_b2_04_scale13_no_or", b2_04),
        ("a45_b2_09_scale13_only_atmost1g", b2_09),
    ] {
        let t0 = std::time::Instant::now();
        let ans = assert_modes_match(name, ofn);
        assert!(ans.consistent);
        assert!(
            t0.elapsed() < std::time::Duration::from_secs(10),
            "{name} took {:?}, expected fast termination",
            t0.elapsed()
        );
    }
}

#[test]
fn a45_minor4_opt_b4b_parent_witness_requires_cardinality_one() {
    // A single parent `v ∈ C` connected via inverse role `r` cannot discharge
    // `≥2 r.C` on a blocked child `w` when `w'` itself lacks 2 `r.C`-children.
    let ofn = r#"
Prefix(:=<http://example.org/a45m4#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/a45m4#opt_b4b_card2>
  Declaration(Class(:A)) Declaration(Class(:C)) Declaration(Class(:Z))
  Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s))
  SubObjectPropertyOf(ObjectInverseOf(:s) :r)
  SubClassOf(:Z ObjectIntersectionOf(:A :C ObjectSomeValuesFrom(:s :A)))
  SubClassOf(:A ObjectIntersectionOf(:C ObjectMinCardinality(2 :r :C) ObjectMaxCardinality(1 :r :C)))
)
"#;
    let ans = assert_modes_match("a45_minor4_b4b_card2", ofn);
    assert!(ans.consistent);
    assert!(ans.unsat.contains(":Z"));

    // Symmetric role + `=2` must still terminate via OPT blocking (parent `v`
    // contributes 1 + blocker `w'`'s child contributes 1 = 2).
    let sym_eq2 = r#"
Prefix(:=<http://example.org/a45m4#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/a45m4#opt_b4b_sym_eq2>
  Declaration(Class(:A)) Declaration(Class(:Z))
  Declaration(ObjectProperty(:p))
  SymmetricObjectProperty(:p)
  SubClassOf(:A ObjectExactCardinality(2 :p :A))
  SubClassOf(:Z ObjectSomeValuesFrom(:p :A))
)
"#;
    let ans_sym = assert_modes_match("a45_minor4_sym_eq2", sym_eq2);
    assert!(ans_sym.consistent);
    assert!(!ans_sym.unsat.contains(":Z"));
}

#[test]
fn pred_merged_copy_dep_rejects_split_witness_cover() {
    // `B` gets two predecessor-merged links to the same `Y` (`q0⁻` via `f0`, `q1⁻` via `f1`).
    // `E` is satisfiable on its own with two distinct successors `YP` (`q0⁻`) and `YnotP` (`q1⁻`),
    // but `B ⊓ E` forces `Y` to be both `P` and `¬P`, so `Z` is unsatisfiable.
    let ofn = r#"
Prefix(:=<http://example.org/a38split#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/a38split#split_witness>
  Declaration(Class(:B)) Declaration(Class(:E)) Declaration(Class(:P))
  Declaration(Class(:S0)) Declaration(Class(:S1)) Declaration(Class(:Y))
  Declaration(Class(:YP)) Declaration(Class(:YnotP)) Declaration(Class(:Z))
  Declaration(ObjectProperty(:f0)) Declaration(ObjectProperty(:f1))
  Declaration(ObjectProperty(:p0)) Declaration(ObjectProperty(:q0))
  Declaration(ObjectProperty(:q1)) Declaration(ObjectProperty(:t))
  FunctionalObjectProperty(:f0)
  FunctionalObjectProperty(:f1)
  SubObjectPropertyOf(:p0 ObjectInverseOf(:f0))
  SubObjectPropertyOf(:p0 ObjectInverseOf(:f1))
  SubObjectPropertyOf(:q0 :f0)
  SubObjectPropertyOf(:q1 :f1)
  SubClassOf(:Y ObjectIntersectionOf(ObjectSomeValuesFrom(:q0 :S0) ObjectSomeValuesFrom(:q1 :S1)))
  SubClassOf(:B ObjectSomeValuesFrom(:p0 :Y))
  SubClassOf(:YP ObjectIntersectionOf(:Y :P))
  SubClassOf(:YnotP ObjectIntersectionOf(:Y ObjectComplementOf(:P)))
  SubClassOf(:E ObjectIntersectionOf(
    ObjectAllValuesFrom(ObjectInverseOf(:q0) :P)
    ObjectSomeValuesFrom(ObjectInverseOf(:q0) :YP)
    ObjectAllValuesFrom(ObjectInverseOf(:q1) ObjectComplementOf(:P))
    ObjectSomeValuesFrom(ObjectInverseOf(:q1) :YnotP)
  ))
  SubClassOf(:Z ObjectIntersectionOf(
    ObjectSomeValuesFrom(:t :B)
    ObjectAllValuesFrom(:t :E)
  ))
)
"#;
    let ans = assert_modes_match("pred_merged_split_witness", ofn);
    assert!(ans.consistent);
    assert!(!ans.unsat.contains(":E"), ":E must remain satisfiable");
    assert!(ans.unsat.contains(":Z"), ":Z must be detected unsatisfiable");
}

#[test]
fn a48_blocker1_dp3_already_flagged_witnesses() {
    // a48 BLOCKER-1: DP-3 must never skip an intermediate dependent node already
    // carrying non-dependent indirect INSUFFICIENT (e.g. open disjunction),
    // because skipping leaves clean downstream copy-dependents unmarked.
    let unsat_ofn = r#"
Prefix(:=<http://example.org/a48b1#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/a48b1#b1_z1_d1_u_abox_neg>
  Declaration(Class(:AA_Tag)) Declaration(Class(:ZZ_D1)) Declaration(Class(:ZZ_D2))
  Declaration(Class(:B)) Declaration(Class(:X)) Declaration(Class(:Y))
  Declaration(Class(:K)) Declaration(Class(:Win)) Declaration(Class(:Z_Target))
  Declaration(Class(:Z_Helper)) Declaration(Class(:ZWin))
  Declaration(Class(:Q_zt_0)) Declaration(Class(:T_zt_0))
  Declaration(Class(:Q_dj_0)) Declaration(Class(:T_dj_0))
  Declaration(ObjectProperty(:f)) Declaration(ObjectProperty(:r))
  Declaration(ObjectProperty(:c)) Declaration(ObjectProperty(:inv_c))
  Declaration(ObjectProperty(:p0)) Declaration(ObjectProperty(:p1))
  Declaration(ObjectProperty(:q_zt_0)) Declaration(ObjectProperty(:q_dj_0))
  Declaration(NamedIndividual(:ind0)) Declaration(NamedIndividual(:ind1))
  FunctionalObjectProperty(:f)
  SubObjectPropertyOf(:r ObjectInverseOf(:f))
  SubObjectPropertyOf(:c :f)
  InverseObjectProperties(:c :inv_c)
  SubClassOf(:B ObjectSomeValuesFrom(:r :X))
  SubClassOf(:X ObjectSomeValuesFrom(:c :Y))
  SubClassOf(:Z_Helper ObjectIntersectionOf(ObjectSomeValuesFrom(:p0 :B) ObjectAllValuesFrom(:p0 :AA_Tag)))
  SubClassOf(:ZZ_D1 ObjectAllValuesFrom(:inv_c :K))
  SubClassOf(:K ObjectAllValuesFrom(ObjectInverseOf(:r) :Win))
  SubClassOf(:Win ObjectAllValuesFrom(ObjectInverseOf(:p1) :ZWin))
  NegativeObjectPropertyAssertion(:p0 :ind0 :ind1)
  SubClassOf(:Z_Target ObjectIntersectionOf(ObjectSomeValuesFrom(:q_zt_0 :Q_zt_0) ObjectAllValuesFrom(:q_zt_0 :T_zt_0)))
  SubClassOf(ObjectIntersectionOf(:Q_zt_0 :T_zt_0) ObjectAllValuesFrom(ObjectInverseOf(:q_zt_0) ObjectIntersectionOf(ObjectSomeValuesFrom(:p1 :B) ObjectAllValuesFrom(:p1 :AA_Tag) ObjectAllValuesFrom(:p1 :ZZ_D1))))
  SubClassOf(:AA_Tag ObjectIntersectionOf(ObjectSomeValuesFrom(:q_dj_0 :Q_dj_0) ObjectAllValuesFrom(:q_dj_0 :T_dj_0)))
  SubClassOf(ObjectIntersectionOf(:Q_dj_0 :T_dj_0) ObjectAllValuesFrom(ObjectInverseOf(:q_dj_0) ObjectUnionOf(:ZZ_D1 :ZZ_D2)))
  DisjointClasses(:Z_Target :ZWin)
)
"#;
    let ans_u = assert_modes_match("a48_b1_unsat", unsat_ofn);
    assert!(ans_u.consistent);
    assert!(ans_u.unsat.contains(":Z_Target"), ":Z_Target must be unsatisfiable");

    let subs_ofn = unsat_ofn.replace("  DisjointClasses(:Z_Target :ZWin)\n", "");
    let ans_s = assert_modes_match("a48_b1_subs", &subs_ofn);
    assert!(ans_s.consistent);
    assert!(ans_s.subs.contains(&(":Z_Target".into(), ":ZWin".into())));

    let pure_tbox_ofn = r#"
Prefix(:=<http://example.org/a48b1#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/a48b1#b1_z1_d2_u_none>
  Declaration(Class(:AA_Tag)) Declaration(Class(:ZZ_D1)) Declaration(Class(:ZZ_D2))
  Declaration(Class(:B)) Declaration(Class(:X)) Declaration(Class(:Y))
  Declaration(Class(:K)) Declaration(Class(:Win)) Declaration(Class(:Z_Target))
  Declaration(Class(:Z_Helper)) Declaration(Class(:ZWin))
  Declaration(Class(:Q_zt_0)) Declaration(Class(:T_zt_0))
  Declaration(Class(:Q_dj_0)) Declaration(Class(:Q_dj_1))
  Declaration(Class(:T_dj_0)) Declaration(Class(:T_dj_1))
  Declaration(ObjectProperty(:f)) Declaration(ObjectProperty(:r))
  Declaration(ObjectProperty(:c)) Declaration(ObjectProperty(:inv_c))
  Declaration(ObjectProperty(:p0)) Declaration(ObjectProperty(:p1))
  Declaration(ObjectProperty(:q_zt_0)) Declaration(ObjectProperty(:q_dj_0))
  Declaration(ObjectProperty(:q_dj_1))
  FunctionalObjectProperty(:f)
  SubObjectPropertyOf(:r ObjectInverseOf(:f))
  SubObjectPropertyOf(:c :f)
  InverseObjectProperties(:c :inv_c)
  SubClassOf(:B ObjectSomeValuesFrom(:r :X))
  SubClassOf(:X ObjectSomeValuesFrom(:c :Y))
  SubClassOf(:Z_Helper ObjectIntersectionOf(ObjectSomeValuesFrom(:p0 :B) ObjectAllValuesFrom(:p0 :AA_Tag)))
  SubClassOf(:ZZ_D1 ObjectAllValuesFrom(:inv_c :K))
  SubClassOf(:K ObjectAllValuesFrom(ObjectInverseOf(:r) :Win))
  SubClassOf(:Win ObjectAllValuesFrom(ObjectInverseOf(:p1) :ZWin))
  SubClassOf(:Z_Target ObjectIntersectionOf(ObjectSomeValuesFrom(:q_zt_0 :Q_zt_0) ObjectAllValuesFrom(:q_zt_0 :T_zt_0)))
  SubClassOf(ObjectIntersectionOf(:Q_zt_0 :T_zt_0) ObjectAllValuesFrom(ObjectInverseOf(:q_zt_0) ObjectIntersectionOf(ObjectSomeValuesFrom(:p1 :B) ObjectAllValuesFrom(:p1 :AA_Tag) ObjectAllValuesFrom(:p1 :ZZ_D1))))
  SubClassOf(:AA_Tag ObjectIntersectionOf(ObjectSomeValuesFrom(:q_dj_0 :Q_dj_0) ObjectAllValuesFrom(:q_dj_0 :T_dj_0)))
  SubClassOf(ObjectIntersectionOf(:Q_dj_0 :T_dj_0) ObjectIntersectionOf(ObjectSomeValuesFrom(:q_dj_1 :Q_dj_1) ObjectAllValuesFrom(:q_dj_1 :T_dj_1)))
  SubClassOf(ObjectIntersectionOf(:Q_dj_1 :T_dj_1) ObjectAllValuesFrom(ObjectInverseOf(:q_dj_1) ObjectAllValuesFrom(ObjectInverseOf(:q_dj_0) ObjectUnionOf(:ZZ_D1 :ZZ_D2))))
  DisjointClasses(:Z_Target :ZWin)
)
"#;
    let ans_p = assert_modes_match("a48_b1_pure_tbox", pure_tbox_ofn);
    assert!(ans_p.consistent);
    assert!(ans_p.unsat.contains(":Z_Target"));

    // Verify worklist-order independence and multi-threaded parity.
    let f = TempOfn::new("a48_b1_shuffle", pure_tbox_ofn);
    let (shuf, _) = run_classify(
        f.path(),
        &[("KM_HT_FIRST_S", "30"), ("KM_SAT_PRED_VERIFY_SHUFFLE", "42")],
    );
    assert_eq!(shuf, ans_p);
    let (t4, _) = run_classify(f.path(), &[("KM_THREADS", "4")]);
    assert_eq!(t4, ans_p);
}

#[test]
fn a48_older_a_horn_subrole_all_on_b() {
    // a48 OLDER-A: Horn-ALCHIF predecessor-merge + ∀inv_c.K splits inv_c onto a
    // distinct successor of B while leaving (r, X) without (inv_c, X). DP-3's
    // origin self-check marks B insufficient so tableau derives B ⊑ Win.
    let ofn = r#"
Prefix(:=<http://example.org/a48s#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/a48s#older_a_horn_subrole_all_on_B>
  Declaration(Class(:B)) Declaration(Class(:K)) Declaration(Class(:P))
  Declaration(Class(:Win)) Declaration(Class(:X)) Declaration(Class(:Y))
  Declaration(ObjectProperty(:c)) Declaration(ObjectProperty(:f))
  Declaration(ObjectProperty(:inv_c)) Declaration(ObjectProperty(:r))
  Declaration(ObjectProperty(:s))
  FunctionalObjectProperty(:f)
  SubObjectPropertyOf(:r ObjectInverseOf(:f))
  SubObjectPropertyOf(:c :f)
  InverseObjectProperties(:c :inv_c)
  SubObjectPropertyOf(:s :inv_c)
  SubClassOf(:B ObjectIntersectionOf(ObjectSomeValuesFrom(:s :X) ObjectSomeValuesFrom(:r :X) ObjectAllValuesFrom(:inv_c :K)))
  SubClassOf(:X ObjectSomeValuesFrom(:c :Y))
  SubClassOf(:Y ObjectAllValuesFrom(:s :P))
  SubClassOf(:K ObjectAllValuesFrom(ObjectInverseOf(:r) :Win))
)
"#;
    let ans = assert_modes_match("a48_older_a_k1_02", ofn);
    assert!(ans.consistent);
    assert!(
        ans.subs.contains(&(":B".into(), ":Win".into())),
        ":B must entail :Win"
    );
}

#[test]
fn a48_older_b_unabsorbable_generating_downgrades_sat_cache_and_blocks() {
    // a48 OLDER-B (`a48_f07_0099`): Symmetric(r) + ≥2 r.A + ≤3 r.C on saturation-cached
    // nodes previously bypassed OPT-blocking (`skip_blocker_search = true`) while failing
    // absorption, causing unbounded tree growth / OOM.
    let f07_0099 = r#"
Prefix(:=<http://example.org/a48f#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/a48f#a48_f07_0099>
  Declaration(Class(:A)) Declaration(Class(:A2)) Declaration(Class(:B))
  Declaration(Class(:C)) Declaration(Class(:D)) Declaration(Class(:K))
  Declaration(Class(:Start))
  Declaration(ObjectProperty(:f)) Declaration(ObjectProperty(:inv_r))
  Declaration(ObjectProperty(:p)) Declaration(ObjectProperty(:r))
  Declaration(ObjectProperty(:s)) Declaration(ObjectProperty(:t))
  SymmetricObjectProperty(:r)
  TransitiveObjectProperty(:t)
  SubObjectPropertyOf(:r :t)
  SubClassOf(:A2 ObjectIntersectionOf(:A ObjectExactCardinality(2 :r :B)))
  SubClassOf(:Start ObjectIntersectionOf(:C ObjectSomeValuesFrom(:r :B)))
  SubClassOf(:A ObjectIntersectionOf(:C ObjectComplementOf(ObjectMaxCardinality(1 :r :A)) ObjectMaxCardinality(3 :r :C)))
  SubClassOf(:B ObjectIntersectionOf(:C ObjectExactCardinality(2 :r :B) ObjectHasSelf(:r) ObjectSomeValuesFrom(:p :A2)))
)
"#;
    let t0 = std::time::Instant::now();
    let ans = assert_modes_match("a48_older_b_f07_0099", f07_0099);
    assert!(ans.consistent);
    assert!(
        t0.elapsed() < std::time::Duration::from_secs(10),
        "a48_f07_0099 took {:?}, expected fast OPT-blocked termination",
        t0.elapsed()
    );
    let f = TempOfn::new("a48_older_b_no_absorb", f07_0099);
    let (no_abs, _) = run_classify(
        f.path(),
        &[("KM_HT_FIRST_S", "30"), ("KM_HT_NO_SAT_CACHED_ABSORPTION", "1")],
    );
    assert_eq!(no_abs, ans);

    // Soundness check: when `:A` ALSO has an absorbable existential `∃q.BadSucc`
    // forcing `:Bad` back onto `:A`, downgrading `:A` must reapply `∃q.BadSucc` so
    // `:A` is detected unsatisfiable rather than OPT-blocking with a dropped witness.
    let f07_with_absorbed_clash = r#"
Prefix(:=<http://example.org/a48f#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/a48f#a48_f07_reapply_soundness>
  Declaration(Class(:A)) Declaration(Class(:Bad)) Declaration(Class(:BadSucc))
  Declaration(Class(:C)) Declaration(Class(:Start))
  Declaration(ObjectProperty(:q)) Declaration(ObjectProperty(:r))
  SymmetricObjectProperty(:r)
  DisjointClasses(:A :Bad)
  SubClassOf(:Start ObjectIntersectionOf(:C ObjectSomeValuesFrom(:r :A)))
  SubClassOf(:A ObjectIntersectionOf(:C ObjectSomeValuesFrom(:q :BadSucc) ObjectMinCardinality(2 :r :A) ObjectMaxCardinality(3 :r :C)))
  SubClassOf(:BadSucc ObjectAllValuesFrom(ObjectInverseOf(:q) :Bad))
)
"#;
    let ans_sound = assert_modes_match("a48_older_b_reapply_soundness", f07_with_absorbed_clash);
    assert!(ans_sound.consistent);
    assert!(ans_sound.unsat.contains(":A"));
    assert!(ans_sound.unsat.contains(":Start"));
}

#[test]
fn a48_laser2_predecessor_merged_owner_disables_atmost_simple_merge() {
    // a48 laser2/laser3 (`v2_01_687_max1_dx0_dp1` / `v2_02_687_unsat_dx0_dp1`, also wrong
    // in base `ht`): `B` holds both `(s, X+P)` (with `s ⊑ inv_c`) and `(r, X)` (with
    // `r ⊑ inv(f)`), plus `(inv_c, X)` installed via DP-2 predecessor merge. Because `r`
    // is not listed in `(inv_c, X)`'s `creation_role_linker`, DP-6/DP-7/DP-8 and subset
    // deactivation must not merge `X` into `X+P` on an owner node `B` carrying a
    // predecessor-merged extension link.
    let subs_ofn = r#"
Prefix(:=<http://example.org/a48l2#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/a48l2#v2_01_687_max1_dx0_dp1>
  Declaration(Class(:B)) Declaration(Class(:X)) Declaration(Class(:Y))
  Declaration(Class(:P)) Declaration(Class(:Win)) Declaration(Class(:V0))
  Declaration(ObjectProperty(:f)) Declaration(ObjectProperty(:r))
  Declaration(ObjectProperty(:c)) Declaration(ObjectProperty(:inv_c))
  Declaration(ObjectProperty(:s)) Declaration(ObjectProperty(:v0))
  FunctionalObjectProperty(:f)
  SubObjectPropertyOf(:r ObjectInverseOf(:f))
  SubObjectPropertyOf(:c :f)
  InverseObjectProperties(:c :inv_c)
  SubObjectPropertyOf(:s :inv_c)
  SubClassOf(:B ObjectIntersectionOf(ObjectSomeValuesFrom(:s :X) ObjectSomeValuesFrom(:r :X) ObjectMaxCardinality(1 :inv_c owl:Thing)))
  SubClassOf(:P ObjectAllValuesFrom(ObjectInverseOf(:r) :Win))
  SubClassOf(:X ObjectSomeValuesFrom(:c :Y))
  SubClassOf(:B ObjectSomeValuesFrom(:v0 :V0))
  SubClassOf(:V0 ObjectAllValuesFrom(ObjectInverseOf(:v0) ObjectAllValuesFrom(:s :P)))
)
"#;
    let ans = assert_modes_match("a48_laser2_v2_01", subs_ofn);
    assert!(ans.consistent);
    assert!(
        ans.subs.contains(&(":B".into(), ":Win".into())),
        ":B must entail :Win"
    );

    let unsat_ofn = subs_ofn.replace(
        "\n)\n",
        "\n  DisjointClasses(:B :Win)\n)\n",
    );
    let ans_u = assert_modes_match("a48_laser2_v2_02", &unsat_ofn);
    assert!(ans_u.consistent);
    assert!(ans_u.unsat.contains(":B"), ":B must be unsatisfiable");

    let k1_09 = r#"
Prefix(:=<http://example.org/a48s#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/a48s#k1_09_subrole_deact_atmost1_clash>
  Declaration(Class(:B)) Declaration(Class(:P)) Declaration(Class(:Q))
  Declaration(Class(:X)) Declaration(Class(:Y))
  Declaration(ObjectProperty(:c)) Declaration(ObjectProperty(:f))
  Declaration(ObjectProperty(:inv_c)) Declaration(ObjectProperty(:r))
  Declaration(ObjectProperty(:s))
  FunctionalObjectProperty(:f)
  SubObjectPropertyOf(:r ObjectInverseOf(:f))
  SubObjectPropertyOf(:c :f)
  InverseObjectProperties(:c :inv_c)
  SubObjectPropertyOf(:s :inv_c)
  SubClassOf(:B ObjectIntersectionOf(ObjectSomeValuesFrom(:s :X) ObjectSomeValuesFrom(:r :X) ObjectMaxCardinality(1 :inv_c)))
  SubClassOf(:X ObjectSomeValuesFrom(:c :Y))
  SubClassOf(:Y ObjectIntersectionOf(ObjectAllValuesFrom(:s :P) ObjectAllValuesFrom(:r :Q)))
  DisjointClasses(:P :Q)
)
"#;
    let ans_k109 = assert_modes_match("a48_k1_09", k1_09);
    assert!(ans_k109.consistent);
    assert!(ans_k109.unsat.contains(":B"), "k1_09 :B must be unsatisfiable");
}

#[test]
fn a51_minor3_pending_sat_retest_downgrades_before_blocking_search() {
    // a51 MINOR-3 / Laser 9 (`l9_01` and `l9_02`): a node without
    // `PRF_SATURATIONBLOCKINGCACHED` but with `sat_blocking_data` and
    // `PRF_SATURATIONBLOCKINGCACHEDRETESTDUETOMODIFICATION` pops a priority-5
    // `>=2 :aa_r` before `u19.rs:1718`. Closing the `u03.rs:493` pre-guard
    // ensures downgrade before `u19.rs:1718` can stamp both sat-cache flags.
    let l9_01 = r#"
Prefix(:=<http://ex.org/a51l9#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://ex.org/a51l9#l9_01>
  Declaration(Class(:A1)) Declaration(Class(:A2)) Declaration(Class(:A3))
  Declaration(Class(:AA_Seed1)) Declaration(Class(:AA_Seed2)) Declaration(Class(:AA_Seed3))
  Declaration(Class(:B)) Declaration(Class(:X)) Declaration(Class(:Taut)) Declaration(Class(:ZZ_Query))
  Declaration(ObjectProperty(:aa_r)) Declaration(ObjectProperty(:p))
  Declaration(ObjectProperty(:zz_f)) Declaration(ObjectProperty(:zz_c))
  SymmetricObjectProperty(:aa_r)
  DisjointClasses(:A1 :A2 :A3 :ZZ_Query)
  SubClassOf(:A1 ObjectMinCardinality(2 :aa_r :A2))
  SubClassOf(:A2 ObjectMinCardinality(2 :aa_r :A3))
  SubClassOf(:A3 ObjectMinCardinality(2 :aa_r :A1))
  SubClassOf(:A1 ObjectMaxCardinality(4 :aa_r owl:Thing))
  SubClassOf(:A2 ObjectMaxCardinality(4 :aa_r owl:Thing))
  SubClassOf(:A3 ObjectMaxCardinality(4 :aa_r owl:Thing))
  SubClassOf(:AA_Seed1 ObjectSomeValuesFrom(:p :A1))
  SubClassOf(:AA_Seed2 ObjectSomeValuesFrom(:p :A2))
  SubClassOf(:AA_Seed3 ObjectSomeValuesFrom(:p :A3))
  SubClassOf(:ZZ_Query ObjectSomeValuesFrom(:aa_r :A1))
  FunctionalObjectProperty(:zz_f)
  SubObjectPropertyOf(:zz_c :zz_f)
  SubClassOf(:X ObjectSomeValuesFrom(:zz_c :B))
  SubClassOf(:B ObjectSomeValuesFrom(ObjectInverseOf(:zz_f) :X))
  SubClassOf(:A1 :B)
  SubClassOf(:A2 :B)
  SubClassOf(:A3 :B)
  SubClassOf(:A1 ObjectAllValuesFrom(ObjectInverseOf(:zz_c) :Taut))
  SubClassOf(:A2 ObjectAllValuesFrom(ObjectInverseOf(:zz_c) :Taut))
  SubClassOf(:A3 ObjectAllValuesFrom(ObjectInverseOf(:zz_c) :Taut))
)
"#;
    let ans1 = assert_modes_match("a51_l9_01", l9_01);
    assert!(ans1.consistent);
    assert!(ans1.unsat.is_empty(), "l9_01 classes must all be satisfiable");

    let l9_02 = r#"
Prefix(:=<http://ex.org/a51l9#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://ex.org/a51l9#l9_02>
  Declaration(Class(:A1)) Declaration(Class(:AA_Seed1))
  Declaration(Class(:B)) Declaration(Class(:X)) Declaration(Class(:Taut)) Declaration(Class(:ZZ_Query))
  Declaration(ObjectProperty(:aa_r)) Declaration(ObjectProperty(:p))
  Declaration(ObjectProperty(:zz_f)) Declaration(ObjectProperty(:zz_c))
  SymmetricObjectProperty(:aa_r)
  DisjointClasses(:A1 :ZZ_Query)
  SubClassOf(:A1 ObjectMinCardinality(2 :aa_r :A1))
  SubClassOf(:A1 ObjectMaxCardinality(4 :aa_r owl:Thing))
  SubClassOf(:AA_Seed1 ObjectSomeValuesFrom(:p :A1))
  SubClassOf(:ZZ_Query ObjectSomeValuesFrom(:aa_r :A1))
  FunctionalObjectProperty(:zz_f)
  SubObjectPropertyOf(:zz_c :zz_f)
  SubClassOf(:X ObjectSomeValuesFrom(:zz_c :B))
  SubClassOf(:B ObjectSomeValuesFrom(ObjectInverseOf(:zz_f) :X))
  SubClassOf(:A1 :B)
  SubClassOf(:A1 ObjectAllValuesFrom(ObjectInverseOf(:zz_c) :Taut))
)
"#;
    let ans2 = assert_modes_match("a51_l9_02", l9_02);
    assert!(ans2.consistent);
    assert!(ans2.unsat.is_empty(), "l9_02 classes must all be satisfiable");
}
