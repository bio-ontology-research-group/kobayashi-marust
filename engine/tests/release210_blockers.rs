//! Regression tests for the release 2.1.0 blockers:
//!
//! 1. Realizing named classes defined by `EquivalentClasses` over
//!    `ObjectHasSelf` (W3C `New-Feature-SelfRestriction-002`, reduced to `s1`
//!    and `s6`, plus sub-role, inverse, `SameIndividual`, and trigger
//!    siblings). Root cause: `u20.rs` and `u27.rs` omitted `CCF_SELF` (and
//!    `u27.rs:339` omitted `CCF_VALUE`) from backend neighbour-expansion
//!    blocking criticality and selective neighbour expansion, leaving asserted
//!    self-edges unmaterialized when negated `CCSELF` arrived during pair
//!    probing.
//! 2. Disjoint/asymmetric/negation role link conflict checks on backend-cached
//!    nominals (`u35.rs` / `u36.rs`): materializing raw assertions before
//!    checking `successor_role_hash`, exercised under both default and
//!    `KM_BRIDGE_NO_RETAINED_BASE=1`.
//! 3. W3C `New-Feature-SelfRestriction-001` and `New-Feature-SelfRestriction-002`
//!    end-to-end CLI checks.
//! 4. `HasKey` over data properties under `--unknown-datatypes=free`
//!    (matching `ReductionsTest.keysRulesAndDatatypeDefinitionsAreCheckedByRefutation`).

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

static COUNTER: AtomicUsize = AtomicUsize::new(0);

fn run_km_file(path: &Path, args: &[&str], env: &[(&str, &str)]) -> serde_json::Value {
    let mut command = Command::new(env!("CARGO_BIN_EXE_km"));
    for (key, _) in std::env::vars() {
        if key.starts_with("KM_") {
            command.env_remove(key);
        }
    }
    for (key, value) in env {
        command.env(key, value);
    }
    let output = command
        .arg("classify")
        .arg("--iris")
        .arg("full")
        .args(args)
        .arg(path)
        .output()
        .expect("run km classify");
    assert!(
        output.status.success(),
        "km classify {:?} {:?} failed: {}",
        args,
        env,
        String::from_utf8_lossy(&output.stderr)
    );
    serde_json::from_slice(&output.stdout).expect("parse km JSON output")
}

fn run_km_src(name: &str, src: &str, args: &[&str], env: &[(&str, &str)]) -> serde_json::Value {
    let dir = std::env::temp_dir().join(format!("km-rel210-blockers-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let seq = COUNTER.fetch_add(1, Ordering::Relaxed);
    let path = dir.join(format!("{name}-{seq}.ofn"));
    std::fs::write(&path, src).unwrap();
    let res = run_km_file(&path, args, env);
    let _ = std::fs::remove_file(&path);
    res
}

fn pair_set(val: &serde_json::Value, key: &str) -> BTreeSet<(String, String)> {
    val[key]
        .as_array()
        .expect("expected array")
        .iter()
        .map(|row| {
            let arr = row.as_array().unwrap();
            (
                arr[0].as_str().unwrap().to_string(),
                arr[1].as_str().unwrap().to_string(),
            )
        })
        .collect()
}

fn triple_set(val: &serde_json::Value, key: &str) -> BTreeSet<(String, String, String)> {
    val[key]
        .as_array()
        .expect("expected array")
        .iter()
        .map(|row| {
            let arr = row.as_array().unwrap();
            (
                arr[0].as_str().unwrap().to_string(),
                arr[1].as_str().unwrap().to_string(),
                arr[2].as_str().unwrap().to_string(),
            )
        })
        .collect()
}

fn check_types_all_modes(name: &str, src: &str, expected: &[(&str, &str)]) {
    let want: BTreeSet<(String, String)> = expected
        .iter()
        .map(|(i, c)| ((*i).to_string(), (*c).to_string()))
        .collect();
    let configs: &[(&str, &[&str], &[(&str, &str)])] = &[
        ("realize-default", &["--realize"], &[]),
        ("realize-direct", &["--realize=direct"], &[]),
        ("realize-values", &["--realize", "--values"], &[]),
        ("realize-lenient", &["--realize", "--lenient"], &[]),
        ("realize-t1", &["--realize"], &[("KM_THREADS", "1")]),
        ("realize-t4", &["--realize"], &[("KM_THREADS", "4")]),
        ("realize-nosrc", &["--realize"], &[("KM_NO_SOURCE_TBOX", "1")]),
        (
            "realize-noretained",
            &["--realize"],
            &[("KM_BRIDGE_NO_RETAINED_BASE", "1")],
        ),
    ];
    for (label, args, env) in configs {
        let out = run_km_src(name, src, args, env);
        assert_eq!(out["consistent"], true, "{name} [{label}] consistent");
        assert_eq!(out["dropped"], 0, "{name} [{label}] dropped");
        if *label != "realize-direct" {
            let got = pair_set(&out, "types");
            assert_eq!(got, want, "{name} [{label}] types mismatch");
        }
    }
    // Also verify plain classify and --different succeed consistently.
    for (label, args) in [("plain", &[][..]), ("different", &["--different"][..])] {
        let out = run_km_src(name, src, args, &[("KM_THREADS", "1")]);
        assert_eq!(out["consistent"], true, "{name} [{label}] consistent");
        assert_eq!(out["dropped"], 0, "{name} [{label}] dropped");
    }
}

#[test]
fn self_restriction_equivalence_s1_s5_s6() {
    let s1 = r#"Prefix( : = <http://example.org/> )
Ontology(
  Declaration( ObjectProperty( :likes ) )
  Declaration( Class( :Q ) )
  ObjectPropertyAssertion( :likes :Peter :Peter )
  EquivalentClasses( :Q ObjectHasSelf( :likes ) )
)"#;
    let s5 = r#"Prefix( : = <http://example.org/> )
Ontology(
  Declaration( ObjectProperty( :likes ) ) Declaration( Class( :Q ) ) Declaration( Class( :P ) )
  ObjectPropertyAssertion( :likes :Peter :Peter )
  SubClassOf( ObjectHasSelf( :likes ) :Q )
)"#;
    let s6 = r#"Prefix( : = <http://example.org/> )
Ontology(
  Declaration( ObjectProperty( :likes ) ) Declaration( Class( :Q ) ) Declaration( Class( :P ) )
  ObjectPropertyAssertion( :likes :Peter :Peter )
  ObjectPropertyAssertion( :likes :Mary :Peter )
  EquivalentClasses( :Q ObjectHasSelf( :likes ) )
  SubClassOf( :P :Q )
)"#;
    let want = &[("http://example.org/Peter", "http://example.org/Q")];
    check_types_all_modes("s1", s1, want);
    check_types_all_modes("s5", s5, want);
    check_types_all_modes("s6", s6, want);
    // Direct types on s1/s5/s6 must also include (:Peter, :Q).
    for (name, src) in [("s1", s1), ("s5", s5), ("s6", s6)] {
        let out = run_km_src(name, src, &["--realize=direct"], &[("KM_THREADS", "1")]);
        assert_eq!(
            pair_set(&out, "types"),
            BTreeSet::from([(
                "http://example.org/Peter".to_string(),
                "http://example.org/Q".to_string()
            )]),
            "{name} direct types"
        );
    }
}

#[test]
fn self_restriction_equivalence_siblings() {
    let p = "Prefix(:=<http://example.org/>)\n";
    let h6_subrole = format!(
        "{p}Ontology(
  Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s)) Declaration(Class(:Q))
  SubObjectPropertyOf(:r :s)
  ObjectPropertyAssertion(:r :a :a)
  EquivalentClasses(:Q ObjectHasSelf(:s))
)"
    );
    let h7_inv = format!(
        "{p}Ontology(
  Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s)) Declaration(Class(:Q))
  InverseObjectProperties(:r :s)
  ObjectPropertyAssertion(:r :a :a)
  EquivalentClasses(:Q ObjectHasSelf(:s))
)"
    );
    let h7_inv_expr = format!(
        "{p}Ontology(
  Declaration(ObjectProperty(:r)) Declaration(Class(:Q))
  ObjectPropertyAssertion(:r :a :a)
  EquivalentClasses(:Q ObjectHasSelf(ObjectInverseOf(:r)))
)"
    );
    let h9_same = format!(
        "{p}Ontology(
  Declaration(ObjectProperty(:r)) Declaration(Class(:Q))
  SameIndividual(:a :b)
  ObjectPropertyAssertion(:r :a :b)
  EquivalentClasses(:Q ObjectHasSelf(:r))
)"
    );
    let h13_trigger = format!(
        "{p}Ontology(
  Declaration(ObjectProperty(:r)) Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:Q))
  SubClassOf(:A :B)
  ClassAssertion(:A :a)
  ObjectPropertyAssertion(:r :a :a)
  EquivalentClasses(:Q ObjectHasSelf(:r))
)"
    );
    let h16_func_countermodel = format!(
        "{p}Ontology(
  Declaration(ObjectProperty(:r)) Declaration(Class(:C)) Declaration(Class(:Q))
  FunctionalObjectProperty(:r)
  ObjectPropertyAssertion(:r :a :b)
  ClassAssertion(:C :b)
  EquivalentClasses(:Q ObjectComplementOf(ObjectIntersectionOf(ObjectHasSelf(:r) ObjectComplementOf(:C))))
)"
    );
    check_types_all_modes(
        "h6_subrole",
        &h6_subrole,
        &[("http://example.org/a", "http://example.org/Q")],
    );
    check_types_all_modes(
        "h7_inv",
        &h7_inv,
        &[("http://example.org/a", "http://example.org/Q")],
    );
    check_types_all_modes(
        "h7_inv_expr",
        &h7_inv_expr,
        &[("http://example.org/a", "http://example.org/Q")],
    );
    check_types_all_modes(
        "h9_same",
        &h9_same,
        &[
            ("http://example.org/a", "http://example.org/Q"),
            ("http://example.org/b", "http://example.org/Q"),
        ],
    );
    check_types_all_modes(
        "h13_trigger",
        &h13_trigger,
        &[
            ("http://example.org/a", "http://example.org/A"),
            ("http://example.org/a", "http://example.org/B"),
            ("http://example.org/a", "http://example.org/Q"),
        ],
    );
    // Soundness check: in I = ({a,b}, r={(a,b)}, C={b}), C(a) does not hold,
    // while Q(a), Q(b), C(b) are entailed.
    check_types_all_modes(
        "h16_func",
        &h16_func_countermodel,
        &[
            ("http://example.org/a", "http://example.org/Q"),
            ("http://example.org/b", "http://example.org/C"),
            ("http://example.org/b", "http://example.org/Q"),
        ],
    );
}

#[test]
fn disjoint_and_asymmetric_cached_role_assertion_witnesses() {
    let p = "Prefix(:=<http://example.org/>)\n";
    let cases: &[(&str, &str, &[(&str, &str)])] = &[
        (
            "n1_self_disjoint",
            "Ontology(
  Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s)) Declaration(Class(:Q))
  DisjointObjectProperties(:r :s)
  ObjectPropertyAssertion(:r :a :a)
  EquivalentClasses(:Q ObjectComplementOf(ObjectHasSelf(:s)))
)",
            &[("http://example.org/a", "http://example.org/Q")],
        ),
        (
            "n2_val_disjoint",
            "Ontology(
  Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s)) Declaration(Class(:Q))
  DisjointObjectProperties(:r :s)
  ObjectPropertyAssertion(:r :a :b)
  EquivalentClasses(:Q ObjectComplementOf(ObjectHasValue(:s :b)))
)",
            &[("http://example.org/a", "http://example.org/Q")],
        ),
        (
            "n3_asym_val",
            "Ontology(
  Declaration(ObjectProperty(:r)) Declaration(Class(:Q))
  AsymmetricObjectProperty(:r)
  ObjectPropertyAssertion(:r :a :b)
  EquivalentClasses(:Q ObjectComplementOf(ObjectHasValue(:r :a)))
)",
            &[
                ("http://example.org/a", "http://example.org/Q"),
                ("http://example.org/b", "http://example.org/Q"),
            ],
        ),
        (
            "n4_merge_diff_disjoint",
            "Ontology(
  Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s)) Declaration(Class(:Q))
  DisjointObjectProperties(:r :s)
  ObjectPropertyAssertion(:r :a :b)
  ObjectPropertyAssertion(:s :c :b)
  EquivalentClasses(:Q ObjectComplementOf(ObjectOneOf(:c)))
)",
            &[("http://example.org/a", "http://example.org/Q")],
        ),
        (
            "n5_merge_same_attr",
            "Ontology(
  Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s)) Declaration(Class(:Q))
  DisjointObjectProperties(:r :s)
  ObjectPropertyAssertion(:r :a :b)
  ObjectPropertyAssertion(:s :a :c)
  EquivalentClasses(:Q ObjectComplementOf(ObjectOneOf(:c)))
)",
            &[("http://example.org/b", "http://example.org/Q")],
        ),
        (
            "n7_asym_merge",
            "Ontology(
  Declaration(ObjectProperty(:r)) Declaration(Class(:Q))
  AsymmetricObjectProperty(:r)
  ObjectPropertyAssertion(:r :a :b)
  ObjectPropertyAssertion(:r :b :c)
  EquivalentClasses(:Q ObjectComplementOf(ObjectOneOf(:c)))
)",
            &[
                ("http://example.org/a", "http://example.org/Q"),
                ("http://example.org/b", "http://example.org/Q"),
            ],
        ),
        (
            "n8_self_neg_disjoint_sub",
            "Ontology(
  Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s)) Declaration(ObjectProperty(:t)) Declaration(Class(:Q))
  SubObjectPropertyOf(:r :t)
  DisjointObjectProperties(:t :s)
  ObjectPropertyAssertion(:r :a :a)
  EquivalentClasses(:Q ObjectComplementOf(ObjectHasSelf(:s)))
)",
            &[("http://example.org/a", "http://example.org/Q")],
        ),
    ];
    for (name, body, want) in cases {
        let src = format!("{p}{body}");
        check_types_all_modes(name, &src, want);
    }
}

#[test]
fn w3c_self_restriction_cases_cli() {
    let cases_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../conformance/owl2/cases");

    // New-Feature-SelfRestriction-001:
    // Premise: ClassAssertion(ObjectHasSelf(:likes) :Peter)
    // Conclusion: ObjectPropertyAssertion(:likes :Peter :Peter)
    let p1 = cases_dir.join("New-Feature-SelfRestriction-001/premise.ofn");
    assert!(p1.is_file(), "missing {}", p1.display());
    for env in [&[][..], &[("KM_THREADS", "1")][..], &[("KM_NO_SOURCE_TBOX", "1")][..]] {
        let out = run_km_file(&p1, &["--realize", "--values"], env);
        assert_eq!(out["consistent"], true);
        assert_eq!(out["dropped"], 0);
        let vals = triple_set(&out, "values");
        assert!(
            vals.contains(&(
                "http://example.org/likes".to_string(),
                "http://example.org/Peter".to_string(),
                "http://example.org/Peter".to_string(),
            )),
            "001 values missing likes(Peter, Peter): {vals:?}"
        );
    }

    // New-Feature-SelfRestriction-002:
    // Premise: ObjectPropertyAssertion(:likes :Peter :Peter)
    // Conclusion: ClassAssertion(ObjectHasSelf(:likes) :Peter)
    // Check both the plugin's realization reduction (EquivalentClasses(:Q ObjectHasSelf(:likes)))
    // and direct refutation (ClassAssertion(ObjectComplementOf(ObjectHasSelf(:likes)) :Peter)).
    let p2 = cases_dir.join("New-Feature-SelfRestriction-002/premise.ofn");
    assert!(p2.is_file(), "missing {}", p2.display());
    let premise2 = std::fs::read_to_string(&p2).unwrap();
    let idx = premise2.rfind(')').expect("closing paren in premise.ofn");
    let realized2 = format!(
        "{}\n  Declaration(Class(:Q))\n  EquivalentClasses(:Q ObjectHasSelf(:likes))\n)",
        &premise2[..idx]
    );
    check_types_all_modes(
        "w3c_self_002_realize",
        &realized2,
        &[("http://example.org/Peter", "http://example.org/Q")],
    );

    let refuted2 = format!(
        "{}\n  ClassAssertion(ObjectComplementOf(ObjectHasSelf(:likes)) :Peter)\n)",
        &premise2[..idx]
    );
    for env in [&[][..], &[("KM_THREADS", "1")][..], &[("KM_NO_SOURCE_TBOX", "1")][..]] {
        let out = run_km_src("w3c_self_002_refute", &refuted2, &[], env);
        assert_eq!(out["consistent"], false, "002 refutation must be inconsistent");
        assert_eq!(out["dropped"], 0);
    }
}

#[test]
fn has_key_data_property_matches_hermit() {
    let non_entailed = r#"Prefix(:=<http://example.org/red#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/red-goal5>
Declaration(Class(:Person)) Declaration(Class(:Employee)) Declaration(Class(:Parent))
Declaration(ObjectProperty(:hasSSN)) Declaration(ObjectProperty(:hasChild)) Declaration(ObjectProperty(:hasParent))
Declaration(DataProperty(:empId)) Declaration(Datatype(:ShortCode))
SubClassOf(:Employee :Person)
HasKey(:Person (:hasSSN) ())
DatatypeDefinition(:ShortCode xsd:integer)
DLSafeRule(Body(ObjectPropertyAtom(:hasParent Variable(:x) Variable(:y))) Head(ClassAtom(:Parent Variable(:y))))
Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
ClassAssertion(:Employee :a) ClassAssertion(:Employee :b)
DifferentIndividuals(:a :b)
DataPropertyAssertion(:empId :a "v"^^:keydt0)
DataPropertyAssertion(:empId :b "v"^^:keydt0)
)"#;
    let out_non = run_km_src(
        "haskey_data_non_entailed",
        non_entailed,
        &["--unknown-datatypes=free"],
        &[("KM_THREADS", "1")],
    );
    assert_eq!(out_non["consistent"], true);
    assert_eq!(out_non["dropped"], 0);

    let entailed = non_entailed.replace(
        "HasKey(:Person (:hasSSN) ())",
        "HasKey(:Person (:hasSSN) ())\nHasKey(:Person () (:empId))",
    );
    let out_ent = run_km_src(
        "haskey_data_entailed",
        &entailed,
        &["--unknown-datatypes=free"],
        &[("KM_THREADS", "1")],
    );
    assert_eq!(out_ent["consistent"], false);
    assert_eq!(out_ent["dropped"], 0);
}

fn sub_set(val: &serde_json::Value) -> BTreeSet<(String, String)> {
    let mut pairs = BTreeSet::new();
    for row in val["subsumptions"].as_array().expect("subsumptions array") {
        let arr = row.as_array().unwrap();
        if arr.len() == 2 {
            let a = arr[0].as_str().unwrap().to_string();
            let b = arr[1].as_str().unwrap().to_string();
            if a != b {
                pairs.insert((a, b));
            }
        } else if arr.len() > 2 {
            let a = arr[0].as_str().unwrap().to_string();
            for sup in &arr[1..] {
                let b = sup.as_str().unwrap().to_string();
                if a != b {
                    pairs.insert((a.clone(), b));
                }
            }
        }
    }
    pairs
}

#[test]
fn merged_saturated_model_equivalent_pruner_witnesses() {
    let p = "Prefix(:=<http://example.org/>)\n";

    // Witness w2a (from 20k hunt ontology 11432): symmetric role backward
    // universal propagation through nested EquivalentClasses(∀r. …).
    // Root cause: `prepare_multiple_saturated_successor_merge_triggers` checked
    // `link_linker` instead of `reapply_linker || link_linker`.
    let w2a_all = format!(
        "{p}Ontology(
  Declaration(Class(:B)) Declaration(Class(:H0)) Declaration(Class(:H1)) Declaration(Class(:Q1))
  Declaration(ObjectProperty(:r0))
  SymmetricObjectProperty(:r0)
  EquivalentClasses(:H0 ObjectAllValuesFrom(:r0 :B))
  EquivalentClasses(:H1 ObjectAllValuesFrom(:r0 :H0))
  EquivalentClasses(:Q1 ObjectAllValuesFrom(:r0 :H1))
)"
    );
    let w2a_exact0 = format!(
        "{p}Ontology(
  Declaration(Class(:B)) Declaration(Class(:H0)) Declaration(Class(:H1)) Declaration(Class(:Q1))
  Declaration(ObjectProperty(:r0)) Declaration(ObjectProperty(:r2))
  InverseObjectProperties(:r2 :r0)
  SymmetricObjectProperty(:r0)
  SymmetricObjectProperty(:r2)
  EquivalentClasses(:H0 ObjectExactCardinality(0 ObjectInverseOf(:r2) ObjectComplementOf(:B)))
  EquivalentClasses(:H1 ObjectAllValuesFrom(:r0 :H0))
  EquivalentClasses(:Q1 ObjectAllValuesFrom(:r2 :H1))
)"
    );
    // Witness w2b: `test_role_successors_with_saturated_model_mergable` computed
    // `con_sat_des.get_negation() ^ negation` (always false) instead of
    // `op_con.negated ^ negation`, accepting `+C` as satisfying `∀r.¬C`.
    let w2b_op_neg = format!(
        "{p}Ontology(
  Declaration(Class(:A)) Declaration(Class(:C)) Declaration(Class(:E)) Declaration(Class(:Q))
  Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s))
  SubClassOf(:A ObjectSomeValuesFrom(:r :C))
  ObjectPropertyDomain(:s ObjectAllValuesFrom(:r ObjectComplementOf(:C)))
  EquivalentClasses(:Q ObjectAllValuesFrom(:s :E))
)"
    );
    // Witness w2i: `collect_successor_merging_nodes_and_concepts_for_saturation_node`
    // checked `*hash_role == role` instead of `*hash_role == super_role` (and
    // assumed adjacent keys in a Vec), dropping super-role ∀r2.¬C influences.
    let w2i_subrole = format!(
        "{p}Ontology(
  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C)) Declaration(Class(:E)) Declaration(Class(:Q))
  Declaration(ObjectProperty(:r1)) Declaration(ObjectProperty(:r2)) Declaration(ObjectProperty(:s))
  SubObjectPropertyOf(:r1 :r2)
  SubClassOf(:A ObjectAllValuesFrom(:s ObjectAllValuesFrom(:r2 ObjectComplementOf(:C))))
  SubClassOf(:B ObjectSomeValuesFrom(:r1 :C))
  EquivalentClasses(:Q ObjectAllValuesFrom(:s ObjectComplementOf(:B)))
)"
    );

    let tbox_cases: &[(&str, &str, (&str, &str))] = &[
        ("w2a_all", &w2a_all, ("http://example.org/Q1", "http://example.org/H0")),
        ("w2a_exact0", &w2a_exact0, ("http://example.org/Q1", "http://example.org/H0")),
        ("w2b_op_neg", &w2b_op_neg, ("http://example.org/A", "http://example.org/Q")),
        ("w2i_subrole", &w2i_subrole, ("http://example.org/A", "http://example.org/Q")),
    ];
    let mode_configs: &[(&str, &[&str], &[(&str, &str)])] = &[
        ("plain-t1", &[], &[("KM_THREADS", "1")]),
        ("realize-t1", &["--realize"], &[("KM_THREADS", "1")]),
        ("realize-t4", &["--realize"], &[("KM_THREADS", "4")]),
        ("realize-nosrc", &["--realize"], &[("KM_NO_SOURCE_TBOX", "1")]),
        ("realize-noret", &["--realize"], &[("KM_BRIDGE_NO_RETAINED_BASE", "1")]),
    ];
    for (name, src, want_sub) in tbox_cases {
        for (label, args, env) in mode_configs {
            let out = run_km_src(name, src, args, env);
            assert_eq!(out["consistent"], true, "{name} [{label}] consistent");
            assert_eq!(out["dropped"], 0, "{name} [{label}] dropped");
            let subs = sub_set(&out);
            assert!(
                subs.contains(&(want_sub.0.to_string(), want_sub.1.to_string())),
                "{name} [{label}] missing {want_sub:?} in {subs:?}"
            );
        }
    }

    // Witness w2e (negated and positive filler variants): backend-cached ABox
    // nominal with unmaterialized `r(a, b)` must not allow the merged-saturated
    // shortcut to assume `a` has no `r`-neighbours.
    let w2e_neg = format!(
        "{p}Ontology(
  Declaration(Class(:C)) Declaration(Class(:E)) Declaration(Class(:Q))
  Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s))
  Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
  ObjectPropertyAssertion(:r :a :b)
  ClassAssertion(:C :b)
  ObjectPropertyDomain(:s ObjectAllValuesFrom(:r ObjectComplementOf(:C)))
  EquivalentClasses(:Q ObjectAllValuesFrom(:s :E))
)"
    );
    check_types_all_modes(
        "w2e_cached_abox_neg",
        &w2e_neg,
        &[
            ("http://example.org/a", "http://example.org/Q"),
            ("http://example.org/b", "http://example.org/C"),
        ],
    );
    let w2e_pos = format!(
        "{p}Ontology(
  Declaration(Class(:D)) Declaration(Class(:E)) Declaration(Class(:Q))
  Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s))
  Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
  ObjectPropertyAssertion(:r :a :b)
  ClassAssertion(ObjectComplementOf(:D) :b)
  ObjectPropertyDomain(:s ObjectAllValuesFrom(:r :D))
  EquivalentClasses(:Q ObjectAllValuesFrom(:s :E))
)"
    );
    check_types_all_modes(
        "w2e_cached_abox_pos",
        &w2e_pos,
        &[("http://example.org/a", "http://example.org/Q")],
    );
}

#[test]
fn role_chain_automata_dual_orientation_and_equiv_witnesses() {
    let p = "Prefix(:=<http://example.org/a55/>)\n";

    // Witness w3_09207_min (from 20k hunt ontology 09207):
    // `t0 ∘ r0 ⊑ t0`, `t0 ⊑ t1`, `Symmetric(t1)` makes `t0` critical under
    // `t1` (and `t1⁻`) in BOTH orientations (`(t0, false)` and `(t0, true)`).
    // Previously `collect_recursive_traversal_critical_roles` keyed a HashMap
    // only by `RoleId` (overwriting one orientation) and
    // `get_relevant_recursive_traversal_critical_roles` /
    // `requires_recursive_traversal_for_role` ignored orientation, dropping the
    // forward `t0 ∘ r0*` branch from `t1⁻`'s automaton and missing `Q3 ⊑ Q1`.
    let w3_09207_min = format!(
        "{p}Ontology(
  Declaration(Class(:Q1))
  Declaration(Class(:Q3))
  Declaration(ObjectProperty(:r0))
  Declaration(ObjectProperty(:r1))
  Declaration(ObjectProperty(:t0))
  Declaration(ObjectProperty(:t1))
  Declaration(NamedIndividual(:a1))
  Declaration(NamedIndividual(:a2))
  Declaration(NamedIndividual(:a4))
  InverseObjectProperties(:r1 :r0)
  SubObjectPropertyOf(ObjectPropertyChain(:t0 :r0) :t0)
  SymmetricObjectProperty(:t1)
  SubObjectPropertyOf(:t0 :t1)
  ObjectPropertyAssertion(:r0 :a2 :a1)
  ObjectPropertyAssertion(:r1 :a2 :a4)
  EquivalentClasses(:Q1 ObjectHasValue(ObjectInverseOf(:t1) :a1))
  EquivalentClasses(:Q3 ObjectHasValue(:t0 :a4))
)"
    );

    // Non-symmetric outer super-role with explicit dual orientation:
    // `t0 ⊑ t1` AND `t0⁻ ⊑ t1` (without `Symmetric(t1)`).
    let w3_explicit_dual = format!(
        "{p}Ontology(
  Declaration(Class(:Q1))
  Declaration(Class(:Q3))
  Declaration(Class(:Q4))
  Declaration(ObjectProperty(:r0))
  Declaration(ObjectProperty(:r1))
  Declaration(ObjectProperty(:t0))
  Declaration(ObjectProperty(:t1))
  Declaration(NamedIndividual(:a1))
  Declaration(NamedIndividual(:a2))
  Declaration(NamedIndividual(:a4))
  InverseObjectProperties(:r1 :r0)
  SubObjectPropertyOf(ObjectPropertyChain(:t0 :r0) :t0)
  SubObjectPropertyOf(:t0 :t1)
  SubObjectPropertyOf(ObjectInverseOf(:t0) :t1)
  ObjectPropertyAssertion(:r0 :a2 :a1)
  ObjectPropertyAssertion(:r1 :a2 :a4)
  EquivalentClasses(:Q1 ObjectHasValue(:t1 :a1))
  EquivalentClasses(:Q3 ObjectHasValue(:t0 :a4))
  EquivalentClasses(:Q4 ObjectHasValue(ObjectInverseOf(:t0) :a1))
)"
    );

    // Full 20k hunt ontology 09207 (must entail both Q0 <= Q1 and Q3 <= Q1).
    let w3_09207_full = r#"Prefix(:=<http://example.org/a55/>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
  Declaration(Class(:A))
  Declaration(Class(:B))
  Declaration(Class(:Q0))
  Declaration(Class(:Q1))
  Declaration(Class(:Q2))
  Declaration(Class(:Q3))
  Declaration(ObjectProperty(:r0))
  Declaration(ObjectProperty(:r1))
  Declaration(ObjectProperty(:t0))
  Declaration(ObjectProperty(:t1))
  Declaration(NamedIndividual(:a0))
  Declaration(NamedIndividual(:a1))
  Declaration(NamedIndividual(:a2))
  Declaration(NamedIndividual(:a3))
  Declaration(NamedIndividual(:a4))
  InverseObjectProperties(:r1 :r0)
  IrreflexiveObjectProperty(:r0)
  IrreflexiveObjectProperty(:r1)
  SubObjectPropertyOf(ObjectPropertyChain(:t0 :r0) :t0)
  SymmetricObjectProperty(:t1)
  SubObjectPropertyOf(:r1 :t1)
  SubObjectPropertyOf(ObjectPropertyChain(:r0 :r1) :t1)
  SubObjectPropertyOf(:t0 :t1)
  ObjectPropertyAssertion(:r0 :a2 :a1)
  ObjectPropertyAssertion(:r1 :a2 :a4)
  ObjectPropertyAssertion(:r0 :a2 :a0)
  ObjectPropertyAssertion(:r1 :a2 :a4)
  ObjectPropertyAssertion(:r1 :a0 :a1)
  ClassAssertion(:A :a1)
  SubClassOf(:Q0 ObjectSomeValuesFrom(:t0 ObjectOneOf(:a2 :a1)))
  EquivalentClasses(:Q1 ObjectHasValue(ObjectInverseOf(:t1) :a1))
  SubClassOf(:Q2 ObjectHasValue(:t1 :a3))
  EquivalentClasses(:Q3 ObjectHasValue(:t0 :a4))
)"#;

    // Soundness + completeness control for dual-orientation recursive sub-role:
    // `t0 ∘ r0 ⊑ t0`, `t0 ⊑ t1`, `u ⊑ t1`, `Symmetric(t1)`.
    // Must entail `Q_t0 ⊑ Q_t1`, and must NOT entail `Q_u ⊑ Q_t1`.
    let w3_soundness_control = format!(
        "{p}Ontology(
  Declaration(Class(:C))
  Declaration(Class(:Q_t0))
  Declaration(Class(:Q_u))
  Declaration(Class(:Q_t1))
  Declaration(ObjectProperty(:r0))
  Declaration(ObjectProperty(:t0))
  Declaration(ObjectProperty(:u))
  Declaration(ObjectProperty(:t1))
  SubObjectPropertyOf(ObjectPropertyChain(:t0 :r0) :t0)
  SymmetricObjectProperty(:t1)
  SubObjectPropertyOf(:t0 :t1)
  SubObjectPropertyOf(:u :t1)
  EquivalentClasses(:Q_t0 ObjectSomeValuesFrom(:t0 ObjectSomeValuesFrom(:r0 :C)))
  EquivalentClasses(:Q_u ObjectSomeValuesFrom(:u ObjectSomeValuesFrom(:r0 :C)))
  EquivalentClasses(:Q_t1 ObjectSomeValuesFrom(ObjectInverseOf(:t1) :C))
)"
    );

    let mode_configs: &[(&str, &[&str], &[(&str, &str)])] = &[
        ("plain-t1", &[], &[("KM_THREADS", "1")]),
        ("realize-t1", &["--realize"], &[("KM_THREADS", "1")]),
        ("realize-t4", &["--realize"], &[("KM_THREADS", "4")]),
        ("realize-nosrc", &["--realize"], &[("KM_NO_SOURCE_TBOX", "1")]),
        ("realize-noret", &["--realize"], &[("KM_BRIDGE_NO_RETAINED_BASE", "1")]),
    ];

    for (label, args, env) in mode_configs {
        let out = run_km_src("w3_09207_min", &w3_09207_min, args, env);
        assert_eq!(out["consistent"], true, "w3_09207_min [{label}]");
        assert_eq!(out["dropped"], 0, "w3_09207_min [{label}]");
        let subs = sub_set(&out);
        assert!(
            subs.contains(&(
                "http://example.org/a55/Q3".to_string(),
                "http://example.org/a55/Q1".to_string(),
            )),
            "w3_09207_min [{label}] missing Q3 <= Q1: {subs:?}"
        );

        let out_full = run_km_src("w3_09207_full", w3_09207_full, args, env);
        assert_eq!(out_full["consistent"], true, "w3_09207_full [{label}]");
        assert_eq!(out_full["dropped"], 0, "w3_09207_full [{label}]");
        let subs_full = sub_set(&out_full);
        for sub_cls in ["http://example.org/a55/Q0", "http://example.org/a55/Q3"] {
            assert!(
                subs_full.contains(&(sub_cls.to_string(), "http://example.org/a55/Q1".to_string())),
                "w3_09207_full [{label}] missing {sub_cls} <= Q1: {subs_full:?}"
            );
        }

        let out2 = run_km_src("w3_explicit_dual", &w3_explicit_dual, args, env);
        assert_eq!(out2["consistent"], true, "w3_explicit_dual [{label}]");
        assert_eq!(out2["dropped"], 0, "w3_explicit_dual [{label}]");
        let subs2 = sub_set(&out2);
        assert!(
            subs2.contains(&(
                "http://example.org/a55/Q3".to_string(),
                "http://example.org/a55/Q1".to_string(),
            )),
            "w3_explicit_dual [{label}] missing Q3 <= Q1: {subs2:?}"
        );
        assert!(
            subs2.contains(&(
                "http://example.org/a55/Q4".to_string(),
                "http://example.org/a55/Q1".to_string(),
            )),
            "w3_explicit_dual [{label}] missing Q4 <= Q1: {subs2:?}"
        );

        let out3 = run_km_src("w3_soundness_control", &w3_soundness_control, args, env);
        assert_eq!(out3["consistent"], true, "w3_soundness_control [{label}]");
        assert_eq!(out3["dropped"], 0, "w3_soundness_control [{label}]");
        let subs3 = sub_set(&out3);
        assert!(
            subs3.contains(&(
                "http://example.org/a55/Q_t0".to_string(),
                "http://example.org/a55/Q_t1".to_string(),
            )),
            "w3_soundness_control [{label}] missing Q_t0 <= Q_t1: {subs3:?}"
        );
        assert!(
            !subs3.contains(&(
                "http://example.org/a55/Q_u".to_string(),
                "http://example.org/a55/Q_t1".to_string(),
            )),
            "w3_soundness_control [{label}] UNSOUND Q_u <= Q_t1: {subs3:?}"
        );
    }

    // Equivalent recursive sub-role under a symmetric super-role (`w3_equiv_subrole`):
    // `t0 ≡ t0_eq`, `t0 ∘ r0 ⊑ t0`, `t0_eq ⊑ t1`, `Symmetric(t1)` (valid OWL 2 DL
    // regular hierarchy). `Q_eq ≡ ∃t0_eq.∃r0.∃r0.C` must be subsumed by
    // `Q_t1 ≡ ∃t1⁻.C`, while `Q_u ≡ ∃u.∃r0.C` with `u ⊑ t1` must NOT be subsumed
    // by `Q_t1`. (Unit test `automata_test::struct_equiv_subrole_chain_is_recursive_traversal_critical`
    // directly exercises non-identical equivalent roles inside the chain head/tail.)
    let w3_equiv_subrole = format!(
        "{p}Ontology(
  Declaration(Class(:C))
  Declaration(Class(:Q_eq))
  Declaration(Class(:Q_u))
  Declaration(Class(:Q_t1))
  Declaration(ObjectProperty(:r0))
  Declaration(ObjectProperty(:t0))
  Declaration(ObjectProperty(:t0_eq))
  Declaration(ObjectProperty(:u))
  Declaration(ObjectProperty(:t1))
  EquivalentObjectProperties(:t0 :t0_eq)
  SubObjectPropertyOf(ObjectPropertyChain(:t0 :r0) :t0)
  SymmetricObjectProperty(:t1)
  SubObjectPropertyOf(:t0_eq :t1)
  SubObjectPropertyOf(:u :t1)
  EquivalentClasses(:Q_eq ObjectSomeValuesFrom(:t0_eq ObjectSomeValuesFrom(:r0 ObjectSomeValuesFrom(:r0 :C))))
  EquivalentClasses(:Q_u ObjectSomeValuesFrom(:u ObjectSomeValuesFrom(:r0 :C)))
  EquivalentClasses(:Q_t1 ObjectSomeValuesFrom(ObjectInverseOf(:t1) :C))
)"
    );
    for (label, args, env) in mode_configs {
        let out = run_km_src("w3_equiv_subrole", &w3_equiv_subrole, args, env);
        assert_eq!(out["consistent"], true, "w3_equiv_subrole [{label}]");
        assert_eq!(out["dropped"], 0, "w3_equiv_subrole [{label}]");
        let subs = sub_set(&out);
        assert!(
            subs.contains(&(
                "http://example.org/a55/Q_eq".to_string(),
                "http://example.org/a55/Q_t1".to_string(),
            )),
            "w3_equiv_subrole [{label}] missing Q_eq <= Q_t1: {subs:?}"
        );
        assert!(
            !subs.contains(&(
                "http://example.org/a55/Q_u".to_string(),
                "http://example.org/a55/Q_t1".to_string(),
            )),
            "w3_equiv_subrole [{label}] UNSOUND Q_u <= Q_t1: {subs:?}"
        );
    }
}

#[test]
fn older_01_02_and_phantom_neighbour_regression() {
    // OLDER-1: 11-axiom pure OWL 2 DL witness (`older_01_08648_noret_self_unsound.ofn`).
    // Previously unsoundly inferred `a0 : Q1` (despite explicit `r1(a0, a0)`) under
    // `KM_BRIDGE_NO_RETAINED_BASE=1` because anonymous saturation node IDs leaked into
    // `neighbour_role_combinations`, creating phantom temporary nominal `-15`.
    let older_01 = r#"Prefix(:=<http://example.org/a56/>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/a56/older01>
  Declaration(Class(:A))
  Declaration(Class(:Q1))
  Declaration(Class(:Q2))
  Declaration(Class(:Q3))
  Declaration(ObjectProperty(:r1))
  Declaration(ObjectProperty(:r2))
  Declaration(ObjectProperty(:r3))
  Declaration(NamedIndividual(:a0))
  Declaration(NamedIndividual(:a1))
  Declaration(NamedIndividual(:a2))
  Declaration(NamedIndividual(:a3))
  FunctionalObjectProperty(:r1)
  AsymmetricObjectProperty(:r2)
  ObjectPropertyAssertion(:r1 :a0 :a0)
  ObjectPropertyAssertion(:r2 :a3 :a0)
  ObjectPropertyAssertion(:r1 :a1 :a3)
  ObjectPropertyAssertion(:r3 :a0 :a1)
  ClassAssertion(:A :a3)
  ClassAssertion(:A :a0)
  EquivalentClasses(:Q1 ObjectComplementOf(ObjectHasSelf(ObjectInverseOf(:r1))))
  EquivalentClasses(:Q2 ObjectComplementOf(ObjectAllValuesFrom(:r1 ObjectComplementOf(:A))))
  EquivalentClasses(:Q3 ObjectMaxCardinality(1 :r3 ObjectOneOf(:a2)))
)"#;

    let modes_01: &[(&str, &[&str], &[(&str, &str)])] = &[
        ("default", &["--realize"], &[("KM_THREADS", "1")]),
        ("noret", &["--realize"], &[("KM_THREADS", "1"), ("KM_BRIDGE_NO_RETAINED_BASE", "1")]),
        ("t4", &["--realize"], &[("KM_THREADS", "4")]),
        ("values", &["--realize", "--values"], &[("KM_THREADS", "1")]),
        ("nosrc", &["--realize"], &[("KM_THREADS", "1"), ("KM_NO_SOURCE_TBOX", "1")]),
    ];
    let mut baseline_01: Option<BTreeSet<(String, String)>> = None;
    for (label, args, env) in modes_01 {
        let out = run_km_src("older_01", older_01, args, env);
        assert_eq!(out["consistent"], true, "older_01 [{label}] consistent");
        assert_eq!(out["dropped"], 0, "older_01 [{label}] dropped");
        let types = pair_set(&out, "types");
        assert!(
            !types.contains(&(
                "http://example.org/a56/a0".to_string(),
                "http://example.org/a56/Q1".to_string(),
            )),
            "older_01 [{label}] UNSOUND a0 : Q1 inferred: {types:?}"
        );
        if let Some(ref base) = baseline_01 {
            assert_eq!(&types, base, "older_01 [{label}] diverges from default");
        } else {
            baseline_01 = Some(types);
        }
    }

    // OLDER-2: 11-axiom witness (`older_02_31648_noret_maxcard_unsound.ofn`).
    // Previously unsoundly inferred `a1 : Q1` under `KM_BRIDGE_NO_RETAINED_BASE=1`
    // because anonymous saturation node ID `35` leaked into `neighbour_role_combinations`.
    let older_02 = r#"Prefix(:=<http://example.org/a56/>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/a56/older02>
  Declaration(Class(:D))
  Declaration(Class(:Q0))
  Declaration(Class(:Q1))
  Declaration(ObjectProperty(:r0))
  Declaration(ObjectProperty(:r1))
  Declaration(ObjectProperty(:r2))
  Declaration(NamedIndividual(:a0))
  Declaration(NamedIndividual(:a1))
  Declaration(NamedIndividual(:a2))
  Declaration(NamedIndividual(:a3))
  Declaration(NamedIndividual(:a4))
  IrreflexiveObjectProperty(:r1)
  InverseFunctionalObjectProperty(:r2)
  ObjectPropertyAssertion(:r2 :a0 :a1)
  ObjectPropertyAssertion(:r1 :a1 :a0)
  ObjectPropertyAssertion(:r2 :a4 :a2)
  ObjectPropertyAssertion(:r2 :a2 :a3)
  ObjectPropertyAssertion(:r0 :a0 :a3)
  DLSafeRule(Body(ObjectPropertyAtom(:r0 Variable(:x) Variable(:x))) Head(ClassAtom(:D Variable(:x))))
  SubClassOf(ObjectMinCardinality(1 ObjectInverseOf(:r2)) :Q0)
  SubClassOf(:Q0 ObjectMinCardinality(1 ObjectInverseOf(:r2)))
  EquivalentClasses(:Q1 ObjectMaxCardinality(0 :r2 ObjectOneOf(:a1 :a0)))
)"#;

    let modes_02: &[(&str, &[&str], &[(&str, &str)])] = &[
        ("default", &["--realize"], &[("KM_THREADS", "1")]),
        ("noret", &["--realize"], &[("KM_THREADS", "1"), ("KM_BRIDGE_NO_RETAINED_BASE", "1")]),
        ("t4", &["--realize"], &[("KM_THREADS", "4")]),
        ("values", &["--realize", "--values"], &[("KM_THREADS", "1")]),
    ];
    let mut baseline_02: Option<BTreeSet<(String, String)>> = None;
    for (label, args, env) in modes_02 {
        let out = run_km_src("older_02", older_02, args, env);
        assert_eq!(out["consistent"], true, "older_02 [{label}] consistent");
        assert_eq!(out["dropped"], 0, "older_02 [{label}] dropped");
        let types = pair_set(&out, "types");
        assert!(
            !types.contains(&(
                "http://example.org/a56/a1".to_string(),
                "http://example.org/a56/Q1".to_string(),
            )),
            "older_02 [{label}] UNSOUND a1 : Q1 inferred: {types:?}"
        );
        if let Some(ref base) = baseline_02 {
            assert_eq!(&types, base, "older_02 [{label}] diverges from default");
        } else {
            baseline_02 = Some(types);
        }
    }

    // Pure OWL 2 DL (no ObjectHasSelf, no SWRL) phantom-neighbour witness (`wit_zs1`).
    // Previously unsoundly declared satisfiable `P` unsatisfiable under
    // `KM_BRIDGE_NO_RETAINED_BASE=1` across 2.0.2j, 482d86a74, and 9c1304d4e.
    let wit_zs1 = r#"Prefix(:=<http://ex.org/>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://ex.org/zs1>
  Declaration(Class(:A))
  Declaration(Class(:B))
  Declaration(Class(:C))
  Declaration(Class(:K))
  Declaration(Class(:P))
  Declaration(ObjectProperty(:r))
  Declaration(ObjectProperty(:s))
  Declaration(ObjectProperty(:q))
  Declaration(NamedIndividual(:a0))
  Declaration(NamedIndividual(:a1))
  DifferentIndividuals(:a0 :a1)
  ClassAssertion(:A :a0)
  ClassAssertion(:A :a1)
  SubClassOf(:A ObjectSomeValuesFrom(:r :B))
  SubClassOf(:K ObjectMaxCardinality(1 :q owl:Thing))
  SubClassOf(:P ObjectIntersectionOf(
    ObjectOneOf(:a0)
    ObjectAllValuesFrom(:r ObjectMaxCardinality(1 ObjectInverseOf(:r) owl:Thing))
    ObjectSomeValuesFrom(:s ObjectIntersectionOf(ObjectOneOf(:a1) ObjectAllValuesFrom(:r :C)))
  ))
)"#;
    let export_path = std::env::temp_dir().join(format!(
        "km-rel210-export-{}.jsonl",
        std::process::id()
    ));
    let export_arg = format!("--export-model={}", export_path.display());
    for (label, args, env) in [
        ("default", &[][..], &[("KM_THREADS", "1")][..]),
        ("noret", &[][..], &[("KM_THREADS", "1"), ("KM_BRIDGE_NO_RETAINED_BASE", "1")][..]),
        ("realize-noret", &["--realize"][..], &[("KM_THREADS", "1"), ("KM_BRIDGE_NO_RETAINED_BASE", "1")][..]),
        ("export", &[export_arg.as_str()][..], &[("KM_THREADS", "1")][..]),
        ("export-noret", &[export_arg.as_str()][..], &[("KM_THREADS", "1"), ("KM_BRIDGE_NO_RETAINED_BASE", "1")][..]),
    ] {
        let out = run_km_src("wit_zs1", wit_zs1, args, env);
        let _ = std::fs::remove_file(&export_path);
        assert_eq!(out["consistent"], true, "wit_zs1 [{label}] consistent");
        assert_eq!(out["dropped"], 0, "wit_zs1 [{label}] dropped");
        assert!(
            out["unsatisfiable"].as_array().unwrap().is_empty(),
            "wit_zs1 [{label}] UNSOUND unsatisfiable classes: {:?}",
            out["unsatisfiable"]
        );
        let subs = sub_set(&out);
        assert!(
            subs.contains(&(
                "http://ex.org/P".to_string(),
                "http://ex.org/A".to_string(),
            )),
            "wit_zs1 [{label}] missing P <= A: {subs:?}"
        );
    }
}

/// Regression tests for Round-3 (`a60` BLOCKER-1..4 and OLDER-1..2):
/// non-retained resets (`KM_BRIDGE_NO_RETAINED_BASE=1`, `--export-model`
/// fallback, non-retained retries) never replay the native representative
/// cache, so sub-role/inverse existentials under functional/at-most super-roles,
/// multiple disjoint existentials under qualified/unqualified at-most bounds,
/// and 2-hop anonymous-to-nominal chains all agree across default, NORET,
/// NOSRC, T=4, all realization modes, and `--export-model` + `check-model`.
#[test]
fn round3_nonretained_no_replay_and_a60_witnesses() {
    let dir = std::env::temp_dir().join(format!("km-rel210-r3-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();

    let unsat_set = |val: &serde_json::Value| -> BTreeSet<String> {
        val["unsatisfiable"]
            .as_array()
            .expect("unsatisfiable array")
            .iter()
            .map(|v| v.as_str().unwrap().to_string())
            .collect()
    };

    let check_witness = |name: &str,
                         src: &str,
                         want_unsat: &[&str],
                         want_types: &[(&str, &str)],
                         allow_blocked_unravelling: bool| {
        let seq = COUNTER.fetch_add(1, Ordering::Relaxed);
        let ofn_path = dir.join(format!("{name}-{seq}.ofn"));
        std::fs::write(&ofn_path, src).unwrap();

        let modes: &[(&str, &[&str], &[(&str, &str)], bool)] = &[
            ("plain-def", &[], &[("KM_THREADS", "1")], false),
            ("plain-noret", &[], &[("KM_THREADS", "1"), ("KM_BRIDGE_NO_RETAINED_BASE", "1")], false),
            ("realize-def", &["--realize"], &[("KM_THREADS", "1")], true),
            ("realize-noret", &["--realize"], &[("KM_THREADS", "1"), ("KM_BRIDGE_NO_RETAINED_BASE", "1")], true),
            ("direct-noret", &["--realize=direct"], &[("KM_THREADS", "1"), ("KM_BRIDGE_NO_RETAINED_BASE", "1")], false),
            ("values-noret", &["--realize", "--values"], &[("KM_THREADS", "1"), ("KM_BRIDGE_NO_RETAINED_BASE", "1")], true),
            ("diff-noret", &["--different"], &[("KM_THREADS", "1"), ("KM_BRIDGE_NO_RETAINED_BASE", "1")], false),
            ("lenient-noret", &["--lenient", "--realize"], &[("KM_THREADS", "1"), ("KM_BRIDGE_NO_RETAINED_BASE", "1")], true),
            ("t4-noret", &["--realize"], &[("KM_THREADS", "4"), ("KM_BRIDGE_NO_RETAINED_BASE", "1")], true),
        ];

        let expected_unsat: BTreeSet<String> = want_unsat.iter().map(|s| (*s).to_string()).collect();
        let expected_types: BTreeSet<(String, String)> = want_types
            .iter()
            .map(|(i, c)| ((*i).to_string(), (*c).to_string()))
            .collect();

        let mut base_realize_types: Option<BTreeSet<(String, String)>> = None;
        for (label, args, env, check_types) in modes {
            let out = run_km_file(&ofn_path, args, env);
            assert_eq!(out["consistent"], true, "{name} [{label}] consistent");
            assert_eq!(out["dropped"], 0, "{name} [{label}] dropped");
            assert_eq!(
                unsat_set(&out),
                expected_unsat,
                "{name} [{label}] unsatisfiable mismatch"
            );
            if *check_types {
                let got_types = pair_set(&out, "types");
                for pair in &expected_types {
                    assert!(
                        got_types.contains(pair),
                        "{name} [{label}] missing type {pair:?} in {got_types:?}"
                    );
                }
                if let Some(ref base) = base_realize_types {
                    assert_eq!(&got_types, base, "{name} [{label}] types differ from default");
                } else {
                    base_realize_types = Some(got_types);
                }
            }
        }

        // Verify `--export-model` + `km check-model` passes (rc=0) in both default and NORET.
        for (label, env) in [
            ("export-def", &[("KM_THREADS", "1")][..]),
            ("export-noret", &[("KM_THREADS", "1"), ("KM_BRIDGE_NO_RETAINED_BASE", "1")][..]),
        ] {
            let exp_path = dir.join(format!("{name}-{seq}-{label}.jsonl"));
            let exp_arg = format!("--export-model={}", exp_path.display());
            let out = run_km_file(&ofn_path, &[exp_arg.as_str()], env);
            assert_eq!(out["consistent"], true, "{name} [{label}] consistent");
            assert_eq!(unsat_set(&out), expected_unsat, "{name} [{label}] unsat");
            let mut chk = Command::new(env!("CARGO_BIN_EXE_km"));
            for (k, _) in std::env::vars() {
                if k.starts_with("KM_") {
                    chk.env_remove(k);
                }
            }
            let chk_out = chk
                .arg("check-model")
                .arg(&ofn_path)
                .arg(&exp_path)
                .output()
                .expect("run km check-model");
            let _ = std::fs::remove_file(&exp_path);
            let chk_stdout = String::from_utf8_lossy(&chk_out.stdout);
            let chk_ok = chk_out.status.success()
                || (allow_blocked_unravelling
                    && chk_out.status.code() == Some(3)
                    && chk_stdout.contains("blocked nodes")
                    && !chk_stdout.contains("declined"));
            assert!(
                chk_ok,
                "{name} [{label}] check-model failed (rc={:?}): stdout={} stderr={}",
                chk_out.status.code(),
                chk_stdout,
                String::from_utf8_lossy(&chk_out.stderr)
            );
        }

        let _ = std::fs::remove_file(&ofn_path);
    };

    // a60 BLOCKER-1: sub-role existential + functional super-role.
    check_witness(
        "a60_blocker_01",
        r#"Prefix(:=<http://ex.org/a60/b1/>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://ex.org/a60/b1/ont>
  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:P)) Declaration(Class(:Q))
  Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s))
  Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
  SubObjectPropertyOf(:s :r)
  FunctionalObjectProperty(:r)
  SubClassOf(:A ObjectSomeValuesFrom(:s :B))
  ClassAssertion(:A :a)
  ClassAssertion(ObjectComplementOf(:B) :b)
  SubClassOf(:P ObjectIntersectionOf(ObjectOneOf(:b) ObjectHasValue(ObjectInverseOf(:r) :a)))
  EquivalentClasses(:Q ObjectComplementOf(ObjectHasValue(ObjectInverseOf(:r) :a)))
)"#,
        &["http://ex.org/a60/b1/P"],
        &[
            ("http://ex.org/a60/b1/a", "http://ex.org/a60/b1/A"),
            ("http://ex.org/a60/b1/b", "http://ex.org/a60/b1/Q"),
        ],
        false,
    );

    // a60 BLOCKER-2: two disjoint existentials on same role + <=2 r.T.
    check_witness(
        "a60_blocker_02",
        r#"Prefix(:=<http://ex.org/a60/b2/>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://ex.org/a60/b2/ont>
  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C)) Declaration(Class(:P)) Declaration(Class(:Q2))
  Declaration(ObjectProperty(:r))
  Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
  DisjointClasses(:B :C)
  SubClassOf(:A ObjectSomeValuesFrom(:r :B))
  SubClassOf(:A ObjectSomeValuesFrom(:r :C))
  SubClassOf(:A ObjectMaxCardinality(2 :r owl:Thing))
  ClassAssertion(:A :a)
  ClassAssertion(ObjectComplementOf(:B) :b)
  ClassAssertion(ObjectComplementOf(:C) :b)
  SubClassOf(:P ObjectIntersectionOf(ObjectOneOf(:b) ObjectHasValue(ObjectInverseOf(:r) :a)))
  EquivalentClasses(:Q2 ObjectComplementOf(ObjectHasValue(ObjectInverseOf(:r) :a)))
)"#,
        &["http://ex.org/a60/b2/P"],
        &[
            ("http://ex.org/a60/b2/a", "http://ex.org/a60/b2/A"),
            ("http://ex.org/a60/b2/b", "http://ex.org/a60/b2/Q2"),
        ],
        false,
    );

    // a60 BLOCKER-3: inverse sub-role existential (s^- <= r) + functional super-role.
    check_witness(
        "a60_blocker_03",
        r#"Prefix(:=<http://ex.org/a60/b3/>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://ex.org/a60/b3/ont>
  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:P)) Declaration(Class(:Q))
  Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s))
  Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
  SubObjectPropertyOf(ObjectInverseOf(:s) :r)
  FunctionalObjectProperty(:r)
  SubClassOf(:A ObjectSomeValuesFrom(ObjectInverseOf(:s) :B))
  ClassAssertion(:A :a)
  ClassAssertion(ObjectComplementOf(:B) :b)
  SubClassOf(:P ObjectIntersectionOf(ObjectOneOf(:b) ObjectHasValue(ObjectInverseOf(:r) :a)))
  EquivalentClasses(:Q ObjectComplementOf(ObjectHasValue(ObjectInverseOf(:r) :a)))
)"#,
        &["http://ex.org/a60/b3/P"],
        &[
            ("http://ex.org/a60/b3/a", "http://ex.org/a60/b3/A"),
            ("http://ex.org/a60/b3/b", "http://ex.org/a60/b3/Q"),
        ],
        false,
    );

    // a60 BLOCKER-4: qualified <=2 r.D + two disjoint existentials.
    check_witness(
        "a60_blocker_04",
        r#"Prefix(:=<http://ex.org/a60/b4/>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://ex.org/a60/b4/ont>
  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C)) Declaration(Class(:D))
  Declaration(Class(:P)) Declaration(Class(:Q))
  Declaration(ObjectProperty(:r))
  Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
  DisjointClasses(:B :C)
  SubClassOf(:B :D)
  SubClassOf(:C :D)
  SubClassOf(:A ObjectSomeValuesFrom(:r :B))
  SubClassOf(:A ObjectSomeValuesFrom(:r :C))
  SubClassOf(:A ObjectMaxCardinality(2 :r :D))
  ClassAssertion(:A :a)
  ClassAssertion(:D :b)
  ClassAssertion(ObjectComplementOf(:B) :b)
  ClassAssertion(ObjectComplementOf(:C) :b)
  SubClassOf(:P ObjectIntersectionOf(ObjectOneOf(:b) ObjectHasValue(ObjectInverseOf(:r) :a)))
  EquivalentClasses(:Q ObjectComplementOf(ObjectHasValue(ObjectInverseOf(:r) :a)))
)"#,
        &["http://ex.org/a60/b4/P"],
        &[
            ("http://ex.org/a60/b4/a", "http://ex.org/a60/b4/A"),
            ("http://ex.org/a60/b4/b", "http://ex.org/a60/b4/D"),
            ("http://ex.org/a60/b4/b", "http://ex.org/a60/b4/Q"),
        ],
        false,
    );

    // a60 OLDER-1: 2-hop anonymous-to-nominal indirect connection + <=0 s^-.B.
    check_witness(
        "a60_older_01",
        r#"Prefix(:=<http://ex.org/a60/o1/>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://ex.org/a60/o1/ont>
  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C)) Declaration(Class(:Q))
  Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s))
  Declaration(NamedIndividual(:a0)) Declaration(NamedIndividual(:a1)) Declaration(NamedIndividual(:a2))
  SubClassOf(:A ObjectSomeValuesFrom(:r :B))
  SubClassOf(:B ObjectHasValue(:s :a2))
  ClassAssertion(:A :a0)
  ClassAssertion(:A :a1)
  ClassAssertion(owl:Thing :a2)
  SubClassOf(:C ObjectIntersectionOf(ObjectOneOf(:a2) ObjectMaxCardinality(0 ObjectInverseOf(:s) :B)))
  EquivalentClasses(:Q ObjectMaxCardinality(0 ObjectInverseOf(:s) :B))
)"#,
        &["http://ex.org/a60/o1/C"],
        &[
            ("http://ex.org/a60/o1/a0", "http://ex.org/a60/o1/A"),
            ("http://ex.org/a60/o1/a1", "http://ex.org/a60/o1/A"),
        ],
        true,
    );

    // a60 OLDER-2: nondeterministic fork_resumed ontology with --export-model + check-model.
    check_witness(
        "a60_older_02",
        r#"Prefix(:=<http://ex.org/a60/o2/>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://ex.org/a60/o2/ont>
  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C)) Declaration(Class(:D))
  Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s))
  Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
  SubClassOf(:A ObjectSomeValuesFrom(:r :B))
  SubClassOf(:A ObjectUnionOf(:C :D))
  SubClassOf(:A ObjectMaxCardinality(2 :s owl:Thing))
  DisjointClasses(:C :D)
  ClassAssertion(:A :a)
  ClassAssertion(owl:Thing :b)
  ObjectPropertyAssertion(:s :a :b)
)"#,
        &[],
        &[("http://ex.org/a60/o2/a", "http://ex.org/a60/o2/A")],
        false,
    );

    let _ = std::fs::remove_dir_all(&dir);
}
