//! Adversarial review regression witnesses for a39 (`ace21128f..023bc22d0`, agent a40).
//!
//! Covers:
//! 1. BLOCKER-1a: `inert_role_abox_probes` (`b34e347a7`) routes non-positive
//!    `DifferentIndividuals` ABoxes with non-EL RBoxes (`InverseObjectProperties`,
//!    `SymmetricObjectProperty`, etc.) to `Route::ProductionAll`, where both
//!    in-process CB (`try_inproc_engine`) and forked CB (`cb_stack`) skip
//!    `__km_abox_probe_*` because `calc::is_internal_concept` matches `"__"`.
//!    Result: unsound `consistent: true` on inconsistent ontologies (joint-class
//!    clashes and single-class unsatisfiability) and exit-2 crash in `--realize`.
//! 2. BLOCKER-1b: `HasKey` chain reaction (`idle_rules` -> `idle_object_properties`
//!    -> `inert_role_abox_probes` -> CB): `idle_rules` accepts the bogus
//!    `consistent: true` verdict on `rule_free` and publishes `consistent: true`
//!    for an inconsistent `HasKey` ontology.
//! 3. BLOCKER-1c: `inert_role_abox_probes` + `try_inproc_engine` exports a broken
//!    CB model because CB has no witness for `__km_abox_probe_*`
//!    (`model_export.rs:998` falls back to element `0`).
//! 4. OLDER-1: pre-existing `inert_role_abox_probes` RBox chain closure bug
//!    (`frontend/mod.rs:1102`) misses chain heads when a chain body role is
//!    populated by `ReflexiveObjectProperty` or a TBox existential rather than an
//!    `ObjectPropertyAssertion`.

use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

static NEXT_ID: AtomicU64 = AtomicU64::new(0);

const PFX: &str = "Prefix(:=<http://example.org/a40reg#>)\nPrefix(owl:=<http://www.w3.org/2002/07/owl#>)\n";

fn run_km(source: &str, args: &[&str], extra_env: &[(&str, &str)]) -> std::process::Output {
    let path = std::env::temp_dir().join(format!(
        "km-review-a40-{}-{}.ofn",
        std::process::id(),
        NEXT_ID.fetch_add(1, Ordering::Relaxed)
    ));
    std::fs::write(&path, source).expect("write fixture");
    let bin = std::env::var("KM_A40_TEST_BIN")
        .unwrap_or_else(|_| env!("CARGO_BIN_EXE_km").to_string());
    let mut cmd = Command::new(bin);
    for (k, _) in std::env::vars() {
        if k.starts_with("KM_") && k != "KM_A40_TEST_BIN" {
            cmd.env_remove(k);
        }
    }
    cmd.env("KM_THREADS", "1");
    for (k, v) in extra_env {
        cmd.env(k, v);
    }
    cmd.arg("classify").args(args).arg(&path);
    let out = cmd.output().expect("run km classify");
    let _ = std::fs::remove_file(path);
    out
}

fn classify_json(source: &str, args: &[&str], extra_env: &[(&str, &str)]) -> serde_json::Value {
    let out = run_km(source, args, extra_env);
    assert!(
        out.status.success(),
        "km classify {args:?} failed ({:?}): {}",
        out.status.code(),
        String::from_utf8_lossy(&out.stderr)
    );
    serde_json::from_slice(&out.stdout).expect("valid JSON output")
}

/// BLOCKER-1a (joint class clash, non-EL RBox, in-process CB skips `__km_abox_probe_0`).
#[test]
fn blocker_1a_joint_class_clash_nonel_rbox_must_be_inconsistent() {
    let src = format!(
        "{PFX}Ontology(<http://example.org/a40reg>
Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C))
Declaration(Class(:E)) Declaration(Class(:F))
Declaration(ObjectProperty(:p)) Declaration(ObjectProperty(:q))
Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
InverseObjectProperties(:p :q)
SubClassOf(:A :B)
SubClassOf(:B ObjectSomeValuesFrom(:p :E))
SubClassOf(ObjectSomeValuesFrom(:q :E) :F)
DisjointClasses(:A :C)
ClassAssertion(:A :a)
ClassAssertion(:C :a)
DifferentIndividuals(:a :b)
)"
    );
    let cls = classify_json(&src, &[], &[]);
    assert_eq!(cls["consistent"], false, "classify must detect A(a) & C(a) clash: {cls}");

    let rel = classify_json(&src, &["--realize"], &[]);
    assert_eq!(rel["consistent"], false, "--realize must return consistent=false (not exit 2): {rel}");

    let vals = classify_json(&src, &["--values"], &[]);
    assert_eq!(vals["consistent"], false, "--values must detect A(a) & C(a) clash: {vals}");

    let diff = classify_json(&src, &["--different"], &[]);
    assert_eq!(diff["consistent"], false, "--different must detect A(a) & C(a) clash: {diff}");
}

/// BLOCKER-1a (single unsatisfiable asserted class, non-EL RBox).
#[test]
fn blocker_1a_single_unsat_asserted_class_nonel_rbox_must_be_inconsistent() {
    let src = format!(
        "{PFX}Ontology(<http://example.org/a40reg>
Declaration(Class(:A)) Declaration(Class(:C)) Declaration(Class(:D))
Declaration(ObjectProperty(:p)) Declaration(ObjectProperty(:q))
Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
InverseObjectProperties(:p :q)
SubClassOf(:C ObjectSomeValuesFrom(:p :D))
SubClassOf(:A :C)
SubClassOf(:A :D)
DisjointClasses(:C :D)
ClassAssertion(:A :a)
DifferentIndividuals(:a :b)
)"
    );
    let cls = classify_json(&src, &[], &[]);
    assert_eq!(cls["consistent"], false, "classify must detect unsat asserted :A: {cls}");

    let rel = classify_json(&src, &["--realize"], &[]);
    assert_eq!(rel["consistent"], false, "--realize must detect unsat asserted :A: {rel}");
}

/// BLOCKER-1a (forked CB arm in `race_cb_vs_ht` when HT declines / is unavailable).
#[test]
fn blocker_1a_forked_cb_must_not_skip_inert_abox_probes() {
    let src = format!(
        "{PFX}Ontology(<http://example.org/a40reg>
Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C))
Declaration(Class(:E)) Declaration(Class(:F))
Declaration(ObjectProperty(:p)) Declaration(ObjectProperty(:q))
Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
InverseObjectProperties(:p :q)
SubClassOf(:A :B)
SubClassOf(:B ObjectSomeValuesFrom(:p :E))
SubClassOf(ObjectSomeValuesFrom(:q :E) :F)
DisjointClasses(:A :C)
ClassAssertion(:A :a)
ClassAssertion(:C :a)
DifferentIndividuals(:a :b)
)"
    );
    let cls = classify_json(
        &src,
        &[],
        &[("KM_NO_INPROC_ENGINE", "1"), ("KM_TAB_BIN", "/bin/false")],
    );
    assert_eq!(cls["consistent"], false, "forked CB must detect A(a) & C(a) clash: {cls}");
}

/// BLOCKER-1b (`HasKey` chain reaction via `idle_rules` -> `idle_object_properties` -> `inert_role_abox_probes` -> CB).
#[test]
fn blocker_1b_haskey_clash_must_not_be_bypassed_by_idle_rules_plus_inert_probe() {
    let src = format!(
        "{PFX}Ontology(<http://example.org/a40reg>
Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:E)) Declaration(Class(:F))
Declaration(ObjectProperty(:p)) Declaration(ObjectProperty(:q)) Declaration(ObjectProperty(:r))
Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b)) Declaration(NamedIndividual(:c))
InverseObjectProperties(:p :q)
SubClassOf(:A :B)
SubClassOf(:B ObjectSomeValuesFrom(:p :E))
SubClassOf(ObjectSomeValuesFrom(:q :E) :F)
HasKey(:A (:r) ())
ClassAssertion(:A :a)
ClassAssertion(:A :b)
ObjectPropertyAssertion(:r :a :c)
ObjectPropertyAssertion(:r :b :c)
DifferentIndividuals(:a :b)
)"
    );
    let cls = classify_json(&src, &[], &[]);
    assert_eq!(cls["consistent"], false, "HasKey clash must be inconsistent: {cls}");
}

/// BLOCKER-1c (CB model export on consistent `inert_role_abox_probes` input must not fail model check).
#[test]
fn blocker_1c_export_model_on_inert_probe_must_not_fail_cb_model_check() {
    let src = format!(
        "{PFX}Ontology(<http://example.org/a40reg>
Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C))
Declaration(Class(:E)) Declaration(Class(:F))
Declaration(ObjectProperty(:p)) Declaration(ObjectProperty(:q))
Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
InverseObjectProperties(:p :q)
SubClassOf(:A :B)
SubClassOf(:B ObjectSomeValuesFrom(:p :E))
SubClassOf(ObjectSomeValuesFrom(:q :E) :F)
DisjointClasses(:A :C)
ClassAssertion(:A :a)
ClassAssertion(:C :b)
DifferentIndividuals(:a :b)
)"
    );
    let model_path = std::env::temp_dir().join(format!(
        "km-review-a40-model-{}-{}.jsonl",
        std::process::id(),
        NEXT_ID.fetch_add(1, Ordering::Relaxed)
    ));
    let mp = model_path.to_string_lossy().into_owned();
    let cls = classify_json(&src, &["--export-model", &mp], &[]);
    assert_eq!(cls["consistent"], true);
    let header = std::fs::read_to_string(&model_path)
        .expect("exported model file")
        .lines()
        .next()
        .unwrap_or("")
        .to_string();
    let _ = std::fs::remove_file(&model_path);
    assert!(
        !header.contains("cb-horn export failed the model check"),
        "CB model export must not fail ConceptAssertion check due to missing probe witness: {header}"
    );
}

/// OLDER-1 (pre-existing in `inert_role_abox_probes` for `role_assertions > 0`):
/// role chain `r o s <= t` with `ReflexiveObjectProperty(s)` makes `r(a,b)` observable via `t`.
#[test]
fn older_1_reflexive_role_chain_makes_asserted_role_observable() {
    let src = format!(
        "{PFX}Ontology(<http://example.org/a40reg>
Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C)) Declaration(Class(:D))
Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s)) Declaration(ObjectProperty(:t))
Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
ReflexiveObjectProperty(:s)
SubObjectPropertyOf(ObjectPropertyChain(:r :s) :t)
SubClassOf(ObjectSomeValuesFrom(:t :B) :C)
DisjointClasses(:A :C)
SubClassOf(:C ObjectComplementOf(:D))
ClassAssertion(:A :a)
ClassAssertion(:B :b)
ObjectPropertyAssertion(:r :a :b)
DifferentIndividuals(:a :b)
)"
    );
    let cls = classify_json(&src, &[], &[]);
    assert_eq!(cls["consistent"], false, "r(a,b) & s(b,b) => t(a,b) => C(a) clashes with A(a): {cls}");
}

/// OLDER-2 (pre-existing in `inert_role_abox_probes` for `role_assertions > 0`):
/// role chain `r o s <= t` with TBox-populated `s` (`Thing <= exists s.B`) makes `r(a,b)` observable via `t`.
#[test]
fn older_2_tbox_existential_role_chain_makes_asserted_role_observable() {
    let src = format!(
        "{PFX}Ontology(<http://example.org/a40reg>
Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C)) Declaration(Class(:D))
Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s)) Declaration(ObjectProperty(:t))
Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
SubClassOf(owl:Thing ObjectSomeValuesFrom(:s :B))
SubObjectPropertyOf(ObjectPropertyChain(:r :s) :t)
SubClassOf(ObjectSomeValuesFrom(:t :B) :C)
DisjointClasses(:A :C)
SubClassOf(:C ObjectComplementOf(:D))
ClassAssertion(:A :a)
ObjectPropertyAssertion(:r :a :b)
DifferentIndividuals(:a :b)
)"
    );
    let cls = classify_json(&src, &[], &[]);
    assert_eq!(cls["consistent"], false, "r(a,b) & exists s.B(b) => exists t.B(a) => C(a) clashes with A(a): {cls}");
}

/// OLDER-1 directly exercised through a legitimate `inert_role_abox_probes`
/// input (`:p <= :r`, non-EL `InverseObjectProperties(:p :q)`, ground `:r(:a,:b)`)
/// on in-process CB, forked CB, `--realize`, `--values`, and `--different`.
#[test]
fn older_1_inert_probe_nonel_rbox_cb_inproc_forked_and_extended_modes() {
    let src = format!(
        "{PFX}Ontology(<http://example.org/a40reg>
Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C))
Declaration(Class(:E)) Declaration(Class(:F))
Declaration(ObjectProperty(:p)) Declaration(ObjectProperty(:q)) Declaration(ObjectProperty(:r))
Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
InverseObjectProperties(:p :q)
SubObjectPropertyOf(:p :r)
SubClassOf(:A :B)
SubClassOf(:B ObjectSomeValuesFrom(:p :E))
SubClassOf(ObjectSomeValuesFrom(:q :E) :F)
DisjointClasses(:A :C)
ClassAssertion(:A :a)
ClassAssertion(:C :a)
ObjectPropertyAssertion(:r :a :b)
DifferentIndividuals(:a :b)
)"
    );
    let inproc_out = run_km(&src, &[], &[("KM_DEBUG_INERT_ABOX", "1"), ("KM_TIMING", "1")]);
    assert!(inproc_out.status.success(), "{}", String::from_utf8_lossy(&inproc_out.stderr));
    let stderr = String::from_utf8_lossy(&inproc_out.stderr);
    assert!(
        stderr.contains("KM_DEBUG_INERT_ABOX accept probes="),
        "expected legitimate inert_role_abox_probes admission: {stderr}"
    );
    let cls: serde_json::Value = serde_json::from_slice(&inproc_out.stdout).expect("valid JSON");
    assert_eq!(cls["consistent"], false, "in-process CB must detect probe clash: {cls}");

    let forked = classify_json(
        &src,
        &[],
        &[("KM_NO_INPROC_ENGINE", "1"), ("KM_TAB_BIN", "/bin/false")],
    );
    assert_eq!(forked["consistent"], false, "forked CB must detect probe clash: {forked}");

    let rel = classify_json(&src, &["--realize"], &[]);
    assert_eq!(rel["consistent"], false, "--realize must detect probe clash: {rel}");

    let vals = classify_json(&src, &["--values"], &[]);
    assert_eq!(vals["consistent"], false, "--values must detect probe clash: {vals}");

    let diff = classify_json(&src, &["--different"], &[]);
    assert_eq!(diff["consistent"], false, "--different must detect probe clash: {diff}");
}

/// OLDER-1 / BLOCKER-1c: consistent legitimate `inert_role_abox_probes` input
/// on a non-EL RBox must export a checked CB model without falling back to element 0.
#[test]
fn older_1_inert_probe_nonel_rbox_export_model_checked_cb() {
    let src = format!(
        "{PFX}Ontology(<http://example.org/a40reg>
Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C))
Declaration(Class(:E)) Declaration(Class(:F))
Declaration(ObjectProperty(:p)) Declaration(ObjectProperty(:q)) Declaration(ObjectProperty(:r))
Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b)) Declaration(NamedIndividual(:c))
InverseObjectProperties(:p :q)
SubObjectPropertyOf(:p :r)
SubClassOf(:A :B)
SubClassOf(:B ObjectSomeValuesFrom(:p :E))
SubClassOf(ObjectSomeValuesFrom(:q :E) :F)
DisjointClasses(:A :C)
ClassAssertion(:A :a)
ClassAssertion(:C :b)
ObjectPropertyAssertion(:r :a :b)
DifferentIndividuals(:a :b)
)"
    );
    let model_path = std::env::temp_dir().join(format!(
        "km-review-a41-model-{}-{}.jsonl",
        std::process::id(),
        NEXT_ID.fetch_add(1, Ordering::Relaxed)
    ));
    let mp = model_path.to_string_lossy().into_owned();
    let out = run_km(
        &src,
        &["--export-model", &mp],
        &[("KM_DEBUG_INERT_ABOX", "1"), ("KM_TIMING", "1")],
    );
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("KM_DEBUG_INERT_ABOX accept probes="),
        "expected legitimate inert_role_abox_probes admission: {stderr}"
    );
    let cls: serde_json::Value = serde_json::from_slice(&out.stdout).expect("valid JSON");
    assert_eq!(cls["consistent"], true);
    let header = std::fs::read_to_string(&model_path)
        .expect("exported model file")
        .lines()
        .next()
        .unwrap_or("")
        .to_string();
    let _ = std::fs::remove_file(&model_path);
    assert!(
        !header.contains("cb-horn export failed the model check"),
        "CB model export failed model check: {header}"
    );
    assert!(
        header.contains("\"checked\":true"),
        "exported model must be checked against the source: {header}"
    );
}

/// OLDER-4: lenient `HasKey` with missing declarations must succeed in
/// `--realize`, `--realize --values`, `--values`, and `--different` just as it
/// does in plain `classify --lenient`.
#[test]
fn older_4_lenient_haskey_missing_declarations_works_in_extended_modes() {
    let src = format!(
        "{PFX}Ontology(<http://example.org/a40reg>
HasKey(:A (:r) ())
ClassAssertion(:A :a)
ClassAssertion(:A :b)
ObjectPropertyAssertion(:r :a :c)
ObjectPropertyAssertion(:r :b :c)
DifferentIndividuals(:a :b)
)"
    );
    for args in [
        &["--lenient"][..],
        &["--lenient", "--realize"][..],
        &["--lenient", "--realize", "--values"][..],
        &["--lenient", "--values"][..],
        &["--lenient", "--different"][..],
    ] {
        let cls = classify_json(&src, args, &[]);
        assert_eq!(
            cls["consistent"], false,
            "HasKey lenient clash must return consistent=false for {args:?}: {cls}"
        );
    }
}

/// MINOR-1: certified rules route requests (`KM_RULES_ROUTE_FIRST=1`) must skip
/// `idle_object_properties` and `existence_only` as well as `idle_rules`.
#[test]
fn minor_1_certified_rules_route_skips_idle_property_rewrites() {
    let src = format!(
        "{PFX}Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Ontology(<http://example.org/a40reg>
Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C))
Declaration(ObjectProperty(:r))
Declaration(DataProperty(:dp))
Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
SubClassOf(:A DataSomeValuesFrom(:dp rdfs:Literal))
ClassAssertion(:A :a)
ObjectPropertyAssertion(:r :a :b)
DLSafeRule(Body(ClassAtom(:A Variable(:x))) Head(ClassAtom(:B Variable(:x))))
)"
    );
    let out = run_km(
        &src,
        &[],
        &[("KM_RULES_ROUTE_FIRST", "1"), ("KM_TIMING", "1")],
    );
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        !stderr.contains("idle object properties removed"),
        "KM_RULES_ROUTE_FIRST=1 must skip idle_object_properties: {stderr}"
    );
    assert!(
        !stderr.contains("existence-only data properties rewritten"),
        "KM_RULES_ROUTE_FIRST=1 must skip existence_only: {stderr}"
    );
    let cls: serde_json::Value = serde_json::from_slice(&out.stdout).expect("valid JSON");
    assert_eq!(cls["consistent"], true);
}

/// BLOCKER-1b defense in depth: even when an ontology with `HasKey` carries a
/// non-idle-removable super-property `:p <= :r`, `idle_rules` probes set
/// `KM_NO_INERT_ROLE_ABOX_PROBES=1` so the `HasKey -> idle_rules -> inert_role_abox_probes`
/// pipeline is impossible by construction.
#[test]
fn blocker_1b_idle_rules_never_triggers_inert_role_abox_probes() {
    let src = format!(
        "{PFX}Ontology(<http://example.org/a40reg>
Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:E)) Declaration(Class(:F))
Declaration(ObjectProperty(:p)) Declaration(ObjectProperty(:q))
Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:k))
Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b)) Declaration(NamedIndividual(:c))
InverseObjectProperties(:p :q)
SubObjectPropertyOf(:p :r)
SubClassOf(:A :B)
SubClassOf(:B ObjectSomeValuesFrom(:p :E))
SubClassOf(ObjectSomeValuesFrom(:q :E) :F)
HasKey(:A (:k) ())
ClassAssertion(:A :a)
ClassAssertion(:A :b)
ObjectPropertyAssertion(:r :a :b)
ObjectPropertyAssertion(:k :a :c)
ObjectPropertyAssertion(:k :b :c)
DifferentIndividuals(:a :b)
)"
    );
    let out = run_km(&src, &[], &[("KM_DEBUG_INERT_ABOX", "1"), ("KM_TIMING", "1")]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        !stderr.contains("KM_DEBUG_INERT_ABOX accept"),
        "idle_rules rewrite of HasKey must never trigger inert_role_abox_probes: {stderr}"
    );
    let cls: serde_json::Value = serde_json::from_slice(&out.stdout).expect("valid JSON");
    assert_eq!(cls["consistent"], false, "HasKey clash must be inconsistent: {cls}");
}

/// OLDER-4 companion check: extended modes inject missing declarations under
/// `--lenient` without enabling class-taxonomy-only step-6b rewrites (such as
/// `idle_data_properties` or `free_datatypes`), so `--data-properties` keeps
/// every undeclared data property intact and preserves strict unknown-datatype
/// refusal.
#[test]
fn older_4_extended_modes_declare_missing_without_step_6b_rewrites() {
    let src = format!(
        "{PFX}Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a40reg>
SubDataPropertyOf(:dp1 :dp2)
DataPropertyAssertion(:dp1 :a \"v\"^^xsd:string)
)"
    );
    let cls = classify_json(&src, &["--lenient", "--data-properties"], &[]);
    assert_eq!(cls["consistent"], true, "{cls}");
    let subs = cls["subdataproperties"].as_array().expect("subdataproperties");
    assert!(
        subs.iter().any(|row| {
            row == &serde_json::json!([":dp1", ":dp2"])
                || row == &serde_json::json!(["http://example.org/a40reg#dp1", "http://example.org/a40reg#dp2"])
        }),
        "missing declarations must be repaired without stripping :dp1/:dp2: {cls}"
    );
}

/// OLDER-2 inverse-expression variants: `ObjectInverseOf` on either side of
/// `SubObjectPropertyOf`, `EquivalentObjectProperties`, or a `RoleChain` head
/// propagates ground-role reachability through `__inv__*` proxies so
/// `inert_role_abox_probes` declines and the clash is detected.
#[test]
fn older_2_inverse_and_equiv_role_chains_reject_inert_probes() {
    let cases = [
        // SubObjectPropertyOf(ObjectInverseOf(:r) ObjectInverseOf(:t))
        format!(
            "{PFX}Ontology(<http://example.org/a40reg>
Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C))
Declaration(Class(:X)) Declaration(Class(:Y))
Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:t))
Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
SubClassOf(:X ObjectComplementOf(:Y))
SubObjectPropertyOf(ObjectInverseOf(:r) ObjectInverseOf(:t))
SubClassOf(ObjectSomeValuesFrom(:t :B) :C)
SubClassOf(ObjectIntersectionOf(:A :C) owl:Nothing)
ClassAssertion(:A :a) ClassAssertion(:B :b)
ObjectPropertyAssertion(:r :a :b)
DifferentIndividuals(:a :b)
)"
        ),
        // EquivalentObjectProperties(:r ObjectInverseOf(:t))
        format!(
            "{PFX}Ontology(<http://example.org/a40reg>
Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C))
Declaration(Class(:X)) Declaration(Class(:Y))
Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:t))
Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
SubClassOf(:X ObjectComplementOf(:Y))
EquivalentObjectProperties(:r ObjectInverseOf(:t))
SubClassOf(ObjectSomeValuesFrom(:t :A) :C)
SubClassOf(ObjectIntersectionOf(:B :C) owl:Nothing)
ClassAssertion(:A :a) ClassAssertion(:B :b)
ObjectPropertyAssertion(:r :a :b)
DifferentIndividuals(:a :b)
)"
        ),
        // SubObjectPropertyOf(ObjectPropertyChain(:r :s) ObjectInverseOf(:t))
        format!(
            "{PFX}Ontology(<http://example.org/a40reg>
Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C))
Declaration(Class(:X)) Declaration(Class(:Y))
Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s)) Declaration(ObjectProperty(:t))
Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
SubClassOf(:X ObjectComplementOf(:Y))
ReflexiveObjectProperty(:s)
SubObjectPropertyOf(ObjectPropertyChain(:r :s) ObjectInverseOf(:t))
SubClassOf(ObjectSomeValuesFrom(:t :A) :C)
SubClassOf(ObjectIntersectionOf(:B :C) owl:Nothing)
ClassAssertion(:A :a) ClassAssertion(:B :b)
ObjectPropertyAssertion(:r :a :b)
DifferentIndividuals(:a :b)
)"
        ),
    ];
    for src in &cases {
        let out = run_km(src, &[], &[("KM_DEBUG_INERT_ABOX", "1")]);
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("KM_DEBUG_INERT_ABOX decline=observable-ground-role"),
            "expected observable-ground-role decline: {stderr}"
        );
        let cls: serde_json::Value = serde_json::from_slice(&out.stdout).expect("valid JSON");
        assert_eq!(cls["consistent"], false, "clash must be detected: {cls}");
    }
}
