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

fn km_bin() -> String {
    std::env::var("KM_A40_TEST_BIN").unwrap_or_else(|_| env!("CARGO_BIN_EXE_km").to_string())
}

fn make_inert_disj_ont(n_pad: usize, extra: &str, inconsistent: bool) -> String {
    let mut s = format!(
        "{PFX}Ontology(<http://example.org/a40reg/incr>\n\
         Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C)) \
         Declaration(Class(:D)) Declaration(Class(:E))\n\
         Declaration(ObjectProperty(:p)) Declaration(ObjectProperty(:r))\n\
         Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))\n\
         SubObjectPropertyOf(:p :r)\n"
    );
    for i in 0..n_pad {
        s.push_str(&format!("Declaration(Class(:P{i}))\nSubClassOf(:P{i} :B)\n"));
    }
    s.push_str(
        "SubClassOf(:A ObjectUnionOf(:B :C))\n\
         SubClassOf(:B ObjectComplementOf(:D))\n\
         SubClassOf(:C ObjectComplementOf(:D))\n\
         SubClassOf(:B ObjectSomeValuesFrom(:p :E))\n",
    );
    if inconsistent {
        s.push_str("ClassAssertion(:A :a)\nClassAssertion(:D :a)\n");
    } else {
        s.push_str("ClassAssertion(:A :a)\nClassAssertion(:D :b)\n");
    }
    s.push_str("ObjectPropertyAssertion(:r :a :b)\nDifferentIndividuals(:a :b)\n");
    if !extra.is_empty() {
        s.push_str(extra);
        s.push('\n');
    }
    s.push_str(")\n");
    s
}

/// Round-2 BLOCKER-1: `km incremental-source` replace transactions and direct
/// `KM_PUBLIC_SUBJECT_IRIS_FILE` / `KM_BRIDGE_PUBLIC_SUBJECT_FILE` runs on
/// inert-role ABox fast-path ontologies must include the internal probes in the
/// restricted subject list, agree with from-scratch `km classify`, and never
/// leak `__km_abox_probe_*` into stdout or stderr.
#[test]
fn round2_blocker1_incremental_source_and_subject_restriction_preserve_probes() {
    use std::io::Write;
    use std::process::Stdio;

    // 1. `km incremental-source`: consistent -> consistent -> inconsistent (small & padded)
    for n_pad in [0usize, 50] {
        let rev1 = make_inert_disj_ont(n_pad, "", false);
        let rev2 = make_inert_disj_ont(n_pad, "SubClassOf(:E :B)", false);
        let rev3 = make_inert_disj_ont(n_pad, "SubClassOf(:E :B)", true);
        let script = format!(
            "{}\n{}\n{}\n",
            serde_json::json!({"op": "init", "functional_syntax": rev1}),
            serde_json::json!({"op": "replace", "functional_syntax": rev2}),
            serde_json::json!({"op": "replace", "functional_syntax": rev3}),
        );
        let mut cmd = Command::new(km_bin());
        for (k, _) in std::env::vars() {
            if k.starts_with("KM_") && k != "KM_A40_TEST_BIN" {
                cmd.env_remove(k);
            }
        }
        cmd.env("KM_THREADS", "1")
            .args(["incremental-source", "--iris", "full"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        let mut child = cmd.spawn().expect("spawn km incremental-source");
        child
            .stdin
            .as_mut()
            .unwrap()
            .write_all(script.as_bytes())
            .expect("write script");
        let out = child.wait_with_output().expect("wait incremental-source");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "rc={:?} stderr={stderr}", out.status.code());
        assert!(
            !stdout.contains("__km_abox_probe_") && !stderr.contains("__km_abox_probe_"),
            "probe name leaked in incremental-source: stdout={stdout} stderr={stderr}"
        );
        let responses: Vec<serde_json::Value> = stdout
            .lines()
            .filter(|l| !l.trim().is_empty())
            .map(|l| serde_json::from_str(l).expect("valid JSONL response"))
            .collect();
        assert_eq!(responses.len(), 3, "{responses:?}");
        for (idx, (resp, expected_src, expected_cons)) in [
            (&responses[0], &rev1, true),
            (&responses[1], &rev2, true),
            (&responses[2], &rev3, false),
        ]
        .into_iter()
        .enumerate()
        {
            assert_eq!(resp["status"], "ok", "step {idx} failed (n_pad={n_pad}): {resp}");
            let scratch = classify_json(expected_src, &["--iris", "full"], &[]);
            assert_eq!(resp["result"]["consistent"], expected_cons, "step {idx}: {resp}");
            assert_eq!(
                resp["result"]["consistent"], scratch["consistent"],
                "step {idx} consistency mismatch vs from-scratch"
            );
            if expected_cons {
                assert_eq!(
                    resp["result"]["subsumptions"], scratch["subsumptions"],
                    "step {idx} subsumptions mismatch vs from-scratch"
                );
                assert_eq!(
                    resp["result"]["unsatisfiable"], scratch["unsatisfiable"],
                    "step {idx} unsatisfiable mismatch vs from-scratch"
                );
            }
        }
    }

    // 2. Direct `KM_PUBLIC_SUBJECT_IRIS_FILE` (non-empty and empty `[]`) and
    //    direct `KM_BRIDGE_PUBLIC_SUBJECT_FILE` on both consistent and inconsistent inputs.
    for (env_key, payload) in [
        (
            "KM_PUBLIC_SUBJECT_IRIS_FILE",
            r#"["http://example.org/a40reg#A","http://example.org/a40reg#B"]"#,
        ),
        ("KM_PUBLIC_SUBJECT_IRIS_FILE", "[]"),
        ("KM_BRIDGE_PUBLIC_SUBJECT_FILE", r#"["A"]"#),
        ("KM_BRIDGE_PUBLIC_SUBJECT_FILE", "[]"),
    ] {
        let subj_path = std::env::temp_dir().join(format!(
            "km-review-a40-subj-{}-{}.json",
            std::process::id(),
            NEXT_ID.fetch_add(1, Ordering::Relaxed)
        ));
        std::fs::write(&subj_path, payload).expect("write subject file");
        let subj_str = subj_path.to_string_lossy().into_owned();
        for inconsistent in [false, true] {
            let src = make_inert_disj_ont(10, "", inconsistent);
            let out = run_km(
                &src,
                &["--iris", "full"],
                &[(env_key, &subj_str)],
            );
            let stdout = String::from_utf8_lossy(&out.stdout);
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert!(
                out.status.success(),
                "{env_key}={payload} inconsistent={inconsistent} failed ({:?}): {stderr}",
                out.status.code()
            );
            assert!(
                !stdout.contains("__km_abox_probe_") && !stderr.contains("__km_abox_probe_"),
                "probe leaked for {env_key}={payload}: stdout={stdout} stderr={stderr}"
            );
            let cls: serde_json::Value = serde_json::from_slice(&out.stdout).expect("valid JSON");
            assert_eq!(
                cls["consistent"], !inconsistent,
                "{env_key}={payload} wrong consistency: {cls}"
            );
        }
        let _ = std::fs::remove_file(&subj_path);
    }
}

/// Round-2 BLOCKER-2: `--time-limit` (anytime mode) must retain lower bounds
/// and snapshots on `inert_role_abox_probes` ontologies instead of dropping
/// them to 0 subsumptions, and must never leak internal probe names.
#[test]
fn round2_blocker2_anytime_retains_lower_bounds_on_inert_role_probes() {
    let n = 1_500usize;
    let build = |inconsistent: bool| {
        let mut s = format!(
            "{PFX}Ontology(<http://example.org/a40reg/anytime>\n\
             Declaration(ObjectProperty(:p)) Declaration(ObjectProperty(:r))\n\
             Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))\n\
             SubObjectPropertyOf(:p :r)\n"
        );
        for i in 0..n {
            for c in ["A", "B", "C", "D", "X", "Y", "Z"] {
                s.push_str(&format!("Declaration(Class(:{c}{i}))\n"));
            }
        }
        for i in 0..n {
            s.push_str(&format!(
                "SubClassOf(:A{i} ObjectUnionOf(:B{i} :C{i}))\n\
                 SubClassOf(:B{i} ObjectUnionOf(:X{i} :Y{i}))\n\
                 SubClassOf(:C{i} ObjectUnionOf(:Y{i} :Z{i}))\n\
                 SubClassOf(:X{i} :D{i})\nSubClassOf(:Y{i} :D{i})\nSubClassOf(:Z{i} :D{i})\n\
                 SubClassOf(:D{i} ObjectSomeValuesFrom(:p :A{}))\n\
                 SubClassOf(:D{i} ObjectAllValuesFrom(:p ObjectUnionOf(:B{} :C{})))\n\
                 SubClassOf(ObjectIntersectionOf(:X{i} :Z{i}) owl:Nothing)\n",
                (i * 17 + 5) % n,
                (i + 1) % n,
                (i + 3) % n,
            ));
        }
        if inconsistent {
            s.push_str("ClassAssertion(:X0 :a)\nClassAssertion(:Z0 :a)\n");
        } else {
            s.push_str("ClassAssertion(:A0 :a)\n");
        }
        s.push_str("ObjectPropertyAssertion(:r :a :b)\nDifferentIndividuals(:a :b)\n)\n");
        s
    };

    // Consistent fast-path ontology under Stage A only and full ABCT:
    // partial output must carry all told subsumptions (>0), never leak probes.
    let cons_src = build(false);
    for stages in ["A", "AB", "ABCT"] {
        let out = run_km(
            &cons_src,
            &["--time-limit", "1.0"],
            &[("KM_ANYTIME_STAGES", stages)],
        );
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "stages={stages} stderr={stderr}");
        assert!(
            !stdout.contains("__km_abox_probe_") && !stderr.contains("__km_abox_probe_"),
            "probe leak under anytime stages={stages}"
        );
        let v: serde_json::Value = serde_json::from_slice(&out.stdout).expect("valid JSON");
        let subs = v["subsumptions"].as_array().expect("subsumptions");
        assert!(
            subs.len() >= 3 * n,
            "anytime stages={stages} lost told lower bound (got {} rows, expected >= {}): stderr={stderr}",
            subs.len(),
            3 * n
        );
        if v["complete"] == false {
            assert!(
                v["consistent"].is_null(),
                "incomplete ABox anytime answer must not claim consistency: {v}"
            );
        } else {
            assert_eq!(v["consistent"], true);
        }
    }

    // Inconsistent fast-path ontology where the EL subset entails `P_a ⊑ ⊥`:
    // Stage B detects the clash and publishes the complete inconsistent answer
    // without leaking probe names.
    let incons_src = build(true);
    let out = run_km(&incons_src, &["--time-limit", "1.5"], &[("KM_ANYTIME_STAGES", "ABCT")]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "inconsistent anytime stderr={stderr}");
    assert!(
        !stdout.contains("__km_abox_probe_") && !stderr.contains("__km_abox_probe_"),
        "probe leak on inconsistent anytime"
    );
    let v: serde_json::Value = serde_json::from_slice(&out.stdout).expect("valid JSON");
    assert_eq!(v["consistent"], false, "inconsistent anytime answer: {v}");
    assert_eq!(v["complete"], true, "EL probe clash should complete: {v}");
}

/// Round-2 OLDER-1 & OLDER-2: `ReflexiveObjectProperty(ObjectInverseOf(:r))`
/// and `TransitiveObjectProperty(ObjectInverseOf(:r))` must produce all
/// reflexive self-loops in `--values` and finish `--different` quickly via HT.
#[test]
fn round2_older1_and_older2_reflexive_inverse_values_and_different() {
    let src_values = format!(
        "{PFX}Ontology(<http://example.org/a40reg/older1>\n\
         Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C)) \
         Declaration(Class(:D)) Declaration(Class(:E))\n\
         Declaration(ObjectProperty(:p)) Declaration(ObjectProperty(:r))\n\
         Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b)) Declaration(NamedIndividual(:c))\n\
         SubObjectPropertyOf(:p :r)\n\
         TransitiveObjectProperty(ObjectInverseOf(:r))\n\
         ReflexiveObjectProperty(ObjectInverseOf(:r))\n\
         SubClassOf(:D ObjectComplementOf(:E))\n\
         SubClassOf(:D ObjectSomeValuesFrom(:p :E))\n\
         DisjointClasses(:A :C)\n\
         SubClassOf(:A :B)\n\
         ClassAssertion(:A :a)\n\
         ClassAssertion(:C :b)\n\
         ObjectPropertyAssertion(:r :a :b)\n\
         ObjectPropertyAssertion(:r :b :c)\n\
         DifferentIndividuals(:a :b)\n\
         )\n"
    );
    let v = classify_json(&src_values, &["--values", "--iris", "full"], &[]);
    assert_eq!(v["consistent"], true);
    let vals = v["values"].as_array().expect("values array");
    for ind in ["a", "b", "c"] {
        let pair = serde_json::json!([
            "http://example.org/a40reg#r",
            format!("http://example.org/a40reg#{ind}"),
            format!("http://example.org/a40reg#{ind}")
        ]);
        assert!(
            vals.contains(&pair),
            "missing reflexive self-loop {pair} in --values output: {vals:?}"
        );
    }

    let src_diff = format!(
        "{PFX}Ontology(<http://example.org/a40reg/older2>\n\
         Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C)) \
         Declaration(Class(:D)) Declaration(Class(:E)) Declaration(Class(:G)) Declaration(Class(:H))\n\
         Declaration(ObjectProperty(:p)) Declaration(ObjectProperty(:r))\n\
         Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b)) Declaration(NamedIndividual(:c))\n\
         SubObjectPropertyOf(:p :r)\n\
         TransitiveObjectProperty(ObjectInverseOf(:r))\n\
         ReflexiveObjectProperty(ObjectInverseOf(:r))\n\
         SubClassOf(:D ObjectComplementOf(:E))\n\
         SubClassOf(:D ObjectSomeValuesFrom(:p :E))\n\
         SubClassOf(:A ObjectUnionOf(:B :C))\n\
         SubClassOf(:B ObjectComplementOf(:G))\n\
         SubClassOf(:C :H)\n\
         ClassAssertion(:A :a)\n\
         ClassAssertion(:G :a)\n\
         ObjectPropertyAssertion(:r :a :b)\n\
         ObjectPropertyAssertion(:r :b :c)\n\
         )\n"
    );
    let t0 = std::time::Instant::now();
    let d = classify_json(&src_diff, &["--different", "--iris", "full"], &[]);
    assert!(
        t0.elapsed().as_secs_f64() < 10.0,
        "OLDER-2 regression: --different took {:.2}s",
        t0.elapsed().as_secs_f64()
    );
    assert_eq!(d["consistent"], true);
    assert_eq!(d["different"], serde_json::json!([]));
}

/// Round-2 MINOR-1 / MINOR-2: `--export-model` on both CB-Horn and HT-bridge
/// inert-role ABox ontologies must pass `check-model` and never emit
/// `__km_abox_probe_*` in element `context` metadata, stdout, or stderr.
#[test]
fn round2_minor1_export_model_hides_internal_probe_context_names() {
    let cases = [
        // CB-Horn route
        format!(
            "{PFX}Ontology(<http://example.org/a40reg/minor1>\n\
             Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C)) \
             Declaration(Class(:E)) Declaration(Class(:F))\n\
             Declaration(ObjectProperty(:p)) Declaration(ObjectProperty(:q)) Declaration(ObjectProperty(:r))\n\
             Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))\n\
             InverseObjectProperties(:p :q)\n\
             SubObjectPropertyOf(:p :r)\n\
             SubClassOf(:A :B)\n\
             SubClassOf(:B ObjectSomeValuesFrom(:p :E))\n\
             SubClassOf(ObjectSomeValuesFrom(:q :E) :F)\n\
             DisjointClasses(:A :C)\n\
             ClassAssertion(:A :a)\n\
             ClassAssertion(:C :b)\n\
             ObjectPropertyAssertion(:r :a :b)\n\
             DifferentIndividuals(:a :b)\n\
             )\n"
        ),
        // HT-bridge route
        format!(
            "{PFX}Ontology(<http://example.org/a40reg/minor2>\n\
             Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C)) \
             Declaration(Class(:D)) Declaration(Class(:E))\n\
             Declaration(ObjectProperty(:p)) Declaration(ObjectProperty(:r))\n\
             Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))\n\
             SubObjectPropertyOf(:p :r)\n\
             DisjointUnion(:A :B :C)\n\
             SubClassOf(:B ObjectSomeValuesFrom(:p :E))\n\
             SubClassOf(:C ObjectAllValuesFrom(:p :D))\n\
             ClassAssertion(:A :a)\n\
             ClassAssertion(:B :a)\n\
             ObjectPropertyAssertion(:r :a :b)\n\
             DifferentIndividuals(:a :b)\n\
             )\n"
        ),
    ];
    for (idx, src) in cases.iter().enumerate() {
        let model_path = std::env::temp_dir().join(format!(
            "km-review-a40-minor-{}-{}-{idx}.jsonl",
            std::process::id(),
            NEXT_ID.fetch_add(1, Ordering::Relaxed)
        ));
        let model_str = model_path.to_string_lossy().into_owned();
        let out = run_km(src, &["--export-model", &model_str, "--iris", "full"], &[]);
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "case {idx} failed: {stderr}");
        let model_text = std::fs::read_to_string(&model_path).expect("read exported model");
        let _ = std::fs::remove_file(&model_path);
        assert!(
            !stdout.contains("__km_abox_probe_")
                && !stderr.contains("__km_abox_probe_")
                && !model_text.contains("__km_abox_probe_"),
            "case {idx} leaked internal probe name in model export: {model_text}"
        );
        let header: serde_json::Value =
            serde_json::from_str(model_text.lines().next().expect("header")).expect("header JSON");
        assert_eq!(header["status"], "ok", "case {idx}: {header}");
        assert_eq!(header["checked"], true, "case {idx}: {header}");
    }
}

/// Kills mutation M2 (`src/elcomplete.rs`: disabling `is_abox_probe_concept`):
/// verifies that acyclic NF1, general EL completion, `IncrementalElClassifier`,
/// and `KM_ELC_CERT=2` repair certification all retain and check
/// `__km_abox_probe_*` concepts.
#[test]
fn round2_mutant_m2_elcomplete_retains_and_certifies_abox_probes() {
    use kobayashi_marust::elcomplete::{classify, IncrementalElClassifier};
    use kobayashi_marust::json_io::{JAtom, JClause, JTerm};
    use std::io::Write;
    use std::process::Stdio;

    let c = |name: &str| JAtom::Concept {
        concept: name.to_string(),
        term: JTerm::Var { name: "x".to_string() },
    };

    // 1. Acyclic NF1 where `__km_abox_probe_0` has no non-top superclasses:
    //    must still emit a subject row for `__km_abox_probe_0`.
    let acyclic = vec![JClause {
        body: vec![c("A")],
        head: vec![c("__km_abox_probe_0")],
    }];
    let res_acyclic = classify(acyclic.clone()).expect("acyclic EL classify");
    assert!(
        res_acyclic.subsumptions.contains_key("__km_abox_probe_0"),
        "acyclic NF1 dropped empty __km_abox_probe_0 row: {:?}",
        res_acyclic.subsumptions
    );

    // 2. General (cyclic) EL completion where `__km_abox_probe_0` has no
    //    non-top superclasses: must still emit a subject row.
    let cyclic = vec![
        JClause { body: vec![c("A")], head: vec![c("B")] },
        JClause { body: vec![c("B")], head: vec![c("A")] },
        JClause { body: vec![c("A")], head: vec![c("__km_abox_probe_0")] },
    ];
    let res_cyclic = classify(cyclic).expect("cyclic EL classify");
    assert!(
        res_cyclic.subsumptions.contains_key("__km_abox_probe_0"),
        "general EL completion dropped empty __km_abox_probe_0 row: {:?}",
        res_cyclic.subsumptions
    );

    // 3. `IncrementalElClassifier` must keep empty `__km_abox_probe_0` row.
    let inc = IncrementalElClassifier::new(acyclic).expect("incremental EL init");
    let res_inc = inc.result();
    assert!(
        res_inc.subsumptions.contains_key("__km_abox_probe_0"),
        "IncrementalElClassifier dropped empty __km_abox_probe_0 row: {:?}",
        res_inc.subsumptions
    );

    // 4. `km elc` under `KM_ELC_CERT=2` (repair certification): a disjunctive
    //    clash on `__km_abox_probe_0` (`P <= A & B`, `A <= C | D`, `B & C <= bot`,
    //    `B & D <= bot`) must NOT certify `__km_abox_probe_0` as satisfiable.
    let repair_input = serde_json::json!({
        "clauses": [
            {"body": [{"kind": "concept", "concept": "__km_abox_probe_0", "term": {"kind": "var", "name": "x"}}],
             "head": [{"kind": "concept", "concept": "A", "term": {"kind": "var", "name": "x"}}]},
            {"body": [{"kind": "concept", "concept": "__km_abox_probe_0", "term": {"kind": "var", "name": "x"}}],
             "head": [{"kind": "concept", "concept": "B", "term": {"kind": "var", "name": "x"}}]},
            {"body": [{"kind": "concept", "concept": "A", "term": {"kind": "var", "name": "x"}}],
             "head": [
                 {"kind": "concept", "concept": "C", "term": {"kind": "var", "name": "x"}},
                 {"kind": "concept", "concept": "D", "term": {"kind": "var", "name": "x"}}
             ]},
            {"body": [
                 {"kind": "concept", "concept": "B", "term": {"kind": "var", "name": "x"}},
                 {"kind": "concept", "concept": "C", "term": {"kind": "var", "name": "x"}}
             ], "head": []},
            {"body": [
                 {"kind": "concept", "concept": "B", "term": {"kind": "var", "name": "x"}},
                 {"kind": "concept", "concept": "D", "term": {"kind": "var", "name": "x"}}
             ], "head": []}
        ]
    });
    let mut cmd = Command::new(km_bin());
    for (k, _) in std::env::vars() {
        if k.starts_with("KM_") && k != "KM_A40_TEST_BIN" {
            cmd.env_remove(k);
        }
    }
    cmd.env("KM_ELC_CERT", "2")
        .arg("elc")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let mut child = cmd.spawn().expect("spawn km elc");
    child
        .stdin
        .as_mut()
        .unwrap()
        .write_all(repair_input.to_string().as_bytes())
        .expect("write elc input");
    let out = child.wait_with_output().expect("wait km elc");
    let code = out.status.code().unwrap_or(-1);
    assert!(
        code == 3 || code == 4,
        "repair_certify must decline (3) or report unresolved (4) on disjunctive probe clash, got rc={code} stdout={} stderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

/// Kills mutation M3 (`src/orchestrate/mod.rs`: deleting the probe coverage
/// guard): forces `cb_stack` to invoke a stub `KM_ENGINE` worker that covers
/// every declared class while omitting `__km_abox_probe_0`, and asserts that
/// `km classify` fails closed (exit 3) without leaking the internal probe name.
#[cfg(unix)]
#[test]
fn round2_mutant_m3_probe_coverage_guard_fails_closed_on_omitted_probe() {
    use std::os::unix::fs::PermissionsExt;

    let stub_path = std::env::temp_dir().join(format!(
        "km-review-a40-m3-stub-{}-{}.sh",
        std::process::id(),
        NEXT_ID.fetch_add(1, Ordering::Relaxed)
    ));
    let stub = "#!/bin/sh\n\
                cat >/dev/null\n\
                printf '{\"subsumptions\":{\"A\":[\"B\"],\"B\":[],\"C\":[],\"E\":[],\"F\":[]},\"inconsistent\":false,\"dropped\":0}\\n'\n";
    std::fs::write(&stub_path, stub).expect("write stub engine");
    std::fs::set_permissions(&stub_path, std::fs::Permissions::from_mode(0o755))
        .expect("chmod stub engine");

    let src = format!(
        "{PFX}Ontology(<http://example.org/a40reg/m3>\n\
         Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C)) \
         Declaration(Class(:E)) Declaration(Class(:F))\n\
         Declaration(ObjectProperty(:p)) Declaration(ObjectProperty(:q)) Declaration(ObjectProperty(:r))\n\
         Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))\n\
         InverseObjectProperties(:p :q)\n\
         SubObjectPropertyOf(:p :r)\n\
         SubClassOf(:A :B)\n\
         SubClassOf(:B ObjectSomeValuesFrom(:p :E))\n\
         SubClassOf(ObjectSomeValuesFrom(:q :E) :F)\n\
         DisjointClasses(:A :C)\n\
         ClassAssertion(:A :a)\n\
         ClassAssertion(:C :a)\n\
         ObjectPropertyAssertion(:r :a :b)\n\
         DifferentIndividuals(:a :b)\n\
         )\n"
    );
    let stub_str = stub_path.to_string_lossy().into_owned();
    let out = run_km(
        &src,
        &[],
        &[
            ("KM_ENGINE", &stub_str),
            ("KM_TAB_BIN", "/bin/false"),
            ("KM_NO_INPROC_ENGINE", "1"),
            ("KM_NO_INPROC_HT", "1"),
        ],
    );
    let _ = std::fs::remove_file(&stub_path);
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(
        out.status.code(),
        Some(3),
        "omitted probe must fail closed with exit 3, got {:?}: stdout={stdout} stderr={stderr}",
        out.status.code()
    );
    assert!(
        stderr.contains("inert-role ABox probe guard"),
        "expected probe coverage guard diagnostic: {stderr}"
    );
    assert!(
        !stdout.contains("__km_abox_probe_") && !stderr.contains("__km_abox_probe_"),
        "probe coverage guard must never leak internal probe name: stdout={stdout} stderr={stderr}"
    );
}

/// Kills mutation M6b (`src/bin/km.rs`: replacing `request_missing_declarations`
/// with `request_full_repair` on extended modes): `closed_enumerations` is a
/// step-6b class-taxonomy-only rewrite that breaks individual equality (`same`)
/// and distinctness (`different`) when accidentally enabled on extended modes.
#[test]
fn round2_mutant_m6b_extended_modes_never_run_closed_enumerations_step_6b() {
    // 1. Singleton closed enumeration forces `:a == :b` (`same`), which
    //    `closed_enumerations::encode` would destroy by turning `ObjectOneOf(:a)`
    //    into `ClassAssertion(:X :a)`.
    let src_same = format!(
        "{PFX}Ontology(<http://example.org/a40reg/m6b_same>\n\
         EquivalentClasses(:X ObjectOneOf(:a))\n\
         ClassAssertion(:X :b)\n\
         )\n"
    );
    let r = classify_json(&src_same, &["--lenient", "--realize", "--iris", "full"], &[]);
    assert_eq!(r["consistent"], true, "{r}");
    let same = r["same"].as_array().expect("same array");
    assert!(
        same.contains(&serde_json::json!([
            "http://example.org/a40reg#a",
            "http://example.org/a40reg#b"
        ])),
        "step-6b closed_enumerations must not run on --lenient --realize: {r}"
    );

    // 2. Closed enumeration with `DifferentIndividuals(:a :b)`:
    //    `closed_enumerations::encode` strips `DifferentIndividuals` when no
    //    other nominal remains, which would destroy `--lenient --different`.
    let src_diff = format!(
        "{PFX}Ontology(<http://example.org/a40reg/m6b_diff>\n\
         EquivalentClasses(:X ObjectOneOf(:a :b))\n\
         DifferentIndividuals(:a :b)\n\
         )\n"
    );
    let d = classify_json(&src_diff, &["--lenient", "--different", "--iris", "full"], &[]);
    assert_eq!(d["consistent"], true, "{d}");
    let diff = d["different"].as_array().expect("different array");
    assert!(
        diff.contains(&serde_json::json!([
            "http://example.org/a40reg#a",
            "http://example.org/a40reg#b"
        ])),
        "step-6b closed_enumerations must not strip DifferentIndividuals on --lenient --different: {d}"
    );
}
