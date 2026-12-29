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

/// Assertions `a : ∃r.C` were left out of the reasoning although `r` has a
/// domain or range, and the inconsistent ontology was called consistent.
#[test]
fn an_asserted_existential_meets_the_domain_and_range_of_its_property() {
    let source = |axioms: &str| {
        format!(
            "{PFX}Ontology(<http://example.org/a40reg/witness>\n\
             Declaration(Class(:B)) Declaration(Class(:C)) Declaration(Class(:D)) \
             Declaration(Class(:X)) Declaration(ObjectProperty(:r)) \
             Declaration(ObjectProperty(:s)) Declaration(NamedIndividual(:a))\n{axioms}\n)\n"
        )
    };
    let disjoint = "SubClassOf(:C ObjectComplementOf(:D))";
    for (axioms, consistent) in [
        (format!("{disjoint} ObjectPropertyRange(:r :D) ClassAssertion(ObjectSomeValuesFrom(:r :C) :a)"), false),
        (format!("{disjoint} ObjectPropertyRange(:s :D) ClassAssertion(ObjectSomeValuesFrom(:r :C) :a)"), true),
        (
            "SubClassOf(:X ObjectIntersectionOf(ObjectSomeValuesFrom(:s :D) :B ObjectComplementOf(:C)))\n\
             ObjectPropertyDomain(:r :C) ObjectPropertyDomain(:r :X)\n\
             ClassAssertion(ObjectSomeValuesFrom(:r :C) :a)"
                .to_string(),
            false,
        ),
        (
            format!(
                "{disjoint} SubObjectPropertyOf(ObjectPropertyChain(:r :s) :r) \
                 ObjectPropertyRange(:r :D) SubClassOf(owl:Thing ObjectSomeValuesFrom(:s :C)) \
                 ClassAssertion(ObjectSomeValuesFrom(:r :B) :a)"
            ),
            false,
        ),
    ] {
        let answer = classify_json(&source(&axioms), &["--iris", "full"], &[]);
        assert_eq!(answer["consistent"], consistent, "{axioms}: {answer}");
    }
}

/// A run restricted to some subjects must find the inconsistency of an asserted
/// class outside the request, also without inert-role probes. The edit session
/// answered "consistent" after such an assertion was added.
#[test]
fn a_restricted_run_finds_an_unsatisfiable_asserted_class() {
    use std::io::Write;
    use std::process::Stdio;

    let source = |axioms: &str| {
        format!(
            "{PFX}Ontology(<http://example.org/a40reg/asserted>\n\
             Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C)) \
             Declaration(Class(:D)) Declaration(Class(:Z)) Declaration(ObjectProperty(:r)) \
             Declaration(NamedIndividual(:b))\n{axioms}\n)\n"
        )
    };
    let base = "SubClassOf(:Z ObjectUnionOf(ObjectHasSelf(:r) \
                ObjectAllValuesFrom(ObjectInverseOf(:r) :A)))\nSubClassOf(:A owl:Nothing)";
    let named = format!("{base}\nClassAssertion(:A :b)");
    let anonymous = "SubClassOf(:A ObjectComplementOf(:D))\n\
                     SubClassOf(:D ObjectUnionOf(:D :B))\nSubClassOf(:C owl:Nothing)\n\
                     SubClassOf(owl:Thing :D)\n\
                     SubClassOf(:C ObjectComplementOf(ObjectIntersectionOf(:B :Z)))\n\
                     SubClassOf(:Z owl:Nothing)\n\
                     ClassAssertion(ObjectSomeValuesFrom(:r :Z) :b)";
    for (axioms, consistent) in [(base, true), (&named, false), (anonymous, false)] {
        for (key, payload) in [
            ("KM_PUBLIC_SUBJECT_IRIS_FILE", "[]"),
            ("KM_PUBLIC_SUBJECT_IRIS_FILE", r#"["http://example.org/a40reg#Z"]"#),
            ("KM_BRIDGE_PUBLIC_SUBJECT_FILE", "[]"),
            ("KM_BRIDGE_PUBLIC_SUBJECT_FILE", r#"["D"]"#),
        ] {
            let path = std::env::temp_dir().join(format!(
                "km-review-a40-asserted-{}-{}.json",
                std::process::id(),
                NEXT_ID.fetch_add(1, Ordering::Relaxed)
            ));
            std::fs::write(&path, payload).expect("write subject file");
            let answer = classify_json(
                &source(axioms),
                &["--iris", "full"],
                &[(key, &path.to_string_lossy())],
            );
            let _ = std::fs::remove_file(&path);
            assert_eq!(answer["consistent"], consistent, "{key}={payload} {axioms}: {answer}");
        }
    }

    let script = format!(
        "{}\n{}\n",
        serde_json::json!({"op": "init", "functional_syntax": source(base)}),
        serde_json::json!({"op": "replace", "functional_syntax": source(&named)}),
    );
    let mut command = Command::new(km_bin());
    for (key, _) in std::env::vars() {
        if key.starts_with("KM_") && key != "KM_A40_TEST_BIN" {
            command.env_remove(key);
        }
    }
    let mut child = command
        .args(["incremental-source", "--iris", "full"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .expect("spawn km incremental-source");
    child.stdin.take().unwrap().write_all(script.as_bytes()).expect("write script");
    let output = child.wait_with_output().expect("wait incremental-source");
    let answers: Vec<serde_json::Value> = String::from_utf8_lossy(&output.stdout)
        .lines()
        .map(|line| serde_json::from_str(line).expect("valid JSONL response"))
        .collect();
    assert_eq!(answers.len(), 2, "{answers:?}");
    assert_eq!(answers[0]["result"]["consistent"], true, "{}", answers[0]);
    assert_eq!(answers[1]["result"]["consistent"], false, "{}", answers[1]);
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

/// Round-3 MINOR-1 (kills mutant M8 in `reasoner.rs` lines 1352 and 1369):
/// direct `km ofn` (`KM_ROUTE=auto`) -> `km engine` must retain
/// `__km_abox_probe_*` concepts under `KM_QUERIES`, `KM_QUERIES_FILE`, and
/// `KM_QUERY_EXCLUDE_FILE`, detecting ABox inconsistency in every case.
#[test]
fn round3_mutant_m8_km_queries_and_queries_file_retain_abox_probes() {
    use std::io::Write;
    use std::process::Stdio;

    let src = format!(
        "{PFX}Ontology(<http://example.org/a40reg/m8>\n\
         Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C)) \
         Declaration(Class(:D)) Declaration(Class(:E))\n\
         Declaration(ObjectProperty(:p)) Declaration(ObjectProperty(:q)) Declaration(ObjectProperty(:r))\n\
         Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))\n\
         SubObjectPropertyOf(:p :r)\n\
         InverseObjectProperties(:p :q)\n\
         SubClassOf(:A ObjectSomeValuesFrom(:p :B))\n\
         SubClassOf(:B ObjectAllValuesFrom(:q :C))\n\
         DisjointClasses(:C :D)\n\
         SubClassOf(:E :A)\n\
         ClassAssertion(:A :a)\n\
         ClassAssertion(:D :a)\n\
         ObjectPropertyAssertion(:r :a :b)\n\
         )\n"
    );
    let uid = format!(
        "{}-{}",
        std::process::id(),
        NEXT_ID.fetch_add(1, Ordering::Relaxed)
    );
    let ofn_path = std::env::temp_dir().join(format!("km-review-a40-m8-{uid}.ofn"));
    let meta_path = std::env::temp_dir().join(format!("km-review-a40-m8-{uid}.meta.json"));
    let qfile_path = std::env::temp_dir().join(format!("km-review-a40-m8-{uid}.qfile.txt"));
    let excl_path = std::env::temp_dir().join(format!("km-review-a40-m8-{uid}.excl.txt"));
    std::fs::write(&ofn_path, &src).expect("write m8 ofn");

    let mut ofn_cmd = Command::new(km_bin());
    for (k, _) in std::env::vars() {
        if k.starts_with("KM_") && k != "KM_A40_TEST_BIN" {
            ofn_cmd.env_remove(k);
        }
    }
    let ofn_out = ofn_cmd
        .env("KM_ROUTE", "auto")
        .env("KM_THREADS", "1")
        .arg("ofn")
        .arg(&ofn_path)
        .arg("--meta")
        .arg(&meta_path)
        .output()
        .expect("run km ofn");
    assert!(
        ofn_out.status.success(),
        "km ofn failed: {}",
        String::from_utf8_lossy(&ofn_out.stderr)
    );
    let meta_json: serde_json::Value =
        serde_json::from_slice(&std::fs::read(&meta_path).expect("read meta")).expect("meta json");
    let probes: Vec<String> = meta_json["asserted_classes"]
        .as_array()
        .expect("asserted_classes")
        .iter()
        .filter_map(|v| v.as_str())
        .filter(|s| s.starts_with("__km_abox_probe_"))
        .map(str::to_string)
        .collect();
    assert!(!probes.is_empty(), "expected inert-role probes in meta: {meta_json}");

    std::fs::write(&qfile_path, "E\n").expect("write qfile");
    std::fs::write(&excl_path, format!("{}\nA\nB\nC\nD\n", probes.join("\n")))
        .expect("write excl");

    let qfile_str = qfile_path.to_string_lossy().into_owned();
    let excl_str = excl_path.to_string_lossy().into_owned();
    let arms: &[(&str, &[(&str, &str)])] = &[
        ("km_queries", &[("KM_QUERIES", "E")]),
        ("km_queries_file", &[("KM_QUERIES_FILE", qfile_str.as_str())]),
        (
            "km_query_exclude_file",
            &[("KM_QUERY_EXCLUDE_FILE", excl_str.as_str())],
        ),
    ];
    for (label, extra) in arms {
        let mut eng_cmd = Command::new(km_bin());
        for (k, _) in std::env::vars() {
            if k.starts_with("KM_") && k != "KM_A40_TEST_BIN" {
                eng_cmd.env_remove(k);
            }
        }
        eng_cmd
            .env("KM_THREADS", "1")
            .arg("engine")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        for (k, v) in *extra {
            eng_cmd.env(k, v);
        }
        let mut child = eng_cmd.spawn().expect("spawn km engine");
        child
            .stdin
            .as_mut()
            .unwrap()
            .write_all(&ofn_out.stdout)
            .expect("write clauses to km engine");
        let out = child.wait_with_output().expect("wait km engine");
        assert!(
            out.status.success(),
            "{label}: km engine failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let v: serde_json::Value =
            serde_json::from_slice(&out.stdout).expect("valid km engine JSON");
        let subs = v["subsumptions"].as_object().expect("subsumptions map");
        let probe_unsat = probes.iter().any(|p| {
            subs.get(p)
                .and_then(|arr| arr.as_array())
                .is_some_and(|arr| {
                    arr.iter().any(|s| {
                        matches!(
                            s.as_str(),
                            Some("owl:Nothing" | "Nothing" | "⊥" | "http://www.w3.org/2002/07/owl#Nothing")
                        )
                    })
                })
        });
        assert!(
            v["inconsistent"] == true || probe_unsat,
            "{label}: km engine dropped or missed unsatisfiable probe {probes:?}: {v}"
        );
    }

    let _ = std::fs::remove_file(&ofn_path);
    let _ = std::fs::remove_file(&meta_path);
    let _ = std::fs::remove_file(&qfile_path);
    let _ = std::fs::remove_file(&excl_path);
}

/// Round-3 MINOR-2 (kills mutant M9 in `source_incremental.rs:1875-1879`):
/// `km incremental-source` under `KM_SOURCE_SESSION=legacy` on a Horn+inverse
/// inert-role ABox probe ontology must report `consistent: false` via
/// `map_incremental_result` without leaking any internal probe name.
#[test]
fn round3_mutant_m9_legacy_incremental_session_detects_probe_clash() {
    use std::io::Write;
    use std::process::Stdio;

    let rev1 = format!(
        "{PFX}Ontology(<http://example.org/a40reg/m9>\n\
         Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C)) \
         Declaration(Class(:D)) Declaration(Class(:E))\n\
         Declaration(ObjectProperty(:p)) Declaration(ObjectProperty(:q)) Declaration(ObjectProperty(:r))\n\
         Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))\n\
         SubObjectPropertyOf(:p :r)\n\
         InverseObjectProperties(:p :q)\n\
         SubClassOf(:A ObjectSomeValuesFrom(:p :B))\n\
         SubClassOf(:B ObjectAllValuesFrom(:q :C))\n\
         DisjointClasses(:C :D)\n\
         SubClassOf(:E :A)\n\
         ClassAssertion(:A :a)\n\
         ObjectPropertyAssertion(:r :a :b)\n\
         )\n"
    );
    let rev2 = rev1.replace(
        "ClassAssertion(:A :a)\n",
        "ClassAssertion(:A :a)\nClassAssertion(:D :a)\n",
    );
    let script = format!(
        "{}\n{}\n",
        serde_json::json!({"op": "init", "functional_syntax": rev1}),
        serde_json::json!({"op": "replace", "functional_syntax": rev2}),
    );
    let mut cmd = Command::new(km_bin());
    for (k, _) in std::env::vars() {
        if k.starts_with("KM_") && k != "KM_A40_TEST_BIN" {
            cmd.env_remove(k);
        }
    }
    let mut child = cmd
        .env("KM_THREADS", "1")
        .env("KM_SOURCE_SESSION", "legacy")
        .args(["incremental-source", "--iris", "full"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn legacy km incremental-source");
    child
        .stdin
        .as_mut()
        .unwrap()
        .write_all(script.as_bytes())
        .expect("write legacy script");
    let out = child.wait_with_output().expect("wait legacy incremental-source");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "rc={:?} stderr={stderr}", out.status.code());
    assert!(
        !stdout.contains("__km_abox_probe_") && !stderr.contains("__km_abox_probe_"),
        "probe name leaked in legacy incremental-source: stdout={stdout} stderr={stderr}"
    );
    let responses: Vec<serde_json::Value> = stdout
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).expect("valid JSONL response"))
        .collect();
    assert_eq!(responses.len(), 2, "{responses:?}");
    assert_eq!(responses[0]["status"], "ok", "{responses:?}");
    assert_eq!(responses[0]["result"]["consistent"], true, "{responses:?}");
    assert_eq!(responses[1]["status"], "ok", "{responses:?}");
    assert_eq!(
        responses[1]["result"]["consistent"], false,
        "legacy incremental-source missed inert-role ABox probe clash: {responses:?}"
    );
}

/// Round-3 BLOCKER-1, OLDER-1, and fast-path unsoundness on unproved model merges:
/// 1. `Reflexive(inv r)` + `InverseFunctional(inv s)` + `Disjoint(D, E)` + `s(a, b), s(a, d)`:
///    standalone `--values` must include `r(b, d)` and `r(d, b)` (7 values total).
/// 2. Plain twin `Reflexive(r)` + `Functional(s)`: same exact 7 values.
/// 3. `Functional(inv s)` + `Reflexive(inv r)` + `s(b, a), s(d, a)`: same exact 7 values.
/// 4. Non-entailed `ObjectMaxCardinality(2 :s)` merge in `M_0`: standalone `--values` and
///    `--realize --values` must NOT emit unentailed `q(b3, c)` or `p(b3, b3)` (5 values only).
#[test]
fn round3_blocker1_older1_and_unsound_max2_values() {
    let blocker1 = format!(
        "{PFX}Ontology(<http://example.org/a40reg/r3_blocker1>\n\
         Declaration(Class(:D)) Declaration(Class(:E))\n\
         Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s))\n\
         Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b)) Declaration(NamedIndividual(:d))\n\
         ReflexiveObjectProperty(ObjectInverseOf(:r))\n\
         InverseFunctionalObjectProperty(ObjectInverseOf(:s))\n\
         DisjointClasses(:D :E)\n\
         ObjectPropertyAssertion(:s :a :b)\n\
         ObjectPropertyAssertion(:s :a :d)\n\
         )\n"
    );
    let older1 = blocker1
        .replace(
            "ReflexiveObjectProperty(ObjectInverseOf(:r))",
            "ReflexiveObjectProperty(:r)",
        )
        .replace(
            "InverseFunctionalObjectProperty(ObjectInverseOf(:s))",
            "FunctionalObjectProperty(:s)",
        );
    let inv_func_merge = format!(
        "{PFX}Ontology(<http://example.org/a40reg/r3_invfunc>\n\
         Declaration(Class(:D)) Declaration(Class(:E))\n\
         Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s))\n\
         Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b)) Declaration(NamedIndividual(:d))\n\
         ReflexiveObjectProperty(ObjectInverseOf(:r))\n\
         FunctionalObjectProperty(ObjectInverseOf(:s))\n\
         DisjointClasses(:D :E)\n\
         ObjectPropertyAssertion(:s :b :a)\n\
         ObjectPropertyAssertion(:s :d :a)\n\
         )\n"
    );

    let ns = "http://example.org/a40reg#";
    let expected_fwd: std::collections::BTreeSet<[String; 3]> = [
        ("r", "a", "a"),
        ("r", "b", "b"),
        ("r", "b", "d"),
        ("r", "d", "b"),
        ("r", "d", "d"),
        ("s", "a", "b"),
        ("s", "a", "d"),
    ]
    .into_iter()
    .map(|(r, x, y)| [format!("{ns}{r}"), format!("{ns}{x}"), format!("{ns}{y}")])
    .collect();
    let expected_rev: std::collections::BTreeSet<[String; 3]> = [
        ("r", "a", "a"),
        ("r", "b", "b"),
        ("r", "b", "d"),
        ("r", "d", "b"),
        ("r", "d", "d"),
        ("s", "b", "a"),
        ("s", "d", "a"),
    ]
    .into_iter()
    .map(|(r, x, y)| [format!("{ns}{r}"), format!("{ns}{x}"), format!("{ns}{y}")])
    .collect();

    for (label, src, expected) in [
        ("blocker1_inv", &blocker1, &expected_fwd),
        ("older1_plain", &older1, &expected_fwd),
        ("inv_func_merge", &inv_func_merge, &expected_rev),
    ] {
        for args in [
            &["--values", "--iris", "full"][..],
            &["--realize", "--values", "--iris", "full"][..],
            &["--values", "--different", "--iris", "full"][..],
        ] {
            let v = classify_json(src, args, &[]);
            assert_eq!(v["consistent"], true, "{label} {args:?}: {v}");
            let got: std::collections::BTreeSet<[String; 3]> = v["values"]
                .as_array()
                .expect("values array")
                .iter()
                .map(|row| {
                    let a = row.as_array().unwrap();
                    [
                        a[0].as_str().unwrap().to_string(),
                        a[1].as_str().unwrap().to_string(),
                        a[2].as_str().unwrap().to_string(),
                    ]
                })
                .collect();
            assert_eq!(&got, expected, "{label} {args:?} values mismatch");
            if args.contains(&"--different") {
                assert_eq!(v["different"], serde_json::json!([]), "{label} {args:?}");
            }
        }
    }

    let max2 = format!(
        "{PFX}Ontology(<http://example.org/a40reg/r3_max2>\n\
         Declaration(Class(:D)) Declaration(Class(:E))\n\
         Declaration(ObjectProperty(:s)) Declaration(ObjectProperty(:p)) Declaration(ObjectProperty(:q))\n\
         Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b1)) \
         Declaration(NamedIndividual(:b2)) Declaration(NamedIndividual(:b3)) Declaration(NamedIndividual(:c))\n\
         SubClassOf(owl:Thing ObjectMaxCardinality(2 :s))\n\
         DisjointClasses(:D :E)\n\
         ObjectPropertyAssertion(:s :a :b1)\n\
         ObjectPropertyAssertion(:s :a :b2)\n\
         ObjectPropertyAssertion(:s :a :b3)\n\
         ObjectPropertyAssertion(:q :b1 :c)\n\
         ObjectPropertyAssertion(:p :b1 :b1)\n\
         )\n"
    );
    let expected_max2: std::collections::BTreeSet<[String; 3]> = [
        ("s", "a", "b1"),
        ("s", "a", "b2"),
        ("s", "a", "b3"),
        ("q", "b1", "c"),
        ("p", "b1", "b1"),
    ]
    .into_iter()
    .map(|(r, x, y)| [format!("{ns}{r}"), format!("{ns}{x}"), format!("{ns}{y}")])
    .collect();
    for args in [
        &["--values", "--iris", "full"][..],
        &["--realize", "--values", "--iris", "full"][..],
    ] {
        let v = classify_json(&max2, args, &[]);
        assert_eq!(v["consistent"], true, "max2 {args:?}: {v}");
        let got: std::collections::BTreeSet<[String; 3]> = v["values"]
            .as_array()
            .expect("values array")
            .iter()
            .map(|row| {
                let a = row.as_array().unwrap();
                [
                    a[0].as_str().unwrap().to_string(),
                    a[1].as_str().unwrap().to_string(),
                    a[2].as_str().unwrap().to_string(),
                ]
            })
            .collect();
        assert_eq!(
            got, expected_max2,
            "max2 {args:?} emitted unsound non-entailed values from model merge"
        );
    }
}

/// Round-3 OLDER-2 and full `abox_rows.rs` audit regressions:
/// 1. `A ⊓ B ⊑ ∃r.Self` + `Irreflexive(r)` + `A(a), B(b)`: `test_graph_merge` must derive `a ≠ b`.
/// 2. `Reflexive(r)` + `A ⊓ B ⊑ ∀r.⊥` + `A(a), B(b)`: reflexive-only individuals must derive `a ≠ b`.
/// 3. Memoization isolation (`special_ind`) on `DifferentIndividuals(:a_diff :w)` with `A ⊓ B ⊑ {w}`:
///    must neither falsely emit `v ≠ z_ok` nor drop `v ≠ z_diff`.
/// 4. `DisjointObjectProperties(:r ObjectInverseOf(:s))` proved directly in `model_plan` (`res_diff=0`).
/// 5. `ObjectPropertyDomain/Range(ObjectInverseOf(:r) :C)` + `C ⊑ ∃s.Self`.
#[test]
fn round3_older2_and_abox_rows_audit_regressions() {
    let ns = "http://example.org/a40reg#";
    let pair = |x: &str, y: &str| {
        let (a, b) = if x <= y { (x, y) } else { (y, x) };
        [format!("{ns}{a}"), format!("{ns}{b}")]
    };
    let get_diffs = |v: &serde_json::Value| -> std::collections::BTreeSet<[String; 2]> {
        v["different"]
            .as_array()
            .expect("different array")
            .iter()
            .map(|row| {
                let a = row.as_array().unwrap();
                let x = a[0].as_str().unwrap().to_string();
                let y = a[1].as_str().unwrap().to_string();
                if x <= y { [x, y] } else { [y, x] }
            })
            .collect()
    };

    // 1. Conjunctive ObjectHasSelf + IrreflexiveObjectProperty in --different
    let conj_self = format!(
        "{PFX}Ontology(<http://example.org/a40reg/r3_conj_self>\n\
         Declaration(Class(:A)) Declaration(Class(:B))\n\
         Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s))\n\
         Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b)) Declaration(NamedIndividual(:x))\n\
         SubClassOf(ObjectIntersectionOf(:A :B) ObjectHasSelf(:r))\n\
         IrreflexiveObjectProperty(:r)\n\
         ClassAssertion(:A :a) ClassAssertion(:B :b)\n\
         ObjectPropertyAssertion(:s :a :x)\n\
         )\n"
    );
    for args in [
        &["--different", "--iris", "full"][..],
        &["--realize", "--values", "--different", "--iris", "full"][..],
    ] {
        let v = classify_json(&conj_self, args, &[]);
        assert_eq!(get_diffs(&v), [pair("a", "b")].into_iter().collect(), "conj_self {args:?}");
    }

    // 2. Reflexive role + ∀r.⊥ on edgeless individuals
    let refl_pure = format!(
        "{PFX}Ontology(<http://example.org/a40reg/r3_refl_pure>\n\
         Declaration(Class(:A)) Declaration(Class(:B))\n\
         Declaration(ObjectProperty(:r))\n\
         Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))\n\
         ReflexiveObjectProperty(:r)\n\
         SubClassOf(ObjectIntersectionOf(:A :B) ObjectAllValuesFrom(:r owl:Nothing))\n\
         ClassAssertion(:A :a) ClassAssertion(:B :b)\n\
         )\n"
    );
    for args in [
        &["--different", "--iris", "full"][..],
        &["--realize", "--values", "--different", "--iris", "full"][..],
    ] {
        let v = classify_json(&refl_pure, args, &[]);
        assert_eq!(get_diffs(&v), [pair("a", "b")].into_iter().collect(), "refl_pure {args:?}");
    }

    // 3a. Memoization unsoundness guard (`a_diff` before `z_ok`)
    let memo_unsound = format!(
        "{PFX}Ontology(<http://example.org/a40reg/r3_memo_u>\n\
         Declaration(Class(:A)) Declaration(Class(:B))\n\
         Declaration(ObjectProperty(:r))\n\
         Declaration(NamedIndividual(:a_diff)) Declaration(NamedIndividual(:z_ok)) \
         Declaration(NamedIndividual(:v)) Declaration(NamedIndividual(:w)) Declaration(NamedIndividual(:k))\n\
         SubClassOf(ObjectIntersectionOf(:A :B) ObjectOneOf(:w))\n\
         ClassAssertion(:A :a_diff) ClassAssertion(:A :z_ok) ClassAssertion(:B :v)\n\
         ObjectPropertyAssertion(:r :v :k)\n\
         DifferentIndividuals(:a_diff :w)\n\
         )\n"
    );
    let vu = classify_json(&memo_unsound, &["--different", "--iris", "full"], &[]);
    assert_eq!(
        get_diffs(&vu),
        [pair("a_diff", "w"), pair("a_diff", "v")].into_iter().collect(),
        "memo_unsound must not leak DIFFERENT(v, z_ok)"
    );

    // 3b. Memoization incompleteness guard (`a_ok` before `z_diff`)
    let memo_incomp = format!(
        "{PFX}Ontology(<http://example.org/a40reg/r3_memo_i>\n\
         Declaration(Class(:A)) Declaration(Class(:B))\n\
         Declaration(ObjectProperty(:r))\n\
         Declaration(NamedIndividual(:a_ok)) Declaration(NamedIndividual(:z_diff)) \
         Declaration(NamedIndividual(:v)) Declaration(NamedIndividual(:w)) Declaration(NamedIndividual(:k))\n\
         SubClassOf(ObjectIntersectionOf(:A :B) ObjectOneOf(:w))\n\
         ClassAssertion(:A :a_ok) ClassAssertion(:A :z_diff) ClassAssertion(:B :v)\n\
         ObjectPropertyAssertion(:r :v :k)\n\
         DifferentIndividuals(:z_diff :w)\n\
         )\n"
    );
    let vi = classify_json(&memo_incomp, &["--different", "--iris", "full"], &[]);
    assert_eq!(
        get_diffs(&vi),
        [pair("z_diff", "w"), pair("z_diff", "v")].into_iter().collect(),
        "memo_incomp must not drop DIFFERENT(v, z_diff)"
    );

    // 4. OLDER-2: DisjointObjectProperties(:r ObjectInverseOf(:s)) proved in model_plan
    let disj_inv = format!(
        "{PFX}Ontology(<http://example.org/a40reg/r3_disj_inv>\n\
         Declaration(Class(:D)) Declaration(Class(:E))\n\
         Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s))\n\
         Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b)) Declaration(NamedIndividual(:c))\n\
         DisjointObjectProperties(:r ObjectInverseOf(:s))\n\
         DisjointClasses(:D :E)\n\
         ObjectPropertyAssertion(:r :a :b)\n\
         ObjectPropertyAssertion(:s :b :c)\n\
         )\n"
    );
    let out_disj = run_km(&disj_inv, &["--different", "--iris", "full"], &[("KM_TIMING", "1")]);
    assert!(out_disj.status.success());
    let stderr_disj = String::from_utf8_lossy(&out_disj.stderr);
    assert!(
        stderr_disj.contains("proved_diff=1, res_val=0, res_diff=0"),
        "DisjointObjectProperties(:r ObjectInverseOf(:s)) should prove diff directly in model_plan: {stderr_disj}"
    );
    let v_disj: serde_json::Value = serde_json::from_slice(&out_disj.stdout).unwrap();
    assert_eq!(get_diffs(&v_disj), [pair("a", "c")].into_iter().collect());

    // 5. OLDER-2: ObjectPropertyDomain / ObjectPropertyRange on ObjectInverseOf(:r)
    for (label, ax, expected_self) in [
        (
            "dom_inv",
            "ObjectPropertyDomain(ObjectInverseOf(:r) :C)",
            "b",
        ),
        (
            "ran_inv",
            "ObjectPropertyRange(ObjectInverseOf(:r) :C)",
            "a",
        ),
    ] {
        let src = format!(
            "{PFX}Ontology(<http://example.org/a40reg/r3_{label}>\n\
             Declaration(Class(:C))\n\
             Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s))\n\
             Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))\n\
             {ax}\n\
             SubClassOf(:C ObjectHasSelf(:s))\n\
             ObjectPropertyAssertion(:r :a :b)\n\
             )\n"
        );
        let v = classify_json(&src, &["--values", "--iris", "full"], &[]);
        let got: std::collections::BTreeSet<[String; 3]> = v["values"]
            .as_array()
            .unwrap()
            .iter()
            .map(|row| {
                let a = row.as_array().unwrap();
                [
                    a[0].as_str().unwrap().to_string(),
                    a[1].as_str().unwrap().to_string(),
                    a[2].as_str().unwrap().to_string(),
                ]
            })
            .collect();
        let expected: std::collections::BTreeSet<[String; 3]> = [
            [format!("{ns}r"), format!("{ns}a"), format!("{ns}b")],
            [
                format!("{ns}s"),
                format!("{ns}{expected_self}"),
                format!("{ns}{expected_self}"),
            ],
        ]
        .into_iter()
        .collect();
        assert_eq!(got, expected, "{label} values mismatch");
    }
}

/// Round-4 regressions (a49 review): BLOCKER-1, MINOR-1, MINOR-2, OLDER-1, OLDER-2, OLDER-3,
/// plus end-to-end mutant-kill checks (M02, M07, M08).
#[test]
fn round4_blocker1_minor1_2_older1_2_3_regressions() {
    let ns = "http://example.org/a40reg#";
    let pair = |a: &str, b: &str| {
        let fa = format!("{ns}{a}");
        let fb = format!("{ns}{b}");
        if fa < fb { [fa, fb] } else { [fb, fa] }
    };
    let get_diffs = |v: &serde_json::Value| -> std::collections::BTreeSet<[String; 2]> {
        v["different"]
            .as_array()
            .unwrap()
            .iter()
            .map(|row| {
                let a = row.as_array().unwrap();
                [a[0].as_str().unwrap().to_string(), a[1].as_str().unwrap().to_string()]
            })
            .collect()
    };
    let get_vals = |v: &serde_json::Value| -> std::collections::BTreeSet<[String; 3]> {
        v["values"]
            .as_array()
            .unwrap()
            .iter()
            .map(|row| {
                let a = row.as_array().unwrap();
                [
                    a[0].as_str().unwrap().to_string(),
                    a[1].as_str().unwrap().to_string(),
                    a[2].as_str().unwrap().to_string(),
                ]
            })
            .collect()
    };

    // 1. BLOCKER-1: tautological `SubObjectPropertyOf(:r owl:topObjectProperty)` MUST keep `model_plan ok`,
    // while non-tautological `SubObjectPropertyOf(owl:topObjectProperty :r)` MUST emit all pairs.
    let taut_top = format!(
        "{PFX}Ontology(<http://example.org/a40reg/r4_taut_top>\n\
         Declaration(Class(:D)) Declaration(Class(:E)) DisjointClasses(:D :E)\n\
         Declaration(ObjectProperty(:r))\n\
         Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b)) Declaration(NamedIndividual(:bare))\n\
         SubObjectPropertyOf(:r owl:topObjectProperty)\n\
         ObjectPropertyAssertion(:r :a :b)\n)"
    );
    let out_taut = run_km(&taut_top, &["--values", "--iris", "full"], &[("KM_TIMING", "1")]);
    assert!(out_taut.status.success());
    let err_taut = String::from_utf8_lossy(&out_taut.stderr);
    assert!(
        err_taut.contains("model_plan ok"),
        "BLOCKER-1: tautological SubObjectPropertyOf(:r owl:topObjectProperty) must keep model_plan: {err_taut}"
    );
    let v_taut: serde_json::Value = serde_json::from_slice(&out_taut.stdout).unwrap();
    assert_eq!(
        get_vals(&v_taut),
        [[format!("{ns}r"), format!("{ns}a"), format!("{ns}b")]]
            .into_iter()
            .collect()
    );

    let nontaut_top = format!(
        "{PFX}Prefix(u:=<http://www.w3.org/2002/07/owl#>)\n\
         Ontology(<http://example.org/a40reg/r4_nontaut_top>\n\
         Declaration(Class(:D)) Declaration(Class(:E)) DisjointClasses(:D :E)\n\
         Declaration(ObjectProperty(:r))\n\
         Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:bare))\n\
         SubObjectPropertyOf(u:topObjectProperty :r)\n\
         ClassAssertion(:D :a)\n)"
    );
    let v_nt = classify_json(&nontaut_top, &["--values", "--iris", "full"], &[]);
    assert_eq!(
        get_vals(&v_nt),
        [
            [format!("{ns}r"), format!("{ns}a"), format!("{ns}a")],
            [format!("{ns}r"), format!("{ns}a"), format!("{ns}bare")],
            [format!("{ns}r"), format!("{ns}bare"), format!("{ns}a")],
            [format!("{ns}r"), format!("{ns}bare"), format!("{ns}bare")],
        ]
        .into_iter()
        .collect(),
        "non-tautological SubObjectPropertyOf(u:topObjectProperty :r) must relate all individuals"
    );

    // 2. MINOR-1: star-diff graph with FunctionalObjectProperty preserves graph_sig deduplication.
    let mut star_body = String::from(
        "Declaration(Class(:Scheme)) Declaration(Class(:Concept)) DisjointClasses(:Scheme :Concept)\n\
         Declaration(ObjectProperty(:inScheme)) Declaration(ObjectProperty(:funcP))\n\
         FunctionalObjectProperty(:funcP)\n\
         Declaration(NamedIndividual(:hub)) ClassAssertion(:Scheme :hub)\n",
    );
    for i in 0..12 {
        star_body.push_str(&format!(
            "Declaration(NamedIndividual(:c{i})) ClassAssertion(:Concept :c{i}) ObjectPropertyAssertion(:inScheme :c{i} :hub)\n"
        ));
    }
    let star_src = format!("{PFX}Ontology(<http://example.org/a40reg/r4_minor1_star>\n{star_body})");
    let out_star = run_km(&star_src, &["--different", "--iris", "full"], &[("KM_TIMING", "1")]);
    assert!(out_star.status.success());
    let err_star = String::from_utf8_lossy(&out_star.stderr);
    assert!(
        err_star.contains("graph_sig=13/2"),
        "MINOR-1: 12 identical Concept nodes differing only from :hub must collapse to 2 graph_sigs: {err_star}"
    );
    let v_star: serde_json::Value = serde_json::from_slice(&out_star.stdout).unwrap();
    assert_eq!(get_diffs(&v_star).len(), 12);

    // 3. MINOR-2: bare punned Class+NamedIndividual occurring only in SubClassOf keeps model_plan on --different.
    let pun_src = format!(
        "{PFX}Ontology(<http://example.org/a40reg/r4_minor2_pun>\n\
         Declaration(Class(:Radar)) Declaration(Class(:Sensor)) Declaration(Class(:Other)) DisjointClasses(:Sensor :Other)\n\
         Declaration(NamedIndividual(:Radar)) Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))\n\
         SubClassOf(:Radar :Sensor)\n\
         ClassAssertion(:Sensor :a) ClassAssertion(:Other :b)\n)"
    );
    let out_pun = run_km(&pun_src, &["--different", "--iris", "full"], &[("KM_TIMING", "1")]);
    assert!(out_pun.status.success());
    let err_pun = String::from_utf8_lossy(&out_pun.stderr);
    assert!(
        err_pun.contains("model_plan ok"),
        "MINOR-2: punned Class+NamedIndividual in SubClassOf must keep model_plan: {err_pun}"
    );
    let v_pun: serde_json::Value = serde_json::from_slice(&out_pun.stdout).unwrap();
    assert_eq!(get_diffs(&v_pun), [pair("a", "b")].into_iter().collect());

    // 4. OLDER-1: qualified DataMaxCardinality(1 :p xsd:integer) and DataExactCardinality(1 :p xsd:integer)
    // must NOT make distinct xsd:string values entail DIFFERENT, while distinct xsd:integer values MUST.
    for kw in ["DataMaxCardinality", "DataExactCardinality"] {
        let str_src = format!(
            "{PFX}Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n\
             Ontology(<http://example.org/a40reg/r4_older1_{kw}_str>\n\
             Declaration(Class(:D)) Declaration(Class(:E)) DisjointClasses(:D :E)\n\
             Declaration(DataProperty(:p))\n\
             Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))\n\
             SubClassOf(owl:Thing {kw}(1 :p xsd:integer))\n\
             DataPropertyAssertion(:p :a \"foo\"^^xsd:string)\n\
             DataPropertyAssertion(:p :b \"bar\"^^xsd:string)\n)"
        );
        let v_str = classify_json(&str_src, &["--different", "--iris", "full"], &[]);
        assert!(
            get_diffs(&v_str).is_empty(),
            "OLDER-1: {kw}(1 :p xsd:integer) must NOT entail DIFFERENT for string values: {v_str}"
        );

        let int_src = format!(
            "{PFX}Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n\
             Ontology(<http://example.org/a40reg/r4_older1_{kw}_int>\n\
             Declaration(Class(:D)) Declaration(Class(:E)) DisjointClasses(:D :E)\n\
             Declaration(DataProperty(:p))\n\
             Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))\n\
             SubClassOf(owl:Thing {kw}(1 :p xsd:integer))\n\
             DataPropertyAssertion(:p :a \"1\"^^xsd:integer)\n\
             DataPropertyAssertion(:p :b \"2\"^^xsd:integer)\n)"
        );
        let v_int = classify_json(&int_src, &["--different", "--iris", "full"], &[]);
        assert_eq!(
            get_diffs(&v_int),
            [pair("a", "b")].into_iter().collect(),
            "OLDER-1: {kw}(1 :p xsd:integer) MUST entail DIFFERENT for distinct integer values"
        );
    }

    // 5. OLDER-2: 2-hop and 3-hop `∀ + <=1 r.C` (and `<=2 r.C`) in `test_graph_merge` must entail DIFFERENT
    // deterministically under both KM_THREADS=1 and KM_THREADS=4.
    let older2_2hop = format!(
        "{PFX}Ontology(<http://example.org/a40reg/r4_older2_2hop>\n\
         Declaration(Class(:A)) Declaration(Class(:C)) Declaration(Class(:E))\n\
         Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s))\n\
         Declaration(NamedIndividual(:z)) Declaration(NamedIndividual(:b1)) \
         Declaration(NamedIndividual(:y)) Declaration(NamedIndividual(:b3)) Declaration(NamedIndividual(:e))\n\
         SubClassOf(:A ObjectMaxCardinality(1 :r :C))\n\
         SubClassOf(:E ObjectAllValuesFrom(:s :C))\n\
         ClassAssertion(:A :z) ClassAssertion(:C :b1) ClassAssertion(:E :e)\n\
         ObjectPropertyAssertion(:r :z :b1) ObjectPropertyAssertion(:r :z :y)\n\
         ObjectPropertyAssertion(:s :b3 :y)\n\
         DifferentIndividuals(:b1 :y)\n)"
    );
    for thr in ["1", "4"] {
        let v2 = classify_json(
            &older2_2hop,
            &["--different", "--iris", "full"],
            &[("KM_THREADS", thr)],
        );
        let diffs = get_diffs(&v2);
        assert!(
            diffs.contains(&pair("b3", "e")),
            "OLDER-2 (T={thr}): 2-hop ∀ + <=1 r.C must entail DIFFERENT(b3, e): {diffs:?}"
        );
    }

    let older2_3hop_max2 = format!(
        "{PFX}Ontology(<http://example.org/a40reg/r4_older2_3hop_max2>\n\
         Declaration(Class(:A)) Declaration(Class(:C1)) Declaration(Class(:C)) Declaration(Class(:E))\n\
         Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s1)) Declaration(ObjectProperty(:s2))\n\
         Declaration(NamedIndividual(:z)) Declaration(NamedIndividual(:b1)) Declaration(NamedIndividual(:b2)) \
         Declaration(NamedIndividual(:y)) Declaration(NamedIndividual(:m)) \
         Declaration(NamedIndividual(:b3)) Declaration(NamedIndividual(:e))\n\
         SubClassOf(:A ObjectMaxCardinality(2 :r :C))\n\
         SubClassOf(:E ObjectAllValuesFrom(:s1 :C1))\n\
         SubClassOf(:C1 ObjectAllValuesFrom(:s2 :C))\n\
         ClassAssertion(:A :z) ClassAssertion(:C :b1) ClassAssertion(:C :b2) ClassAssertion(:E :e)\n\
         ObjectPropertyAssertion(:r :z :b1) ObjectPropertyAssertion(:r :z :b2) ObjectPropertyAssertion(:r :z :y)\n\
         ObjectPropertyAssertion(:s1 :b3 :m) ObjectPropertyAssertion(:s2 :m :y)\n\
         DifferentIndividuals(:b1 :b2 :y)\n)"
    );
    let v3 = classify_json(&older2_3hop_max2, &["--different", "--iris", "full"], &[]);
    assert!(
        get_diffs(&v3).contains(&pair("b3", "e")),
        "OLDER-2: 3-hop ∀ + <=2 r.C must entail DIFFERENT(b3, e): {v3}"
    );

    // 6. OLDER-3: bare declared individuals with tautological HasValue, HasSelf, and ObjectOneOf
    // MUST emit entailed rows in standalone `--values`.
    let older3_hv = format!(
        "{PFX}Ontology(<http://example.org/a40reg/r4_older3_hv>\n\
         Declaration(Class(:A)) Declaration(ObjectProperty(:r))\n\
         Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:bare))\n\
         SubClassOf(ObjectUnionOf(:A ObjectComplementOf(:A)) ObjectHasValue(:r :a))\n\
         ClassAssertion(:A :a)\n)"
    );
    let v_hv = classify_json(&older3_hv, &["--values", "--iris", "full"], &[]);
    assert_eq!(
        get_vals(&v_hv),
        [
            [format!("{ns}r"), format!("{ns}a"), format!("{ns}a")],
            [format!("{ns}r"), format!("{ns}bare"), format!("{ns}a")],
        ]
        .into_iter()
        .collect(),
        "OLDER-3: standalone --values must emit r(bare, a)"
    );

    let older3_hs = format!(
        "{PFX}Ontology(<http://example.org/a40reg/r4_older3_hs>\n\
         Declaration(Class(:A)) Declaration(ObjectProperty(:r))\n\
         Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:bare))\n\
         SubClassOf(ObjectUnionOf(:A ObjectComplementOf(:A)) ObjectHasSelf(:r))\n\
         ClassAssertion(:A :a)\n)"
    );
    let v_hs = classify_json(&older3_hs, &["--values", "--iris", "full"], &[]);
    assert_eq!(
        get_vals(&v_hs),
        [
            [format!("{ns}r"), format!("{ns}a"), format!("{ns}a")],
            [format!("{ns}r"), format!("{ns}bare"), format!("{ns}bare")],
        ]
        .into_iter()
        .collect(),
        "OLDER-3: standalone --values must emit r(bare, bare)"
    );

    let older3_oneof = format!(
        "{PFX}Ontology(<http://example.org/a40reg/r4_older3_oneof>\n\
         Declaration(ObjectProperty(:r))\n\
         Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b)) Declaration(NamedIndividual(:bare))\n\
         SubClassOf(owl:Thing ObjectOneOf(:a))\n\
         ObjectPropertyAssertion(:r :a :b)\n)"
    );
    let v_oo = classify_json(&older3_oneof, &["--values", "--iris", "full"], &[]);
    assert!(
        get_vals(&v_oo).contains(&[format!("{ns}r"), format!("{ns}bare"), format!("{ns}b")]),
        "OLDER-3: bare individual forced equal via ObjectOneOf(:a) must inherit r(bare, b): {v_oo}"
    );

    // 7. End-to-end mutant kills for A49_M02, A49_M07, A49_M08.
    let m02_e2e = format!(
        "{PFX}Ontology(<http://example.org/a40reg/r4_m02>\n\
         Declaration(Class(:D)) Declaration(Class(:E)) DisjointClasses(:D :E)\n\
         Declaration(ObjectProperty(:r))\n\
         Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))\n\
         DisjointObjectProperties(:r ObjectInverseOf(:r))\n\
         ObjectPropertyAssertion(:r :a :b)\n)"
    );
    assert_eq!(
        get_diffs(&classify_json(&m02_e2e, &["--different", "--iris", "full"], &[])),
        [pair("a", "b")].into_iter().collect(),
        "A49_M02 end-to-end"
    );

    let m07_e2e = format!(
        "{PFX}Ontology(<http://example.org/a40reg/r4_m07>\n\
         Declaration(Class(:D)) Declaration(Class(:E)) DisjointClasses(:D :E)\n\
         Declaration(ObjectProperty(:t)) TransitiveObjectProperty(:t)\n\
         Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b)) \
         Declaration(NamedIndividual(:b2)) Declaration(NamedIndividual(:c))\n\
         ObjectPropertyAssertion(:t :a :b) ObjectPropertyAssertion(:t :b2 :c)\n\
         NegativeObjectPropertyAssertion(:t :a :c)\n)"
    );
    assert!(
        get_diffs(&classify_json(&m07_e2e, &["--different", "--iris", "full"], &[]))
            .contains(&pair("b", "b2")),
        "A49_M07 end-to-end"
    );

    let m08_e2e = format!(
        "{PFX}Ontology(<http://example.org/a40reg/r4_m08>\n\
         Declaration(Class(:A)) Declaration(Class(:C)) Declaration(Class(:D))\n\
         Declaration(ObjectProperty(:t)) TransitiveObjectProperty(:t)\n\
         Declaration(NamedIndividual(:x)) Declaration(NamedIndividual(:a)) \
         Declaration(NamedIndividual(:b)) Declaration(NamedIndividual(:b2)) \
         Declaration(NamedIndividual(:c)) Declaration(NamedIndividual(:y))\n\
         SubClassOf(:A ObjectAllValuesFrom(:t :C)) DisjointClasses(:C :D)\n\
         ClassAssertion(:A :x) ClassAssertion(:D :y)\n\
         ObjectPropertyAssertion(:t :x :a) ObjectPropertyAssertion(:t :a :b)\n\
         ObjectPropertyAssertion(:t :b2 :c) ObjectPropertyAssertion(:t :c :y)\n)"
    );
    assert!(
        get_diffs(&classify_json(&m08_e2e, &["--different", "--iris", "full"], &[]))
            .contains(&pair("b", "b2")),
        "A49_M08 end-to-end"
    );
}

/// Integration tests for the merge with `v2.1.0-gaps` (`0f030775b`):
/// - a44's `consistency_guard` vs inert-role ABox probes (no false refusals, no probe leaks)
/// - a44's `idle_data_properties::encode_vacuous` vs inert-role precondition ("no data properties")
///   and `KM_RULES_ROUTE_FIRST`
/// - a44's `cb_emelim` on inert-role fast-path CB ontologies
#[test]
fn round4_v210_gaps_integration_interactions() {
    let ns = "http://example.org/a40reg#";
    // 1. Consistent inert-role ABox ontology with an unasserted unsatisfiable class `:U`,
    // plus an active universal/disjunction TBox exercising CB + `cb_emelim`.
    // Must succeed (not refused by `consistency_guard`), report `:U` unsat, and leak no probe names.
    let inert_cons_with_unsat = format!(
        "{PFX}Ontology(<http://example.org/a40reg/r4_int_cons>\n\
         Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:U)) Declaration(Class(:V))\n\
         Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s))\n\
         Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))\n\
         InverseObjectProperties(:r :s)\n\
         SubClassOf(:U :A) SubClassOf(:U :B) DisjointClasses(:A :B)\n\
         SubClassOf(:V ObjectAllValuesFrom(:s :A))\n\
         ClassAssertion(:A :a)\n\
         ObjectPropertyAssertion(:r :a :b)\n\
         DifferentIndividuals(:a :b)\n)"
    );
    let out_c = run_km(&inert_cons_with_unsat, &["--iris", "full"], &[]);
    assert!(
        out_c.status.success(),
        "consistency_guard must not refuse consistent inert-role ontology: {}",
        String::from_utf8_lossy(&out_c.stderr)
    );
    let stdout_c = String::from_utf8_lossy(&out_c.stdout);
    let stderr_c = String::from_utf8_lossy(&out_c.stderr);
    assert!(!stdout_c.contains("__km_abox_probe_"), "{stdout_c}");
    assert!(!stderr_c.contains("__km_abox_probe_"), "{stderr_c}");
    let vc: serde_json::Value = serde_json::from_slice(&out_c.stdout).unwrap();
    assert_eq!(vc["consistent"], true);
    let unsats: Vec<&str> = vc["unsatisfiable"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|x| x.as_str())
        .collect();
    assert!(unsats.contains(&format!("{ns}U").as_str()), "{unsats:?}");

    // 2. Inconsistent inert-role ABox ontology (joint-class clash on `:a`, plus forced CB route):
    // must report `consistent: false`, not be refused by `consistency_guard`, and leak no probe names.
    let inert_incons = format!(
        "{PFX}Ontology(<http://example.org/a40reg/r4_int_incons>\n\
         Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:U))\n\
         Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s))\n\
         Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))\n\
         InverseObjectProperties(:r :s)\n\
         DisjointClasses(:A :B)\n\
         SubClassOf(:U owl:Nothing)\n\
         ClassAssertion(:A :a) ClassAssertion(:B :a)\n\
         ObjectPropertyAssertion(:r :a :b)\n\
         DifferentIndividuals(:a :b)\n)"
    );
    for extra in [&[][..], &[("KM_ROUTE", "cb")][..]] {
        let out_i = run_km(&inert_incons, &["--iris", "full"], extra);
        assert!(
            out_i.status.success(),
            "inconsistent inert-role ontology must exit 0 (extra={extra:?}): {}",
            String::from_utf8_lossy(&out_i.stderr)
        );
        let stdout_i = String::from_utf8_lossy(&out_i.stdout);
        let stderr_i = String::from_utf8_lossy(&out_i.stderr);
        assert!(!stdout_i.contains("__km_abox_probe_"), "{stdout_i}");
        assert!(!stderr_i.contains("__km_abox_probe_"), "{stderr_i}");
        let vi: serde_json::Value = serde_json::from_slice(&out_i.stdout).unwrap();
        assert_eq!(vi["consistent"], false, "extra={extra:?}: {vi}");
    }

    // 3. Vacuous idle data property (`encode_vacuous`) + inert object property + ABox:
    // `Declaration(DataProperty(:dp))` remains in the rewritten source, so `inert_role_abox_probes`
    // conservatively declines ("no data properties"), while both consistent and inconsistent
    // ontologies return exact answers and `KM_RULES_ROUTE_FIRST=1` skips `encode_vacuous`.
    let vacuous_incons = format!(
        "{PFX}Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n\
         Ontology(<http://example.org/a40reg/r4_int_vac_incons>\n\
         Declaration(Class(:A)) Declaration(Class(:B)) DisjointClasses(:A :B)\n\
         Declaration(ObjectProperty(:r)) Declaration(DataProperty(:dp))\n\
         Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))\n\
         SubClassOf(:A DataAllValuesFrom(:dp xsd:integer))\n\
         ClassAssertion(:A :a) ClassAssertion(:B :a)\n\
         ObjectPropertyAssertion(:r :a :b)\n)"
    );
    let out_vi = run_km(
        &vacuous_incons,
        &["--iris", "full"],
        &[("KM_DEBUG_INERT_ABOX", "1")],
    );
    assert!(out_vi.status.success());
    let err_vi = String::from_utf8_lossy(&out_vi.stderr);
    assert!(
        !err_vi.contains("KM_DEBUG_INERT_ABOX accept"),
        "vacuous data property ontology with declared DataProperty must not claim inert-role probe path: {err_vi}"
    );
    let vvi: serde_json::Value = serde_json::from_slice(&out_vi.stdout).unwrap();
    assert_eq!(vvi["consistent"], false);

    let vacuous_cons = format!(
        "{PFX}Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n\
         Ontology(<http://example.org/a40reg/r4_int_vac_cons>\n\
         Declaration(Class(:A)) Declaration(Class(:B)) DisjointClasses(:A :B)\n\
         Declaration(ObjectProperty(:r)) Declaration(DataProperty(:dp))\n\
         Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))\n\
         SubClassOf(:A DataAllValuesFrom(:dp xsd:integer))\n\
         ClassAssertion(:A :a)\n\
         ObjectPropertyAssertion(:r :a :b)\n)"
    );
    let out_vc = run_km(
        &vacuous_cons,
        &["--iris", "full"],
        &[("KM_TIMING", "1"), ("KM_RULES_ROUTE_FIRST", "1")],
    );
    assert!(out_vc.status.success());
    let err_vc = String::from_utf8_lossy(&out_vc.stderr);
    assert!(
        !err_vc.contains("idle data properties removed"),
        "KM_RULES_ROUTE_FIRST=1 must skip encode_vacuous: {err_vc}"
    );
    let vvc: serde_json::Value = serde_json::from_slice(&out_vc.stdout).unwrap();
    assert_eq!(vvc["consistent"], true);
}

#[test]
fn round5_a53_blockers_hop4_and_older1_regressions() {
    let parse_vals = |stdout: &[u8]| -> Vec<(String, String, String)> {
        let v: serde_json::Value = serde_json::from_slice(stdout).unwrap();
        assert_eq!(v["consistent"], true, "{v}");
        let mut rows: Vec<(String, String, String)> = v["values"]
            .as_array()
            .unwrap()
            .iter()
            .map(|row| {
                (
                    row[0].as_str().unwrap().to_string(),
                    row[1].as_str().unwrap().to_string(),
                    row[2].as_str().unwrap().to_string(),
                )
            })
            .collect();
        rows.sort();
        rows
    };

    // 1. a53 BLOCKER-01: incoming transitive edge to blocker must not drop t(b0, z0).
    let b01 = "Prefix(:=<http://ex.org/>)\n\
               Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n\
               Ontology(<http://ex.org/r5_b01>\n\
               Declaration(Class(:E)) Declaration(Class(:A)) Declaration(Class(:A1)) \
               Declaration(Class(:A2)) Declaration(Class(:B1)) Declaration(Class(:B2))\n\
               Declaration(ObjectProperty(:s)) Declaration(ObjectProperty(:t)) \
               Declaration(ObjectProperty(:rk))\n\
               Declaration(NamedIndividual(:a0)) Declaration(NamedIndividual(:b0)) \
               Declaration(NamedIndividual(:z0))\n\
               TransitiveObjectProperty(:t)\n\
               SubClassOf(:E ObjectSomeValuesFrom(:s :B1))\n\
               SubClassOf(:B1 ObjectSomeValuesFrom(ObjectInverseOf(:rk) ObjectOneOf(:a0)))\n\
               SubClassOf(:B1 ObjectSomeValuesFrom(ObjectInverseOf(:t) :B2))\n\
               SubClassOf(:B2 ObjectSomeValuesFrom(ObjectInverseOf(:t) :B1))\n\
               SubClassOf(:B2 ObjectSomeValuesFrom(ObjectInverseOf(:t) ObjectOneOf(:b0)))\n\
               SubClassOf(:A ObjectUnionOf(:A1 :A2))\n\
               SubClassOf(:A1 ObjectSomeValuesFrom(ObjectInverseOf(:t) :B1))\n\
               SubClassOf(:A2 ObjectSomeValuesFrom(ObjectInverseOf(:t) :B1))\n\
               ClassAssertion(:E :a0)\n\
               ClassAssertion(:A :z0)\n)";
    for (args, extra) in [
        (&["--iris", "full", "--values"][..], &[("KM_THREADS", "1")][..]),
        (&["--iris", "full", "--values"][..], &[("KM_THREADS", "4")][..]),
        (&["--iris", "full", "--realize", "--values"][..], &[("KM_THREADS", "1")][..]),
        (&["--iris", "full", "--lenient", "--values"][..], &[("KM_THREADS", "1")][..]),
    ] {
        let out = run_km(b01, args, extra);
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        assert_eq!(
            parse_vals(&out.stdout),
            vec![(
                "http://ex.org/t".to_string(),
                "http://ex.org/b0".to_string(),
                "http://ex.org/z0".to_string(),
            )],
            "BLOCKER-01 failed for args={args:?} extra={extra:?}"
        );
    }

    // 2. a53 BLOCKER-02: pre-prune base_labels/base_edges vs post-prune raw.blocked index shift
    //    must not drop t(z0, b0) or t(z1, b0).
    let b02 = "Prefix(:=<http://ex.org/>)\n\
               Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n\
               Ontology(<http://ex.org/r5_b02>\n\
               Declaration(Class(:P)) Declaration(Class(:G1)) Declaration(Class(:E)) \
               Declaration(Class(:A)) Declaration(Class(:A1)) Declaration(Class(:A2)) \
               Declaration(Class(:B1)) Declaration(Class(:B2))\n\
               Declaration(ObjectProperty(:s)) Declaration(ObjectProperty(:t))\n\
               Declaration(NamedIndividual(:a0)) Declaration(NamedIndividual(:b0)) \
               Declaration(NamedIndividual(:z0)) Declaration(NamedIndividual(:z1))\n\
               TransitiveObjectProperty(:t)\n\
               SubClassOf(:P ObjectSomeValuesFrom(ObjectInverseOf(:s) ObjectComplementOf(:G1)))\n\
               SubClassOf(:E ObjectSomeValuesFrom(:s :B1))\n\
               SubClassOf(:B1 ObjectSomeValuesFrom(:t :B2))\n\
               SubClassOf(:B2 ObjectSomeValuesFrom(:t :B1))\n\
               SubClassOf(:B2 ObjectSomeValuesFrom(:t ObjectOneOf(:b0)))\n\
               SubClassOf(:A ObjectUnionOf(:A1 :A2))\n\
               SubClassOf(:A1 ObjectSomeValuesFrom(:t :B1))\n\
               SubClassOf(:A2 ObjectSomeValuesFrom(:t :B1))\n\
               ClassAssertion(:P :z0)\n\
               ClassAssertion(:E :a0)\n\
               ClassAssertion(:A :z0) ClassAssertion(:A :z1)\n)";
    let expected_b02 = vec![
        (
            "http://ex.org/t".to_string(),
            "http://ex.org/z0".to_string(),
            "http://ex.org/b0".to_string(),
        ),
        (
            "http://ex.org/t".to_string(),
            "http://ex.org/z1".to_string(),
            "http://ex.org/b0".to_string(),
        ),
    ];
    for (args, extra) in [
        (&["--iris", "full", "--values"][..], &[("KM_THREADS", "1")][..]),
        (&["--iris", "full", "--values"][..], &[("KM_THREADS", "4")][..]),
        (&["--iris", "full", "--realize", "--values"][..], &[("KM_THREADS", "1")][..]),
        (&["--iris", "full", "--lenient", "--values"][..], &[("KM_THREADS", "1")][..]),
    ] {
        let out = run_km(b02, args, extra);
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        assert_eq!(
            parse_vals(&out.stdout),
            expected_b02,
            "BLOCKER-02 failed for args={args:?} extra={extra:?}"
        );
    }

    // 3. 4-hop blocked transitive chain (exceeds sk_rounds=2): forward AND incoming, plus
    //    sub-role and inverse-role entailments (fixes pre-existing base2/base3 incompleteness).
    let hop4_fwd = "Prefix(:=<http://ex.org/>)\n\
                    Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n\
                    Ontology(<http://ex.org/r5_hop4_fwd>\n\
                    Declaration(Class(:E)) Declaration(Class(:A)) Declaration(Class(:A1)) \
                    Declaration(Class(:A2)) Declaration(Class(:B1)) Declaration(Class(:B2)) \
                    Declaration(Class(:B3)) Declaration(Class(:B4))\n\
                    Declaration(ObjectProperty(:s)) Declaration(ObjectProperty(:t)) \
                    Declaration(ObjectProperty(:sup)) Declaration(ObjectProperty(:tinv))\n\
                    Declaration(NamedIndividual(:a0)) Declaration(NamedIndividual(:b0)) \
                    Declaration(NamedIndividual(:z0))\n\
                    TransitiveObjectProperty(:t)\n\
                    SubObjectPropertyOf(:t :sup)\n\
                    InverseObjectProperties(:t :tinv)\n\
                    SubClassOf(:E ObjectSomeValuesFrom(:s :B1))\n\
                    SubClassOf(:B1 ObjectSomeValuesFrom(:t :B2))\n\
                    SubClassOf(:B2 ObjectSomeValuesFrom(:t :B3))\n\
                    SubClassOf(:B3 ObjectSomeValuesFrom(:t :B4))\n\
                    SubClassOf(:B4 ObjectSomeValuesFrom(:t :B1))\n\
                    SubClassOf(:B4 ObjectSomeValuesFrom(:t ObjectOneOf(:b0)))\n\
                    SubClassOf(:A ObjectUnionOf(:A1 :A2))\n\
                    SubClassOf(:A1 ObjectSomeValuesFrom(:t :B1))\n\
                    SubClassOf(:A2 ObjectSomeValuesFrom(:t :B1))\n\
                    ClassAssertion(:E :a0)\n\
                    ClassAssertion(:A :z0)\n)";
    let out_h4 = run_km(hop4_fwd, &["--iris", "full", "--values"], &[("KM_THREADS", "1")]);
    assert!(out_h4.status.success(), "{}", String::from_utf8_lossy(&out_h4.stderr));
    let vals_h4 = parse_vals(&out_h4.stdout);
    assert!(
        vals_h4.contains(&(
            "http://ex.org/t".to_string(),
            "http://ex.org/z0".to_string(),
            "http://ex.org/b0".to_string(),
        )) && vals_h4.contains(&(
            "http://ex.org/sup".to_string(),
            "http://ex.org/z0".to_string(),
            "http://ex.org/b0".to_string(),
        )) && vals_h4.contains(&(
            "http://ex.org/tinv".to_string(),
            "http://ex.org/b0".to_string(),
            "http://ex.org/z0".to_string(),
        )),
        "4-hop blocked chain must entail t(z0, b0), sup(z0, b0), and tinv(b0, z0): {vals_h4:?}"
    );

    // 4. a53 OLDER-01: 9-axiom Horn ALCHOI + Transitive with inverse-only role `:q` must
    //    finish `--different` quickly (`[]`) and `--values` (`[(t, z0, b0)]`).
    let older01 = "Prefix(:=<http://ex.org/>)\n\
                   Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n\
                   Ontology(<http://ex.org/r5_older01>\n\
                   Declaration(Class(:P)) Declaration(Class(:E)) Declaration(Class(:A)) \
                   Declaration(Class(:B))\n\
                   Declaration(ObjectProperty(:q)) Declaration(ObjectProperty(:s)) \
                   Declaration(ObjectProperty(:t))\n\
                   Declaration(NamedIndividual(:a0)) Declaration(NamedIndividual(:a1)) \
                   Declaration(NamedIndividual(:b0)) Declaration(NamedIndividual(:z0))\n\
                   TransitiveObjectProperty(:t)\n\
                   SubClassOf(:P ObjectSomeValuesFrom(ObjectInverseOf(:q) owl:Thing))\n\
                   SubClassOf(:E ObjectSomeValuesFrom(:s :B))\n\
                   SubClassOf(:B ObjectSomeValuesFrom(:t :B))\n\
                   SubClassOf(:B ObjectSomeValuesFrom(:t ObjectOneOf(:b0)))\n\
                   SubClassOf(:A ObjectSomeValuesFrom(:t :B))\n\
                   ClassAssertion(:P :a0)\n\
                   ClassAssertion(:E :a1)\n\
                   ClassAssertion(:A :z0)\n)";
    let out_o1d = run_km(older01, &["--iris", "full", "--different"], &[("KM_THREADS", "1")]);
    assert!(out_o1d.status.success(), "{}", String::from_utf8_lossy(&out_o1d.stderr));
    let vo1d: serde_json::Value = serde_json::from_slice(&out_o1d.stdout).unwrap();
    assert_eq!(vo1d["consistent"], true);
    assert_eq!(vo1d["different"].as_array().unwrap().len(), 0, "{vo1d}");

    let out_o1v = run_km(older01, &["--iris", "full", "--values"], &[("KM_THREADS", "1")]);
    assert!(out_o1v.status.success(), "{}", String::from_utf8_lossy(&out_o1v.stderr));
    assert_eq!(
        parse_vals(&out_o1v.stdout),
        vec![(
            "http://ex.org/t".to_string(),
            "http://ex.org/z0".to_string(),
            "http://ex.org/b0".to_string(),
        )]
    );
}
