use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

static NEXT_FIXTURE: AtomicU64 = AtomicU64::new(0);

fn classify(source: &str) -> (serde_json::Value, String) {
    let path = std::env::temp_dir().join(format!(
        "km-certified-abox-production-{}-{}.ofn",
        std::process::id(),
        NEXT_FIXTURE.fetch_add(1, Ordering::Relaxed)
    ));
    std::fs::write(&path, source).expect("write ontology fixture");
    let mut command = Command::new(env!("CARGO_BIN_EXE_km"));
    command.arg("classify").arg(&path);
    for (key, _) in std::env::vars() {
        if key.starts_with("KM_") {
            command.env_remove(key);
        }
    }
    command.env("KM_TIMING", "1");
    command.env("KM_ABOX_PRODUCTION_TRACE", "1");
    command.env("KM_NOMINAL_HT_PROBE_TRACE", "1");
    command.env("KM_DEBUG_INERT_ABOX", "1");
    let output = command.output().expect("run automatic classification");
    let _ = std::fs::remove_file(path);
    assert!(
        output.status.success(),
        "status={:?} stderr={}",
        output.status,
        String::from_utf8_lossy(&output.stderr)
    );
    (
        serde_json::from_slice(&output.stdout).expect("classification JSON"),
        String::from_utf8(output.stderr).expect("UTF-8 stderr"),
    )
}

#[test]
fn expressive_class_identity_abox_uses_certified_bridge_probe() {
    let (result, stderr) = classify(
        r#"Prefix(:=<http://example.org/>)
Ontology(
 Declaration(Class(:A)) Declaration(Class(:B))
 Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s))
 Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
 SubClassOf(:A ObjectMinCardinality(2 :r :B))
 InverseObjectProperties(:r :s)
 ClassAssertion(:A :a)
 ClassAssertion(:B :b)
 DifferentIndividuals(:a :b)
)"#,
    );
    assert_eq!(result["consistent"], true);
    assert!(
        stderr.contains("KM_TIMING bounded bridge-first accepted"),
        "automatic route did not publish through the certified bridge-first probe: {stderr}"
    );
}

#[test]
fn inert_role_abox_probe_restores_absorbed_tbox_schedule() {
    // `:p` is read by the TBox and `:p ⊑ :r`, so `idle_object_properties`
    // cannot remove `:r` (they share an undirected property component). Yet
    // `:r` is an unread super-property, so ground `:r(:a, :b)` edges are
    // strictly inert and legitimately admitted by `inert_role_abox_probes`.
    let (result, stderr) = classify(
        r#"Prefix(:=<http://example.org/>)
Ontology(
 Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C))
 Declaration(Class(:D)) Declaration(Class(:E))
 Declaration(ObjectProperty(:p)) Declaration(ObjectProperty(:r))
 Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
 SubObjectPropertyOf(:p :r)
 SubClassOf(:A :B)
 SubClassOf(ObjectIntersectionOf(:B :C) owl:Nothing)
 SubClassOf(:D ObjectComplementOf(:E))
 SubClassOf(:D ObjectSomeValuesFrom(:p :E))
 ClassAssertion(:A :a)
 ObjectPropertyAssertion(:r :a :b)
 DifferentIndividuals(:a :b)
)"#,
    );
    assert_eq!(result["consistent"], true);
    assert!(result["subsumptions"]
        .as_array()
        .unwrap()
        .iter()
        .any(|pair| pair[0] == ":A" && pair[1] == ":B"));
    assert!(
        stderr.contains("KM_DEBUG_INERT_ABOX accept probes="),
        "automatic route did not publish through the inert-role ABox probe: {stderr}"
    );
}

#[test]
fn inert_role_abox_probe_detects_joint_class_clash() {
    let (result, stderr) = classify(
        r#"Prefix(:=<http://example.org/>)
Ontology(
 Declaration(Class(:A)) Declaration(Class(:B))
 Declaration(Class(:D)) Declaration(Class(:E))
 Declaration(ObjectProperty(:p)) Declaration(ObjectProperty(:r))
 Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
 SubObjectPropertyOf(:p :r)
 SubClassOf(ObjectIntersectionOf(:A :B) owl:Nothing)
 SubClassOf(:D ObjectComplementOf(:E))
 SubClassOf(:D ObjectSomeValuesFrom(:p :E))
 ClassAssertion(:A :a) ClassAssertion(:B :a)
 ObjectPropertyAssertion(:r :a :b)
 DifferentIndividuals(:a :b)
)"#,
    );
    assert_eq!(result["consistent"], false);
    assert!(stderr.contains("KM_DEBUG_INERT_ABOX accept probes="));
}

#[test]
fn unsupported_inert_probe_falls_back_to_certified_bridge() {
    let (result, stderr) = classify(
        r#"Prefix(:=<http://example.org/>)
Ontology(
 Declaration(Class(:A)) Declaration(Class(:B))
 Declaration(ObjectProperty(:r))
 Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
 SubClassOf(:A :B)
 ClassAssertion(:A :a)
 NegativeObjectPropertyAssertion(:r :a :b)
 DifferentIndividuals(:a :b)
)"#,
    );
    assert_eq!(result["consistent"], true);
    assert!(result["subsumptions"]
        .as_array()
        .unwrap()
        .iter()
        .any(|pair| pair[0] == ":A" && pair[1] == ":B"));
    assert!(
        stderr.contains("KM_DEBUG_INERT_ABOX decline=abox axiom=NegativeRoleAssertion")
            && stderr.contains("KM_TIMING bounded bridge-first accepted"),
        "unsupported inert-role input did not decline before certified bridge fallback: {stderr}"
    );
}

#[test]
fn singleton_identity_clash_never_reaches_tbox_only_production() {
    let (result, stderr) = classify(
        r#"Prefix(:=<http://example.org/>)
Ontology(
 Declaration(Class(:A))
 Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
 EquivalentClasses(:A ObjectOneOf(:a))
 ClassAssertion(:A :b)
 DifferentIndividuals(:a :b)
)"#,
    );
    assert_eq!(result["consistent"], false);
    assert!(
        stderr.contains("KM_TIMING bounded bridge-first accepted"),
        "singleton identity semantics did not use the certified bridge-first probe: {stderr}"
    );
    assert!(
        !stderr.contains("KM_ABOX_PRODUCTION result=accepted"),
        "TBox-only production was allowed to publish a singleton clash: {stderr}"
    );
}
