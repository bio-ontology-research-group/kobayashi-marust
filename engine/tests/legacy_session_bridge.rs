//! `km incremental-source` with `KM_SOURCE_SESSION=legacy` must report the
//! unsatisfiable classes that `km classify` reports. The session prepared the
//! bridge input under the route's switches but classified without them, and
//! satisfiable classes came back unsatisfiable, at `init` and at `replace`.
use std::collections::BTreeSet;
use std::io::Write;
use std::process::{Command, Stdio};

fn km() -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_km"));
    for (key, _) in std::env::vars_os() {
        if key.to_string_lossy().starts_with("KM_") {
            command.env_remove(key);
        }
    }
    command
}

fn unsatisfiable(value: &serde_json::Value) -> BTreeSet<String> {
    value["unsatisfiable"]
        .as_array()
        .unwrap_or_else(|| panic!("no unsatisfiable list: {value}"))
        .iter()
        .map(|name| name.as_str().unwrap().trim_matches(['<', '>']).to_string())
        .map(|name| name.rsplit(['#', ':']).next().unwrap().to_string())
        .filter(|name| name != "Nothing")
        .collect()
}

fn session(revisions: &[&str]) -> Vec<serde_json::Value> {
    let mut child = km()
        .env("KM_SOURCE_SESSION", "legacy")
        .arg("incremental-source")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .unwrap();
    {
        let mut stdin = child.stdin.take().unwrap();
        for (index, source) in revisions.iter().enumerate() {
            let op = if index == 0 { "init" } else { "replace" };
            let line = serde_json::json!({"op": op, "functional_syntax": source});
            writeln!(stdin, "{line}").unwrap();
        }
    }
    let output = child.wait_with_output().unwrap();
    assert!(output.status.success());
    String::from_utf8(output.stdout)
        .unwrap()
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect()
}

#[test]
fn legacy_session_and_classify_agree_on_unsatisfiable_classes() {
    let empty = "Ontology(<urn:o> Declaration(Class(<urn:o#A>)))";
    for name in ["leg1253.ofn", "leg1197.ofn"] {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("tests/fixtures/legacy_session_bridge")
            .join(name);
        let output = km().arg("classify").arg(&path).output().unwrap();
        assert!(output.status.success());
        let expected = unsatisfiable(&serde_json::from_slice(&output.stdout).unwrap());
        assert!(expected.is_empty(), "{name}: every class is satisfiable (HermiT): {expected:?}");
        let source = std::fs::read_to_string(&path).unwrap();
        let at_init = session(&[&source]);
        let at_replace = session(&[empty, &source]);
        for response in [at_init.last().unwrap(), at_replace.last().unwrap()] {
            let body = if response.get("unsatisfiable").is_some() { response } else { &response["result"] };
            assert_eq!(unsatisfiable(body), expected, "{name}");
        }
    }
}

/// Every revision of an edit session has the consistency of a fresh run. The
/// retained bridge reclassified the changed classes, found all of them
/// unsatisfiable and still answered "consistent" for an inconsistent ontology.
#[test]
fn edits_keep_an_inconsistency() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/legacy_session_bridge");
    for (name, expected) in [
        ("edits9061.json", [false; 7]),
        ("edits9088.json", [false, false, false, false, true, true, true]),
    ] {
        let revisions: Vec<String> =
            serde_json::from_slice(&std::fs::read(root.join(name)).unwrap()).unwrap();
        let revisions: Vec<&str> = revisions.iter().map(String::as_str).collect();
        let answers: Vec<bool> = session(&revisions)
            .iter()
            .map(|response| response["result"]["consistent"].as_bool().unwrap())
            .collect();
        assert_eq!(answers, expected, "{name}");
    }
}

/// Every revision of an edit session, in the retained and in the default
/// session, has the subsumptions and the consistency of a fresh run. The
/// retained session used to keep the row of a class that shares no class name
/// with the edit, although a range, an inverse property, an individual, a
/// counted class or a condition on every element connects the two.
#[test]
fn edits_reach_classes_without_a_common_name() {
    let head = "Prefix(:=<urn:x#>) Prefix(owl:=<http://www.w3.org/2002/07/owl#>) Ontology(<urn:o> \
        Declaration(Class(:C)) Declaration(Class(:D)) Declaration(Class(:E)) Declaration(Class(:Z)) \
        Declaration(Class(:X)) Declaration(Class(:W)) Declaration(ObjectProperty(:r)) \
        Declaration(NamedIndividual(:a)) ";
    let mut sessions: Vec<(String, Vec<String>)> = [
        "SubClassOf(:Z ObjectSomeValuesFrom(:r :X)) ObjectPropertyDomain(:r :C) ",
        "SubClassOf(:Z ObjectSomeValuesFrom(:r :X)) ObjectPropertyRange(:r :C) \
         SubClassOf(ObjectSomeValuesFrom(:r :D) :W) ",
        "SubClassOf(:Z ObjectSomeValuesFrom(ObjectInverseOf(:r) :X)) ObjectPropertyRange(:r :C) ",
        "SubClassOf(:Z ObjectSomeValuesFrom(:r :X)) SubClassOf(:E :D) \
         SubClassOf(ObjectSomeValuesFrom(:r owl:Thing) ObjectUnionOf(:C :E)) ",
        "ClassAssertion(:C :a) SubClassOf(:Z ObjectHasValue(:r :a)) \
         EquivalentClasses(:W ObjectSomeValuesFrom(:r :D)) ",
        "SubClassOf(:Z ObjectMinCardinality(2 :r :C)) \
         SubClassOf(ObjectMinCardinality(2 :r :D) :W) ",
        "SubClassOf(owl:Thing ObjectUnionOf(:C :D)) SubClassOf(:Z :X) ",
    ]
    .iter()
    .map(|body| {
        let revisions = ["", "SubClassOf(:C :D) ", ""];
        (body.to_string(), revisions.iter().map(|edit| format!("{head}{body}{edit})")).collect())
    })
    .collect();
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/legacy_session_bridge");
    for name in ["edits880105.json", "edits880269.json"] {
        sessions.push((
            name.to_string(),
            serde_json::from_slice(&std::fs::read(root.join(name)).unwrap()).unwrap(),
        ));
    }
    for (name, revisions) in &sessions {
        let revisions: Vec<&str> = revisions.iter().map(String::as_str).collect();
        let answers = session(&revisions);
        assert_eq!(answers.len(), revisions.len(), "{name}");
        for (step, (answer, source)) in answers.iter().zip(&revisions).enumerate() {
            let fresh = session(&[*source]);
            for field in ["consistent", "unsatisfiable", "subsumptions"] {
                assert!(!fresh[0]["result"][field].is_null(), "{name} step {step}: {}", fresh[0]);
                assert_eq!(answer["result"][field], fresh[0]["result"][field], "{name} step {step} {field}");
            }
        }
    }
    // The fresh runs themselves: `Z` is below `D` over the range and the inverse.
    let inverse: Vec<&str> = sessions[2].1.iter().map(String::as_str).collect();
    let rows = session(&inverse)[1]["result"]["subsumptions"].to_string();
    assert!(rows.contains("[\":Z\",\":D\"]") || rows.contains("[\"urn:x#Z\",\"urn:x#D\"]"), "{rows}");
}
