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
    let mut command = km();
    command.env("KM_SOURCE_SESSION", "legacy");
    run_session(command, revisions)
}

fn default_session(revisions: &[&str]) -> Vec<serde_json::Value> {
    run_session(km(), revisions)
}

fn run_session(mut command: Command, revisions: &[&str]) -> Vec<serde_json::Value> {
    let mut child = command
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

/// An inconsistency that needs an individual is found at `init` and at
/// `replace`, as by `km classify`. The retained bridge input does not carry the
/// individuals: the session answered "consistent" for `owl:Nothing(z)`.
#[test]
fn an_inconsistency_that_needs_an_individual_is_found() {
    let head = "Prefix(:=<urn:x#>) Prefix(owl:=<http://www.w3.org/2002/07/owl#>) Ontology(<urn:o> \
        Declaration(ObjectProperty(:r)) Declaration(NamedIndividual(:a)) \
        Declaration(NamedIndividual(:b)) Declaration(NamedIndividual(:z)) ";
    let directory = std::env::temp_dir().join(format!("km-legacy-session-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    for (index, (body, edit, expected)) in [
        ("", "ClassAssertion(owl:Nothing :z)", false),
        ("ObjectPropertyAssertion(:r :a :b) ", "ClassAssertion(owl:Nothing :z)", false),
        ("Declaration(Class(:A)) Declaration(Class(:B)) SubClassOf(:A :B) ", "ClassAssertion(owl:Nothing :z)", false),
        ("Declaration(Class(:A)) ", "ClassAssertion(ObjectIntersectionOf(:A owl:Nothing) :z)", false),
        ("Declaration(Class(:A)) ObjectPropertyDomain(:r :A) ", "ClassAssertion(ObjectSomeValuesFrom(:r owl:Nothing) :z)", false),
        ("", "ObjectPropertyAssertion(owl:bottomObjectProperty :a :b)", false),
        ("Declaration(Class(:A)) Declaration(Class(:B)) DisjointClasses(:A :B) ObjectPropertyDomain(:r :A) ObjectPropertyAssertion(:r :a :b) ", "ClassAssertion(:B :a)", false),
        ("Declaration(Class(:A)) Declaration(Class(:B)) DisjointClasses(:A :B) ObjectPropertyDomain(:r :A) ObjectPropertyAssertion(:r :a :b) ", "ClassAssertion(:B :b)", true),
    ]
    .into_iter()
    .enumerate()
    {
        let before = format!("{head}{body})");
        let after = format!("{head}{body}{edit})");
        let path = directory.join(format!("{index}.ofn"));
        std::fs::write(&path, &after).unwrap();
        let output = km().arg("classify").arg(&path).output().unwrap();
        let batch: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(batch["consistent"], expected, "classify: {after}");
        let at_init = session(&[&after]);
        let at_replace = session(&[&before, &after, &before]);
        assert_eq!(at_init[0]["result"]["consistent"], expected, "init: {after}");
        assert_eq!(at_replace[0]["result"]["consistent"], true, "before: {before}");
        assert_eq!(at_replace[1]["result"]["consistent"], expected, "replace: {after}");
        assert_eq!(at_replace[2]["result"]["consistent"], true, "taken back: {before}");
    }
    std::fs::remove_dir_all(&directory).unwrap();
}

/// Every step of an edit session, in the retained and in the default session,
/// has the consistency, the unsatisfiable classes and the subsumptions of
/// `km classify`, when an axiom about every element is kept, added or removed
/// next to classes that share no name with it. The first session also changes
/// its route at the last step; it lost the stated axiom `Z2 ⊑ Z3`.
#[test]
fn an_axiom_about_every_element_reaches_every_class() {
    fn local(name: &str) -> String {
        name.trim_matches(['<', '>']).rsplit(['#', ':']).next().unwrap().to_string()
    }
    /// The comparable part of an answer: names without their prefix, and no rows
    /// of unsatisfiable classes (they are below every class; not all are listed).
    fn answer(value: &serde_json::Value) -> (bool, BTreeSet<String>, BTreeSet<(String, String)>) {
        if value["consistent"] == false {
            // Every class is unsatisfiable; the commands list that differently.
            return (false, BTreeSet::new(), BTreeSet::new());
        }
        let empty = unsatisfiable(value);
        let rows = value["subsumptions"]
            .as_array()
            .unwrap_or_else(|| panic!("no subsumptions: {value}"))
            .iter()
            .map(|row| (local(row[0].as_str().unwrap()), local(row[1].as_str().unwrap())))
            .filter(|(sub, sup)| sub != sup && sup != "Thing" && sub != "Nothing" && !empty.contains(sub))
            .collect();
        (value["consistent"].as_bool().unwrap(), empty, rows)
    }
    let nominal = "SubClassOf(:N ObjectOneOf(:o)) SubClassOf(:Z2 :Z3) ";
    let one = "SubClassOf(owl:Thing ObjectOneOf(:o)) SubClassOf(:Z2 :Z3) \
        SubClassOf(:A ObjectSomeValuesFrom(:r :B)) DisjointClasses(:A :B) ";
    let every = "SubClassOf(owl:Thing :G) ";
    let (chain, some) = ("SubClassOf(ObjectSomeValuesFrom(:r :P) :Q) SubClassOf(:Z2 :Z3) ",
        "ClassAssertion(ObjectComplementOf(owl:Nothing) :o) ");
    let sessions: Vec<Vec<String>> = vec![
        vec![
            format!("{chain}SubClassOf(ObjectSomeValuesFrom(:r :A) :P) {some}"),
            format!("{chain}SubClassOf(ObjectSomeValuesFrom(:r :A) :B) SubClassOf(:A ObjectSomeValuesFrom(:r :P)) {some}"),
            format!("{chain}SubClassOf(ObjectSomeValuesFrom(:r :A) :B) SubClassOf(:A ObjectSomeValuesFrom(:r :P)) "),
        ],
        vec![format!("{nominal}{every}SubClassOf(:P :Q)"), format!("{nominal}{every}SubClassOf(:P :R)")],
        vec![format!("{nominal}SubClassOf(:P :G)"), format!("{nominal}{every}"), format!("{nominal}SubClassOf(:P :G)")],
        vec![format!("{nominal}SubClassOf(:P :Q) SubClassOf(:K :L)"),
            format!("{nominal}SubClassOf(:P :Q) SubClassOf(ObjectComplementOf(:P) :Q)")],
        vec![format!("{one}SubClassOf(:A :E)"), one.to_string(), format!("{one}SubClassOf(:K :L)")],
        vec![format!("{nominal}SubClassOf(:P :Q)"), format!("{nominal}SubClassOf(:P :R)")],
        // Additions only: the second step is inconsistent.
        ["", "SubClassOf(owl:Thing :A) "].map(|edit| format!("ClassAssertion(ObjectComplementOf(:A) :o) SubClassOf(:Z2 :Z3) {edit}")).to_vec(),
        ["", "SubClassOf(owl:Thing :P) "].map(|edit| format!("ClassAssertion(ObjectComplementOf(:A) :o) SubClassOf(:P :A) SubClassOf(:Z2 :Z3) {edit}")).to_vec(),
    ];
    let mut head = "Prefix(:=<urn:x#>) Prefix(owl:=<http://www.w3.org/2002/07/owl#>) Ontology(<urn:o> \
        Declaration(ObjectProperty(:r)) Declaration(NamedIndividual(:o)) ".to_string();
    for name in ["A", "B", "E", "G", "K", "L", "N", "P", "Q", "R", "Z2", "Z3"] {
        head.push_str(&format!("Declaration(Class(:{name})) "));
    }
    let directory = std::env::temp_dir().join(format!("km-every-element-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let mut unsatisfiable_seen = false;
    for (index, revisions) in sessions.iter().enumerate() {
        let sources: Vec<String> = revisions.iter().map(|body| format!("{head}{body})")).collect();
        let sources: Vec<&str> = sources.iter().map(String::as_str).collect();
        let retained = session(&sources);
        let default = default_session(&sources);
        for (step, source) in sources.iter().enumerate() {
            let path = directory.join("step.ofn");
            std::fs::write(&path, source).unwrap();
            let output = km().arg("classify").arg(&path).output().unwrap();
            assert!(output.status.success());
            let batch = answer(&serde_json::from_slice(&output.stdout).unwrap());
            assert_eq!(answer(&retained[step]["result"]), batch, "retained {index} step {step}");
            assert_eq!(answer(&default[step]["result"]), batch, "default {index} step {step}");
            assert_eq!(batch.0, index < 6 || step == 0, "{index} step {step}: {batch:?}");
            if batch.0 {
                assert!(batch.2.contains(&("Z2".into(), "Z3".into())), "{index} step {step}: {batch:?}");
            }
            unsatisfiable_seen |= batch.1.contains("A");
        }
    }
    assert!(unsatisfiable_seen, "a single element makes A unsatisfiable");
    std::fs::remove_dir_all(&directory).unwrap();
}
