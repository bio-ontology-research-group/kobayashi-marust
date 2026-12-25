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
