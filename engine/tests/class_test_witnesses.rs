//! Small inputs on which some version of the hypertableau engine gave a wrong
//! answer, or searched for minutes, when it tested a class
//! (docs/HYBRID-CB-HT.md sections 30 and 31). `NAME.expected` holds the answer
//! of HermiT 1.4: the rows of `km classify --lines` between the classes of the
//! input, or `INCONSISTENT`. Hand proofs for the main cases are in
//! `asserted_links_in_class_tests.rs`.
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

/// Each input takes well under a second.
const LIMIT: Duration = Duration::from_secs(60);

/// The search pauses after every 80 rules; the position of a pause must not
/// change an answer.
const CONFIGURATIONS: [&[(&str, &str)]; 5] = [
    &[],
    &[("KM_ROUTE", "ht_bridge")],
    &[("KM_ROUTE", "ht_bridge"), ("KM_HT_TASK_SLICE_RULES", "1")],
    &[("KM_ROUTE", "ht_bridge"), ("KM_HT_TASK_SLICE_RULES", "3")],
    &[("KM_ROUTE", "ht_bridge"), ("KM_HT_NO_SATURATION", "1")],
];

fn classify(path: &Path, env: &[(&str, &str)]) -> Result<BTreeSet<String>, String> {
    let mut command = Command::new(env!("CARGO_BIN_EXE_km"));
    for (key, _) in std::env::vars() {
        if key.starts_with("KM_") {
            command.env_remove(key);
        }
    }
    command.env("KM_THREADS", "1").envs(env.iter().copied());
    let mut child = command
        .args(["classify", "--lines"])
        .arg(path)
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .unwrap();
    // The answer is a few lines, so the pipe does not fill up.
    let end = Instant::now() + LIMIT;
    while child.try_wait().unwrap().is_none() {
        if Instant::now() > end {
            let _ = child.kill();
            let _ = child.wait();
            return Err(format!("no answer in {LIMIT:?}"));
        }
        std::thread::sleep(Duration::from_millis(2));
    }
    let output = child.wait_with_output().unwrap();
    if !output.status.success() {
        return Err(format!("{}", output.status));
    }
    let text = String::from_utf8(output.stdout).unwrap();
    if text.lines().any(|line| line == "CONSISTENT 0") {
        return Ok(BTreeSet::from(["INCONSISTENT".to_string()]));
    }
    if !text.lines().any(|line| line == "CONSISTENT 1") {
        return Err(format!("no consistency row: {text}"));
    }
    Ok(text
        .lines()
        .filter(|line| line.starts_with("UNSAT") || line.starts_with("SUB"))
        .map(|line| line.replace('\t', " ").replace(':', ""))
        .collect())
}

#[test]
fn recorded_inputs_get_the_answer_of_hermit() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/class_test_witnesses");
    let mut inputs: Vec<PathBuf> = std::fs::read_dir(&dir)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|extension| extension == "ofn"))
        .collect();
    inputs.sort();
    assert!(inputs.len() >= 167, "{} inputs in {}", inputs.len(), dir.display());
    let mut wrong = Vec::new();
    for path in &inputs {
        let expected: BTreeSet<String> = std::fs::read_to_string(path.with_extension("expected"))
            .unwrap()
            .lines()
            .map(str::to_string)
            .collect();
        for env in CONFIGURATIONS {
            let answer = classify(path, env);
            if answer.as_ref() != Ok(&expected) {
                let name = path.file_name().unwrap().to_string_lossy();
                wrong.push(format!("{name} {env:?}: {answer:?}, expected {expected:?}"));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
