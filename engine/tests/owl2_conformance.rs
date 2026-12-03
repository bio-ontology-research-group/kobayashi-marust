//! The W3C OWL 2 test cases (conformance/owl2: the OWL Working Group's
//! repository, archived at https://www.w3.org/2009/11/owl-test/all.rdf and
//! unpacked by conformance/owl2/extract.py) through `km classify --lines`.
//!
//! Every consistency and inconsistency test of species DL with the direct
//! semantics (approved, proposed and unlabelled; not the "extra credit"
//! tests) is run on each syntax the test gives (functional syntax, RDF/XML).
//! The test fails on
//!  * an answer that contradicts the test ("consistent" for an inconsistency
//!    test, "inconsistent" for a consistency test; "consistent" with dropped
//!    axioms is no claim and counts as declined), and
//!  * a test in conformance/owl2/expected-cli.txt (answered correctly when the
//!    list was made) that is no longer answered correctly.
//! A refusal of a test outside that list is allowed. Entailment tests run
//! through the Protégé plugin (protege/.../Owl2ConformanceTest.java).
use std::collections::BTreeSet;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::Mutex;
use std::time::{Duration, Instant};

const TIMEOUT: Duration = Duration::from_secs(60);

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../conformance/owl2")
}

#[derive(Debug, PartialEq)]
enum Outcome {
    Consistent,
    Inconsistent,
    Declined(String),
}

fn run(file: &Path) -> Outcome {
    let mut command = Command::new(env!("CARGO_BIN_EXE_km"));
    for (key, _) in std::env::vars_os() {
        if key.to_string_lossy().starts_with("KM_") {
            command.env_remove(key);
        }
    }
    // Default threads, as a user runs km: the automatic route races its
    // engines, and with KM_THREADS=1 a slow engine can go first (75 s instead
    // of 0.01 s on WebOnt-description-logic-018).
    let mut child = command
        .args(["classify", "--lines"])
        .arg(file)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn km");
    let mut stdout = child.stdout.take().unwrap();
    let mut stderr = child.stderr.take().unwrap();
    let out_reader = std::thread::spawn(move || {
        let mut s = String::new();
        let _ = stdout.read_to_string(&mut s);
        s
    });
    let err_reader = std::thread::spawn(move || {
        let mut s = String::new();
        let _ = stderr.read_to_string(&mut s);
        s
    });
    let start = Instant::now();
    loop {
        if child.try_wait().expect("wait km").is_some() {
            break;
        }
        if start.elapsed() > TIMEOUT {
            let _ = child.kill();
            let _ = child.wait();
            return Outcome::Declined("timeout".into());
        }
        std::thread::sleep(Duration::from_millis(20));
    }
    let out = out_reader.join().unwrap();
    let err = err_reader.join().unwrap();
    let dropped: u64 = out
        .lines()
        .find_map(|l| l.strip_prefix("DROPPED "))
        .and_then(|n| n.trim().parse().ok())
        .unwrap_or(0);
    match out.lines().find_map(|l| l.strip_prefix("CONSISTENT ")) {
        Some("0") => Outcome::Inconsistent,
        Some("1") if dropped == 0 => Outcome::Consistent,
        Some(_) => Outcome::Declined(format!("DROPPED {dropped}")),
        None => Outcome::Declined(err.lines().next().unwrap_or("").chars().take(200).collect()),
    }
}

#[test]
fn w3c_owl2_consistency_tests_on_the_command_line() {
    let root = root();
    let cases = root.join("cases");
    let index = std::fs::read_to_string(cases.join("index.tsv")).expect("conformance/owl2/cases/index.tsv");
    let expected: BTreeSet<String> = std::fs::read_to_string(root.join("expected-cli.txt"))
        .expect("conformance/owl2/expected-cli.txt")
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .map(str::to_owned)
        .collect();

    // (key "dir syntax", file, expected consistent?)
    let mut jobs: Vec<(String, PathBuf, bool)> = Vec::new();
    for line in index.lines() {
        let f: Vec<&str> = line.split('\t').collect();
        let (dir, status, species, semantics, types, syntaxes) = (f[0], f[1], f[2], f[3], f[4], f[5]);
        if status == "Extracredit" || !species.split('+').any(|s| s == "DL")
            || !semantics.split('+').any(|s| s == "DIRECT")
        {
            continue;
        }
        let types: Vec<&str> = types.split('+').collect();
        let want = if types.contains(&"ConsistencyTest") {
            true
        } else if types.contains(&"InconsistencyTest") {
            false
        } else {
            continue;
        };
        for syntax in syntaxes.split('+').filter(|s| !s.is_empty()) {
            jobs.push((format!("{dir} {syntax}"), cases.join(dir).join(format!("premise.{syntax}")), want));
        }
    }
    assert!(jobs.len() > 300, "only {} test runs found", jobs.len());

    let next = Mutex::new(0usize);
    let results = Mutex::new(Vec::new());
    let workers = std::thread::available_parallelism().map(|n| (n.get() / 4).clamp(1, 4)).unwrap_or(1);
    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| loop {
                let i = {
                    let mut n = next.lock().unwrap();
                    let i = *n;
                    *n += 1;
                    i
                };
                let Some((key, file, want)) = jobs.get(i) else { break };
                let outcome = run(file);
                results.lock().unwrap().push((key.clone(), *want, outcome));
            });
        }
    });

    let mut wrong = Vec::new();
    let mut right = BTreeSet::new();
    for (key, want, outcome) in results.into_inner().unwrap() {
        match (&outcome, want) {
            (Outcome::Consistent, true) | (Outcome::Inconsistent, false) => {
                right.insert(key);
            }
            (Outcome::Consistent, false) | (Outcome::Inconsistent, true) => wrong.push(key),
            (Outcome::Declined(_), _) => {}
        }
    }
    assert!(wrong.is_empty(), "answers that contradict the W3C tests: {wrong:?}");
    let lost: Vec<&String> = expected.difference(&right).collect();
    assert!(lost.is_empty(), "tests answered correctly before and not now: {lost:?}");
}
