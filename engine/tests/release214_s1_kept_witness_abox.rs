//! cert5 seed 142500137 (`tests/review-s1/`): an ABox of isolated existential
//! witnesses `b : ∃r.E` whose assertions the caller keeps
//! (`KM_NO_SEPARABLE_ABOX_ELISION`, set by retained sessions, model export on
//! a selected route and realization, or by hand) beside an axiom the positive
//! EL certificate declines (an inverse role, a universal). 2.1.3 routed the
//! kept ABox to the clause portfolio on the strength of the witness
//! certificate, whose projection had not run: no engine read the assertion,
//! no filler was recorded, and an empty filler was answered "consistent".
//!
//! `i*`: inconsistent (the filler is empty). `c*`: consistent controls.
//! Every input is asked on the default path and with the ABox kept.

use std::path::{Path, PathBuf};
use std::process::Command;

fn inputs(prefix: &str) -> Vec<PathBuf> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../tests/review-s1");
    let mut files: Vec<PathBuf> = std::fs::read_dir(&dir)
        .unwrap_or_else(|e| panic!("{}: {e}", dir.display()))
        .map(|entry| entry.unwrap().path())
        .filter(|path| {
            path.extension().is_some_and(|ext| ext == "ofn")
                && path
                    .file_name()
                    .is_some_and(|name| name.to_string_lossy().starts_with(prefix))
        })
        .collect();
    files.sort();
    files
}

fn clean_km() -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_km"));
    for (k, _) in std::env::vars_os() {
        if k.to_string_lossy().starts_with("KM_") {
            cmd.env_remove(k);
        }
    }
    cmd.env("KM_THREADS", "1");
    cmd
}

/// `(label, environment, arguments)` of every way the input is asked.
const MODES: &[(&str, &[(&str, &str)], &[&str])] = &[
    ("default", &[], &[]),
    ("default lenient", &[], &["--lenient"]),
    ("kept ABox", &[("KM_NO_SEPARABLE_ABOX_ELISION", "1")], &[]),
    (
        "kept ABox lenient",
        &[("KM_NO_SEPARABLE_ABOX_ELISION", "1")],
        &["--lenient"],
    ),
    (
        "kept ABox, no fast parse",
        &[
            ("KM_NO_SEPARABLE_ABOX_ELISION", "1"),
            ("KM_NO_FAST_SEPARABLE_ABOX_PARSE", "1"),
        ],
        &[],
    ),
];

fn classify(file: &Path, env: &[(&str, &str)], args: &[&str]) -> serde_json::Value {
    let mut cmd = clean_km();
    for (k, v) in env {
        cmd.env(k, v);
    }
    let out = cmd
        .args(["classify", "--iris", "full"])
        .args(args)
        .arg(file)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "km classify {args:?} {env:?} {} failed (rc={:?}):\nstdout={}\nstderr={}",
        file.display(),
        out.status.code(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    let stdout = String::from_utf8(out.stdout).unwrap();
    serde_json::from_str(&stdout).unwrap_or_else(|e| panic!("bad json ({e}):\n{stdout}"))
}

#[test]
fn an_empty_witness_filler_is_inconsistent_also_when_the_abox_is_kept() {
    let files = inputs("i");
    assert_eq!(files.len(), 8, "witness files of tests/review-s1");
    let mut wrong = Vec::new();
    for file in &files {
        for (label, env, args) in MODES {
            let answer = classify(file, env, args);
            if answer["consistent"] != serde_json::Value::Bool(false) {
                wrong.push(format!(
                    "{} [{label}]: consistent={}",
                    file.file_name().unwrap().to_string_lossy(),
                    answer["consistent"]
                ));
            }
        }
    }
    assert!(wrong.is_empty(), "inconsistent inputs answered consistent:\n{}", wrong.join("\n"));
}

#[test]
fn a_satisfiable_witness_filler_stays_consistent_when_the_abox_is_kept() {
    let files = inputs("c");
    assert_eq!(files.len(), 3, "control files of tests/review-s1");
    for file in &files {
        let reference = classify(file, &[], &[]);
        assert_eq!(reference["consistent"], serde_json::Value::Bool(true), "{}", file.display());
        for (label, env, args) in MODES {
            let answer = classify(file, env, args);
            assert_eq!(answer["consistent"], reference["consistent"], "{} [{label}]", file.display());
            assert_eq!(
                answer["unsatisfiable"], reference["unsatisfiable"],
                "{} [{label}]",
                file.display()
            );
            assert_eq!(
                answer["subsumptions"], reference["subsumptions"],
                "{} [{label}]",
                file.display()
            );
        }
    }
}
