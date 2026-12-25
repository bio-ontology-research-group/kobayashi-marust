//! `KM_HT_FREE_DISJUNCT=1`: a class probe leaves a disjunction open when two
//! of its disjuncts are free on the node (completion
//! `leave_disjunction_with_two_free_disjuncts`). Every fixture covers `M` by
//! `C`, `F0` and `F1` and adds one kind of occurrence. The answer must be the
//! one of the ordinary treatment (HermiT agrees on all 26), and the rule must
//! be used exactly where the free names allow it.

use std::process::{Command, Output};

/// Fixtures in which two disjuncts are free on some node that is probed.
const USED: [&str; 7] =
    ["chain-implication", "nested", "plain", "pos-range-domain", "shared", "told-entailed", "two-left"];

fn classify(path: &std::path::Path, env: &[(&str, &str)]) -> Output {
    let mut command = Command::new(env!("CARGO_BIN_EXE_km"));
    for (key, _) in std::env::vars() {
        if key.starts_with("KM_") {
            command.env_remove(key);
        }
    }
    command.args(["classify", "--iris", "full", "--lenient"]).arg(path);
    // Without saturation every class is decided by a probe.
    command.env("KM_THREADS", "1").env("KM_ROUTE", "ht_bridge").env("KM_HT_NO_SATURATION", "1");
    for (key, value) in env {
        command.env(key, value);
    }
    let output = command.output().unwrap();
    assert!(output.status.success(), "{path:?}: {}", String::from_utf8_lossy(&output.stderr));
    output
}

#[test]
fn free_disjuncts_change_no_answer_and_are_used_only_when_free() {
    let directory = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/bridge_free_disjunct");
    let mut seen = 0;
    for entry in std::fs::read_dir(directory).unwrap() {
        let path = entry.unwrap().path();
        let name = path.file_stem().unwrap().to_str().unwrap().to_string();
        let ordinary = classify(&path, &[]);
        let free = classify(
            &path,
            &[("KM_HT_FREE_DISJUNCT", "1"), ("KM_TIMING", "1"), ("KM_HT_BRANCH_CENSUS", "1")],
        );
        assert_eq!(ordinary.stdout, free.stdout, "{name}");
        let used = String::from_utf8_lossy(&free.stderr)
            .split_whitespace()
            .filter_map(|word| word.strip_prefix("left="))
            .any(|count| count != "0");
        assert_eq!(used, USED.contains(&name.as_str()), "{name}");
        seen += 1;
    }
    assert_eq!(seen, 26);
}
