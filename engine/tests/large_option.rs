//! `km classify --large` and `KM_LARGE=1` (docs/LARGE-ONTOLOGIES.md) are one
//! name for three environment variables. The answer is the one of the default
//! settings, and the option does switch the free-disjunct rule on.

use std::process::{Command, Output};

fn classify(name: &str, args: &[&str], env: &[(&str, &str)]) -> Output {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/bridge_free_disjunct")
        .join(format!("{name}.ofn"));
    let mut command = Command::new(env!("CARGO_BIN_EXE_km"));
    for (key, _) in std::env::vars() {
        if key.starts_with("KM_") {
            command.env_remove(key);
        }
    }
    command.args(["classify", "--iris", "full", "--lenient"]).args(args).arg(path);
    // Without saturation every class is decided by a class test.
    command.env("KM_THREADS", "1").env("KM_ROUTE", "ht_bridge").env("KM_HT_NO_SATURATION", "1");
    for (key, value) in env {
        command.env(key, value);
    }
    let output = command.output().unwrap();
    assert!(output.status.success(), "{name} {args:?} {env:?}: {}", String::from_utf8_lossy(&output.stderr));
    output
}

/// Whether a class test left a disjunction with two free disjuncts open.
fn rule_used(output: &Output) -> bool {
    String::from_utf8_lossy(&output.stderr)
        .split_whitespace()
        .filter_map(|word| word.strip_prefix("left="))
        .any(|count| count != "0")
}

#[test]
fn large_is_the_three_variables_and_changes_no_answer() {
    let census = [("KM_TIMING", "1"), ("KM_HT_BRANCH_CENSUS", "1")];
    for name in ["plain", "nested", "shared", "neg-disjoint", "told-not-entailed"] {
        let ordinary = classify(name, &[], &census);
        let by_hand = classify(
            name,
            &[],
            &[census[0], census[1], ("KM_HT_FREE_DISJUNCT", "1"), ("KM_SAT_W6", "3")],
        );
        let option = classify(name, &["--large"], &census);
        let variable = classify(name, &[], &[census[0], census[1], ("KM_LARGE", "1")]);
        for other in [&by_hand, &option, &variable] {
            assert_eq!(ordinary.stdout, other.stdout, "{name}");
            assert_eq!(rule_used(&by_hand), rule_used(other), "{name}");
        }
        assert!(!rule_used(&ordinary), "{name}: the rule is off by default");
    }
    // The option reaches the engine: on these inputs the rule is used.
    for name in ["plain", "nested", "shared"] {
        assert!(rule_used(&classify(name, &["--large"], &census)), "{name}");
    }
    // A value set by the caller wins over the option; other values of the variable do nothing.
    let kept = classify("plain", &["--large"], &[census[0], census[1], ("KM_HT_FREE_DISJUNCT", "0")]);
    assert!(!rule_used(&kept));
    let off = classify("plain", &[], &[census[0], census[1], ("KM_LARGE", "0")]);
    assert!(!rule_used(&off));
}

/// With the default route (saturation on) and with the limit mode, which runs
/// the classification in a child process, the answer is unchanged too.
#[test]
fn large_on_the_default_route_and_under_a_time_limit() {
    for name in ["plain", "chain-implication", "neg-nominal"] {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("tests/fixtures/bridge_free_disjunct")
            .join(format!("{name}.ofn"));
        let run = |args: &[&str]| {
            let mut command = Command::new(env!("CARGO_BIN_EXE_km"));
            for (key, _) in std::env::vars() {
                if key.starts_with("KM_") {
                    command.env_remove(key);
                }
            }
            let output = command.args(["classify", "--lines", "--lenient"]).args(args).arg(&path).output().unwrap();
            assert!(output.status.success(), "{name} {args:?}: {}", String::from_utf8_lossy(&output.stderr));
            output.stdout
        };
        let ordinary = run(&[]);
        assert!(!ordinary.is_empty());
        assert_eq!(ordinary, run(&["--large"]), "{name}");
        assert_eq!(run(&["--time-limit", "60"]), run(&["--time-limit", "60", "--large"]), "{name}");
    }
}
