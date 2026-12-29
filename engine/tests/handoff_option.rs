//! The default route hands an input it cannot do to the method for very large
//! ontologies (`orchestrate::handoff`, docs/LARGE-ONTOLOGIES.md). The test
//! switch asks for the hand-over after every first main saturation: the answer
//! is the one of a run without it, whether the method answers, refuses the
//! source or is switched off.

use std::process::{Command, Output};

fn run(path: &std::path::Path, env: &[(&str, &str)]) -> Output {
    let mut command = Command::new(env!("CARGO_BIN_EXE_km"));
    for (key, _) in std::env::vars() {
        if key.starts_with("KM_") {
            command.env_remove(key);
        }
    }
    command.args(["classify", "--iris", "full", "--lenient"]).arg(path).env("KM_THREADS", "1");
    for (key, value) in env {
        command.env(key, value);
    }
    let output = command.output().unwrap();
    assert!(output.status.success(), "{path:?} {env:?}: {}", String::from_utf8_lossy(&output.stderr));
    output
}

#[test]
fn a_hand_over_gives_the_same_answer() {
    let directory = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/bridge_free_disjunct");
    let (mut handed, mut answered, mut asked_and_refused) = (0, 0, 0);
    for entry in std::fs::read_dir(directory).unwrap() {
        let path = entry.unwrap().path();
        let ordinary = run(&path, &[]);
        let switched = run(&path, &[("KM_LARGE_HANDOFF_TEST", "1"), ("KM_TIMING", "1")]);
        let off = run(&path, &[("KM_LARGE_HANDOFF_TEST", "1"), ("KM_HORN_CONTEXTS", "0"), ("KM_TIMING", "1")]);
        assert_eq!(ordinary.stdout, switched.stdout, "{path:?}");
        assert_eq!(ordinary.stdout, off.stdout, "{path:?}");
        let said = |output: &Output, what: &str| String::from_utf8_lossy(&output.stderr).matches(what).count();
        assert_eq!(said(&ordinary, "starting again with the method"), 0, "{path:?}");
        assert_eq!(said(&off, "starting again with the method"), 0, "{path:?}");
        assert_eq!(said(&off, "horn contexts"), 0, "{path:?}");
        assert!(said(&switched, "starting again with the method") <= 1, "{path:?}");
        handed += said(&switched, "starting again with the method");
        answered += said(&switched, "horn contexts: complete answer");
        asked_and_refused += said(&switched, "horn contexts: not tried");
    }
    assert!(handed >= 3, "handed over on {handed} runs only");
    assert!(answered >= 1, "the method answered on {answered} runs only");
    assert!(asked_and_refused >= 1, "no source was refused before the hand-over");
}
