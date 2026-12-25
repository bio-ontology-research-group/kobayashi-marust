//! The deterministic expansion a probe records for a saturation node, and its
//! replay in later probes (completion/u17.rs, u22.rs, sat_node_exp_handler.rs;
//! KM-SOUNDNESS-GATE[satnode-confirmed] and [satnode-replay]).
//!
//! Releases up to 2.1.2 (and Konclude 0.7.0, whose rules they port) answered
//! the three inputs wrongly, the first two with an extra subsumption, the
//! third with a lost one. The expected answers are derived by hand below.
use std::collections::BTreeSet;
use std::path::Path;
use std::process::Command;

/// The `SUB` rows of `km classify --lines`; the ontology must be consistent
/// and without unsatisfiable classes.
fn subsumptions(name: &str, extra: &[(&str, &str)]) -> BTreeSet<String> {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/satnode_expansion")
        .join(name);
    let mut command = Command::new(env!("CARGO_BIN_EXE_km"));
    for (key, _) in std::env::vars() {
        if key.starts_with("KM_") {
            command.env_remove(key);
        }
    }
    command.env("KM_THREADS", "1").args(["classify", "--lines"]).arg(&path);
    for (key, value) in extra {
        command.env(key, value);
    }
    let output = command.output().expect("run km classification");
    assert!(output.status.success(), "{name} {extra:?}: {}", output.status);
    let text = String::from_utf8(output.stdout).unwrap();
    assert!(text.lines().any(|line| line == "CONSISTENT\t1"), "{name}: {text}");
    assert!(!text.contains("UNSAT\t"), "{name}: {text}");
    text.lines()
        .filter_map(|line| line.strip_prefix("SUB\t"))
        .map(|row| row.replace(':', "").replace('\t', " "))
        .collect()
}

fn check(name: &str, expected: &[&str]) {
    let expected: BTreeSet<String> = expected.iter().map(|row| row.to_string()).collect();
    for extra in [
        &[][..],
        &[("KM_ROUTE", "ht_bridge")][..],
        &[("KM_ROUTE", "ht_bridge"), ("KM_HT_NO_SATURATION", "1")][..],
        &[("KM_ROUTE", "ht_bridge"), ("KM_HT_NO_SAT_EXP_CACHE", "1")][..],
    ] {
        assert_eq!(subsumptions(name, extra), expected, "{name} {extra:?}");
    }
}

/// `f` and `g = f⁻` are functional.
/// Not entailed: `A2 ⊑ A3`. Model: the infinite chain `x, y1, y2, ...` along
/// `f`; `A0` empty, `A2` everywhere, `A3 = {y1, y2, ...}`, `A1 = {y2, ...}`,
/// `Q1 = A1`, `Q0` everywhere. `x` has no `g`-successor and is not in `A3`.
/// Entailed: for `y ∈ A3` the `g`-successor `z ∉ A0` has its `f`-successor,
/// which is `y`, in `A2`. For `x ∈ A2` the `f`-successor `y ∈ A3` has its
/// `g`-successor, which is `x`, outside `A0`, and `g⁻ = f` is functional: `Q0`.
/// For `y ∈ A1` the `g`-successor is in `A3 ⊑ A2`, so its `f`-successor `y` is
/// in `A3`; the `f`-successor of `y` is in `A3 ⊑ A2`, so `y ∈ Q1`.
/// The chain model refutes every other row except those with `A0`, `Q2` or
/// `Q3`; these classes are free there (a separate element carries them).
#[test]
fn parent_concepts_do_not_enter_the_expansion_of_the_second_filler() {
    check(
        "s12587.ofn",
        &[
            "A1 A2", "A1 A3", "A1 Q0", "A1 Q1", "A2 Q0", "A3 A2", "A3 Q0", "Q1 A1", "Q1 A2",
            "Q1 A3", "Q1 Q0",
        ],
    );
}

/// `f` is functional.
/// Not entailed: `Q1 ⊑ A0`, `Q1 ⊑ A2`. Model: the chain `w, x, y1, y2, ...`
/// along `f` with `A0 = A2 = {w}`, `A3` and `A1` empty: every element outside
/// `A0` has an `f`-predecessor outside `A3`, every `f`-successor is outside
/// `A0` and `A2`, and `x ∈ Q1`.
/// Entailed: `A2 ⊑ A0`, for an element outside `A0` has an `f`-predecessor
/// outside `A3`, whose only `f`-successor is outside `A2`.
#[test]
fn parent_choice_does_not_enter_the_expansion_of_the_second_filler() {
    check("s7420.ofn", &["A2 A0"]);
}

/// Entailed: `Q0 ⊑ P1`. Let `x ∈ Q0`, `x ∉ P1`. Its `f`-successor `y` in
/// `A0 ⊔ A1` is outside `P0` (`g⁻ = f`), so outside `A0` (`¬P0 ⊑ ¬A0`), so in
/// `A1`. Outside `A0` it has a `t`-successor outside `A1`, and
/// `∃t.¬A1 ⊑ ¬A1` puts it outside `A1`, a contradiction.
/// `A1 ⊑ A0` by the same two axioms, `A0 ⊑ P0`, `Q0 ⊑ A1` are asserted.
#[test]
fn replayed_triggers_are_unfolded() {
    check(
        "s9814.ofn",
        &["A0 P0", "A1 A0", "A1 P0", "Q0 A0", "Q0 A1", "Q0 P0", "Q0 P1"],
    );
}
