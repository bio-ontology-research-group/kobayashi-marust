//! The completion bridge on a terminology rebuilt from the clauses
//! (`KM_TRIGGER_ABSORB` unset; no named route runs it that way). An abandoned
//! branch alternative was undone only on the node that branched, and what it
//! had derived on other nodes clashed with the next alternative: satisfiable
//! classes were reported unsatisfiable (KM-SOUNDNESS-GATE[complete-restore]).
use std::collections::BTreeSet;
use std::path::Path;
use std::process::Command;

fn rows(name: &str, extra: &[(&str, &str)]) -> BTreeSet<String> {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/clause_bridge")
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
    String::from_utf8(output.stdout)
        .unwrap()
        .lines()
        .filter(|line| !line.starts_with("DROPPED"))
        .map(|line| line.replace(':', "").replace('\t', " "))
        .collect()
}

fn check(name: &str, expected: &[&str]) {
    let expected: BTreeSet<String> = expected.iter().map(|row| row.to_string()).collect();
    let clauses = [
        ("KM_ROUTE", "manual"),
        ("KM_MECHANISM", "ht"),
        ("KM_HT_ONLY", "bridge"),
        ("KM_HT_BRIDGE", "1"),
    ];
    let mut no_cache = clauses.to_vec();
    no_cache.push(("KM_HT_NO_SAT_EXP_CACHE", "1"));
    for extra in [&[][..], &[("KM_ROUTE", "ht_bridge")][..], &clauses[..], &no_cache[..]] {
        assert_eq!(rows(name, extra), expected, "{name} {extra:?}");
    }
}

/// `t ∘ g ⊑ t`, `Q0 ⊑ ∃g.¬A0 ⊓ ∃g⁻.A2 ⊓ ¬A2 ⊓ ¬A1`, `A2 ≡ ¬A1 ⊓ ∀t⁻.¬A0`.
/// No class is unsatisfiable and nothing is subsumed. One element without
/// roles is in `A2` exactly if it is outside `A1`; it can be in `A0` and `A2`,
/// in `A0` and `A1`, in `A1` only, in `A2` only: no row among these three.
/// `Q0`: `g = {(x,y), (z,x)}`, `t = {(w,x), (w,y)}`, `A0 = {w}`, `A1 = ∅`; then
/// `A2 = {w, z}` and `x` is in `Q0` and in no other class. `Q0` is asserted
/// only on the left, so nothing is below it.
#[test]
fn satisfiable_classes_stay_satisfiable() {
    check("leg1253.ofn", &["CONSISTENT 1"]);
}

/// The same axioms with `A2, Q0, A1` renamed to `A1, A2, Q0`, and a tautology
/// that mentions `Z1`; `Z1` and `Z2` are free. This copy was answered wrongly
/// without the satisfiable expander cache as well.
#[test]
fn satisfiable_classes_stay_satisfiable_without_the_expander_cache() {
    check("leg1253-pad.ofn", &["CONSISTENT 1"]);
}
