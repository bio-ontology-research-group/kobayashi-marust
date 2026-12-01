//! Rows of an unsatisfiable class in plain `classify`: the class is listed
//! as unsatisfiable and keeps the row its route derived (docs/V1.7.0-SPEED.md
//! 4(c3): only the extended outputs drop such rows; `tests/top_cli.rs`).
//! Probe `s31_probes/q9` (`A ⊑ ∃r.Self ⊓ ≥2 r.C ⊓ ≤2 r ⊓ ¬C ⊓ ∃r.D`): `A` is
//! unsatisfiable; the CB route's root for `A` holds the unit `C` next to the
//! empty clause and publishes `A ⊑ C` (entailed: `A` is below every class).
//! The ninth session dropped that row on the CB route, which also removed
//! the documented row of `top-unsat` from plain `classify`; reverted in the
//! tenth session.
use std::process::Command;

fn classify(route: Option<&str>) -> serde_json::Value {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/data/unsat_row_q9.ofn");
    let mut command = Command::new(env!("CARGO_BIN_EXE_km"));
    command.arg("classify");
    if let Some(route) = route {
        command.arg("--route").arg(route);
    }
    let output = command.arg(path).output().expect("km runs");
    assert!(output.status.success(), "km failed: {}", String::from_utf8_lossy(&output.stderr));
    serde_json::from_slice(&output.stdout).expect("JSON answer")
}

#[test]
fn unsatisfiable_class_keeps_its_row_on_the_cb_route() {
    let cb = classify(Some("cb_plain1"));
    assert_eq!(cb["unsatisfiable"], serde_json::json!([":A"]));
    assert_eq!(cb["subsumptions"], serde_json::json!([[":A", ":C"]]));
    let auto = classify(None);
    assert_eq!(auto["unsatisfiable"], serde_json::json!([":A"]));
}
