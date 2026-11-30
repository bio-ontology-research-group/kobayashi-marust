//! An unsatisfiable class is published as unsatisfiable only, never with a
//! row (docs/CB-RUST-REFINEMENT.md, 5.0i).  Probe `s31_probes/q9`
//! (`A ⊑ ∃r.Self ⊓ ≥2 r.C ⊓ ≤2 r ⊓ ¬C ⊓ ∃r.D`): `A` is unsatisfiable.  The CB
//! route's root for `A` holds the unit `C` next to the empty clause, and the
//! output mapping used to publish `A ⊑ C` as well, while the automatic route
//! publishes no row for `A`.  Both routes must print the same answer.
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
fn unsatisfiable_class_has_no_row_on_every_route() {
    let auto = classify(None);
    let cb = classify(Some("cb_plain1"));
    assert_eq!(auto["unsatisfiable"], serde_json::json!([":A"]));
    assert_eq!(cb["unsatisfiable"], serde_json::json!([":A"]));
    assert_eq!(cb["subsumptions"], serde_json::json!([]));
    assert_eq!(auto, cb);
}
