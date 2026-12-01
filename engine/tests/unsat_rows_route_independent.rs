//! Rows of an unsatisfiable class in plain `classify`: every route lists the
//! class under `unsatisfiable` and prints no `SUB` row for it, so the answer
//! does not depend on the route (docs/CB-RUST-REFINEMENT.md 5.0k; the
//! extended outputs drop these rows too, docs/V1.7.0-SPEED.md 4(c3)).
//! Before, EL routes printed every derived superclass of such a class, CB
//! routes the units of its root context, tableau routes none.
//!
//! - `unsat_row_el.ofn` (`A ⊑ B ⊑ C`, `A ⊑ ⊥`): EL, CB, tableau, default.
//! - `unsat_row_neg.ofn` (`A ⊑ B ⊑ C`, `A ⊑ ¬C`): CB, tableau, default.
//! - `unsat_row_q9.ofn` (`A ⊑ ∃r.Self ⊓ ≥2 r.C ⊓ ≤2 r ⊓ ¬C ⊓ ∃r.D`): the CB
//!   root of `A` holds the unit `C` beside the empty clause.
use std::process::Command;

fn classify(file: &str, route: Option<&str>, lines: bool) -> String {
    let path = format!("{}/tests/data/{file}", env!("CARGO_MANIFEST_DIR"));
    let mut command = Command::new(env!("CARGO_BIN_EXE_km"));
    for (key, _) in std::env::vars() {
        if key.starts_with("KM_") {
            command.env_remove(key);
        }
    }
    command.arg("classify");
    if let Some(route) = route {
        command.arg("--route").arg(route);
    }
    if lines {
        command.arg("--lines");
    }
    let output = command.arg(&path).output().expect("km runs");
    assert!(
        output.status.success(),
        "{file} on {route:?}: km failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).unwrap()
}

/// Every route in `routes` gives the default route's answer, in JSON and in
/// lines, and that answer is `expected` (JSON).
fn same_on_every_route(file: &str, routes: &[&str], expected: serde_json::Value) {
    for lines in [false, true] {
        let default = classify(file, None, lines);
        if !lines {
            let parsed: serde_json::Value = serde_json::from_str(&default).unwrap();
            assert_eq!(parsed, expected, "{file}: default route");
        }
        for route in routes {
            assert_eq!(classify(file, Some(route), lines), default, "{file}: route {route}, lines {lines}");
        }
    }
}

#[test]
fn el_input_with_an_unsatisfiable_class_same_on_el_cb_and_tableau() {
    same_on_every_route(
        "unsat_row_el.ofn",
        &["elc", "cb_plain1", "ht_general", "auto"],
        serde_json::json!({
            "consistent": true,
            "subsumptions": [[":B", ":C"]],
            "unsatisfiable": [":A"],
            "dropped": 0
        }),
    );
}

#[test]
fn non_el_input_with_an_unsatisfiable_class_same_on_cb_and_tableau() {
    same_on_every_route(
        "unsat_row_neg.ofn",
        &["cb_plain1", "ht_general", "auto"],
        serde_json::json!({
            "consistent": true,
            "subsumptions": [[":B", ":C"]],
            "unsatisfiable": [":A"],
            "dropped": 0
        }),
    );
}

#[test]
fn unit_of_an_unsatisfiable_cb_root_is_not_printed() {
    same_on_every_route(
        "unsat_row_q9.ofn",
        &["cb_plain1", "ht_general", "auto"],
        serde_json::json!({
            "consistent": true,
            "subsumptions": [],
            "unsatisfiable": [":A"],
            "dropped": 0
        }),
    );
}
