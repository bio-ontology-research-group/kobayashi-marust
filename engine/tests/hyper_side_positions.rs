//! Hyper pins the triggering maximal predicate at every body position it
//! unifies with.  s35_probes/l1: `C(y0) ∧ C(y1) ∧ p(x,y0) ∧ q(x,y1) → y0 ≈ y1`
//! with `C` on both the p- and the q-successor; pinning only the first
//! position lost the instance whose other premise had arrived earlier, and
//! `A ⊑ ⊥` was missed when the frontend wrote only this body order.
use std::io::Write;
use std::process::{Command, Stdio};

fn row_of_a(fixture: &str) -> Vec<String> {
    let input = std::fs::read(format!(
        "{}/tests/fixtures/hyper_side_positions/{fixture}",
        env!("CARGO_MANIFEST_DIR")
    ))
    .unwrap();
    let mut child = Command::new(env!("CARGO_BIN_EXE_kobayashi-marust"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(&input).unwrap();
    let out = child.wait_with_output().unwrap();
    assert!(out.status.success(), "engine failed on {fixture}");
    let v: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    v["subsumptions"]["A"]
        .as_array()
        .map(|a| a.iter().map(|x| x.as_str().unwrap().to_string()).collect())
        .unwrap_or_default()
}

#[test]
fn single_body_order_finds_unsatisfiable_class() {
    assert!(row_of_a("single_order.json").contains(&"owl:Nothing".to_string()));
}

#[test]
fn both_body_orders_find_unsatisfiable_class() {
    assert!(row_of_a("both_orders.json").contains(&"owl:Nothing".to_string()));
}
