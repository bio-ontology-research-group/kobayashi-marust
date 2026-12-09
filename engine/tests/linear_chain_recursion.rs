//! Property chains that end or start with the property they define
//! (`S∘T∘R ⊑ R`, `R∘S∘T ⊑ R`), as the HSO ontology states them. A chain of
//! three or more properties is split in two, and the role then recurs
//! through the part that was split off: the role automaton closes such a
//! right- or left-linear recursion with an ε-move
//! (`preprocess::close_linear_recursion`) where it used to count the
//! consumers of the role as not encoded (`RoleChainConsumer`).
//!
//! Expected answers are HermiT's for the first three fixtures. On the
//! fourth HermiT 1.4.5 misses `A ⊑ ∃i.B` (it derives it once the inverse
//! property axiom is removed, and ELK derives it): the expected answer is
//! the entailed one.

use std::collections::BTreeSet;
use std::process::Command;

fn classify(name: &str, route: Option<&str>) -> BTreeSet<(String, String)> {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join(format!("tests/fixtures/linear_chain_recursion/{name}.ofn"));
    let mut command = Command::new(env!("CARGO_BIN_EXE_km"));
    for (key, _) in std::env::vars() {
        if key.starts_with("KM_") {
            command.env_remove(key);
        }
    }
    command.arg("classify");
    if let Some(route) = route {
        command.args(["--route", route]);
    }
    let output = command.arg(&path).output().unwrap();
    assert!(output.status.success(), "{name} {route:?}: {}", String::from_utf8_lossy(&output.stderr));
    let answer: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(answer["consistent"], true, "{name} {route:?}");
    assert_eq!(answer["dropped"], 0, "{name} {route:?}");
    assert_eq!(answer["unsatisfiable"], serde_json::json!([]), "{name} {route:?}");
    answer["subsumptions"].as_array().unwrap().iter()
        .map(|pair| (pair[0].as_str().unwrap().to_string(), pair[1].as_str().unwrap().to_string()))
        .collect()
}

fn check(name: &str, expected: &[(&str, &str)]) {
    let expected: BTreeSet<(String, String)> =
        expected.iter().map(|(sub, sup)| (format!(":{sub}"), format!(":{sup}"))).collect();
    for route in [None, Some("certified_nominals")] {
        assert_eq!(classify(name, route), expected, "{name} {route:?}");
    }
}

const THROUGH_THE_CHAIN: [(&str, &str); 5] = [("A", "C"), ("E", "C"), ("E", "G"), ("G", "C"), ("G", "E")];

#[test]
fn chain_ending_in_its_property() {
    check("chain_right3", &THROUGH_THE_CHAIN);
}

#[test]
fn chain_starting_with_its_property() {
    check("chain_left3", &THROUGH_THE_CHAIN);
}

#[test]
fn nested_chains_of_four() {
    check("chain_nested4", &THROUGH_THE_CHAIN);
}

#[test]
fn both_ends_under_an_inverse() {
    check("chain_both_inverse", &[("A", "C"), ("A", "F"), ("A", "G"), ("C", "F"), ("G", "A"), ("G", "C"), ("G", "F")]);
}
