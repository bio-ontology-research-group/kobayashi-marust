//! Regressions for the wrong KM answers found by the 2026-12-01
//! benchmark suites and their 1.9.0 rerun (docs/RELEASE-1.9.0.md, "Bugs
//! found and fixed").
//!
//! - `el_transitive_range_miss.ofn` (random-ontology suite,
//!   `scaled-alchi-250-1`): `C20 ⊑ C1 ⊑ ∃r3.C153`, `C153 ⊑ … ⊑ C137`,
//!   `C137 ≡ C20 ⊓ ∃r8.C245`, `r3 ⊑ r7 ⊑ r8`, `r8` transitive, so
//!   `C20 ⊑ ∃r8.C245` and `C20 ⊑ C137`. The unrelated range axiom moves the
//!   input off the EL path onto the Konclude-port bridge, whose saturation
//!   substituted C20's node by C1's although C20 triggers the binary
//!   implication `C20 ⊓ X → C137`; Konclude copies such nodes
//!   (`triggerImpHash`). KM 1.7.0 and 1.8.0 miss both subsumptions.
//! - `explain_nonminimal_declaration.ofn` (justification suite): the
//!   deletion search removed declarations, the input check made that
//!   non-monotone, and `km explain` returned a 10-axiom justification that
//!   strictly contains a 9-axiom one.
//! - `nominal_inverse_functional_self_loop_miss.ofn` (justification suite
//!   rerun, `fuzz-standard-fz4-m32_246`): `r` functional and inverse
//!   functional, `A ⊑ ∃r.{a}`, `C ⊑ ∃r⁻.A ⊓ ∃r⁻.D`, `r(a, a)`, so an
//!   instance of C is `a` and its two r-predecessors are `a` too:
//!   `C ⊑ A`, `C ⊑ D`. The Konclude-port bridge kept `a`'s ABox edge
//!   `r(a, a)` in the cached association while the class test gave `a` a new
//!   r⁻-successor, so `≤1 r⁻` at `a` saw one neighbour, not two. KM 1.6.5
//!   to 1.9.0 before the fix missed both subsumptions.
use std::path::PathBuf;
use std::process::{Command, Output};

fn fixture(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("fixtures")
        .join(name)
}

fn km(args: &[&str]) -> Output {
    let mut command = Command::new(env!("CARGO_BIN_EXE_km"));
    command.args(args);
    for (key, _) in std::env::vars() {
        if key.starts_with("KM_") {
            command.env_remove(key);
        }
    }
    command.env("KM_THREADS", "1").output().unwrap()
}

#[test]
fn transitive_existential_through_substituted_saturation_node() {
    let path = fixture("el_transitive_range_miss.ofn");
    // The answer depended on axiom order and was not deterministic for some
    // orders; repeat so a regression is caught with high probability.
    for _ in 0..5 {
        let output = km(&["classify", "--lines", path.to_str().unwrap()]);
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
        let lines = String::from_utf8_lossy(&output.stdout);
        for pair in ["SUB\t:C20\t:C137", "SUB\t:C133\t:C137"] {
            assert!(lines.lines().any(|line| line == pair), "missing {pair:?}:\n{lines}");
        }
    }
}

#[test]
fn explanation_never_returns_a_strict_superset_or_a_declaration() {
    let path = fixture("explain_nonminimal_declaration.ofn");
    let output = km(&[
        "explain",
        "--max-justifications",
        "10",
        path.to_str().unwrap(),
        "subclass",
        "http://ex.org/D",
        "http://ex.org/F",
    ]);
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(report["status"], "entailed");
    let sets: Vec<std::collections::BTreeSet<String>> = report["justifications"]
        .as_array()
        .unwrap()
        .iter()
        .map(|justification| {
            justification["axioms"]
                .as_array()
                .unwrap()
                .iter()
                .map(|axiom| axiom["functionalSyntax"].as_str().unwrap().to_string())
                .collect()
        })
        .collect();
    assert!(!sets.is_empty());
    for set in &sets {
        assert!(set.iter().all(|axiom| !axiom.starts_with("Declaration(")), "{set:?}");
    }
    for a in &sets {
        for b in &sets {
            assert!(a == b || !b.is_subset(a), "{b:?} is a strict subset of {a:?}");
        }
    }
    // The 9 logical axioms without SubClassOf(ObjectIntersectionOf(B D) F)
    // entail D ⊑ F; so does that axiom with them, so exactly one support.
    assert_eq!(sets.len(), 1, "{sets:?}");
    assert_eq!(sets[0].len(), 9);
}

#[test]
fn new_successor_of_cached_nominal_meets_its_abox_self_loop() {
    let path = fixture("nominal_inverse_functional_self_loop_miss.ofn");
    for route in [None, Some("ht_bridge")] {
        let mut args = vec!["classify", "--lines"];
        if let Some(route) = route {
            args.extend(["--route", route]);
        }
        args.push(path.to_str().unwrap());
        let output = km(&args);
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
        let lines = String::from_utf8_lossy(&output.stdout);
        for pair in ["SUB\t:C\t:A", "SUB\t:C\t:D"] {
            assert!(lines.lines().any(|line| line == pair), "{route:?}: missing {pair:?}:\n{lines}");
        }
        // Nothing else follows: A and D stay apart and below owl:Thing.
        assert!(!lines.lines().any(|line| line == "SUB\t:A\t:D" || line == "SUB\t:D\t:A"), "{lines}");
    }
}
