//! A symmetric property that is the super property of a chain.
//!
//! 2026-12-06, BioPortal OHD (and OBO `ohd`): `SymmetricObjectProperty(L)`
//! with `L o P -> L`. The tableau gives every property a separate inverse
//! role object, so `L` and its inverse are two equivalent roles. The chain
//! automaton compared roles by identity, did not recognise the inverse of
//! `L` as the super role in the inverted chain `P- o L- -> L-`, and skipped
//! it: `P-` alone counted as an `L` path. KM reported 415 satisfiable classes
//! of OHD as unsatisfiable; HermiT, JFact and Konclude report none.

use std::process::Command;

fn classify(axioms: &str) -> serde_json::Value {
    static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let n = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("km-symmetric-chain-{}-{n}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("input.ofn");
    // The two individuals select the tableau with nominals, as in OHD.
    std::fs::write(&path, format!(
        "Prefix(:=<urn:t#>)\nOntology(<urn:t>\n\
         Declaration(Class(:I)) Declaration(Class(:V)) Declaration(Class(:W)) Declaration(Class(:X))\n\
         Declaration(ObjectProperty(:L)) Declaration(ObjectProperty(:P)) Declaration(ObjectProperty(:M))\n\
         Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))\n\
         {axioms}\nDifferentIndividuals(:a :b)\n)\n")).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_km")).arg("classify").arg(&path).output().unwrap();
    std::fs::remove_dir_all(&dir).ok();
    assert!(output.status.success(), "stderr: {}", String::from_utf8_lossy(&output.stderr));
    serde_json::from_slice(&output.stdout).unwrap()
}

fn names(value: &serde_json::Value) -> Vec<String> {
    value.as_array().unwrap().iter().map(|v| v.to_string()).collect()
}

const RANGE: &str = "SubClassOf(owl:Thing ObjectAllValuesFrom(:L :I))";
const LEFT_CHAIN: &str = "SubObjectPropertyOf(ObjectPropertyChain(:L :P) :L)";
const RIGHT_CHAIN: &str = "SubObjectPropertyOf(ObjectPropertyChain(:P :L) :L)";
const OUTSIDE: &str = "SubClassOf(:V ObjectSomeValuesFrom(:P ObjectComplementOf(:I)))";

#[test]
fn a_chain_step_alone_is_not_a_path_of_the_symmetric_super_property() {
    for symmetric in [
        "SymmetricObjectProperty(:L)",
        "InverseObjectProperties(:L :L)",
        "SubObjectPropertyOf(ObjectInverseOf(:L) :L)",
        "InverseObjectProperties(:L :M) EquivalentObjectProperties(:L :M)",
        "InverseObjectProperties(:L :M) SubObjectPropertyOf(:M :L)",
    ] {
        for chain in [LEFT_CHAIN, RIGHT_CHAIN] {
            // No axiom forces an `L` edge: `V` has a `P` successor outside `I`
            // and nothing else follows.
            let answer = classify(&format!("{symmetric} {RANGE} {OUTSIDE} {chain}"));
            assert_eq!(answer["consistent"], true);
            assert!(names(&answer["unsatisfiable"]).is_empty(), "{symmetric} {chain}: {answer}");
            assert!(names(&answer["subsumptions"]).is_empty(), "{symmetric} {chain}: {answer}");
            assert_eq!(answer["dropped"], 0);
        }
        // The same with the restriction on the successor only.
        let answer = classify(&format!("{symmetric} SubClassOf(:W ObjectAllValuesFrom(:L :I)) \
            SubClassOf(:V ObjectSomeValuesFrom(:P ObjectIntersectionOf(:W ObjectComplementOf(:I)))) {LEFT_CHAIN}"));
        assert!(names(&answer["unsatisfiable"]).is_empty(), "{symmetric}: {answer}");
    }
}

#[test]
fn the_chain_still_reaches_what_it_must() {
    // v -P-> z -L-> w with `P o L -> L`: v L w, and L is symmetric, so w L v
    // and v is in I.
    let answer = classify(&format!("SymmetricObjectProperty(:L) {RANGE} \
        SubClassOf(:V ObjectSomeValuesFrom(:P ObjectSomeValuesFrom(:L :X))) {RIGHT_CHAIN}"));
    assert!(names(&answer["subsumptions"]).contains(&"[\":V\",\":I\"]".to_string()), "{answer}");
    // v -L-> z -P-> x with `L o P -> L`: v L x, so x is in I, and by symmetry
    // v is in I.
    let answer = classify(&format!("SymmetricObjectProperty(:L) {RANGE} \
        SubClassOf(:V ObjectSomeValuesFrom(:L ObjectSomeValuesFrom(:P :X))) \
        EquivalentClasses(:W ObjectSomeValuesFrom(:L ObjectSomeValuesFrom(:P ObjectComplementOf(:I)))) {LEFT_CHAIN}"));
    assert!(names(&answer["subsumptions"]).contains(&"[\":V\",\":I\"]".to_string()), "{answer}");
    assert_eq!(names(&answer["unsatisfiable"]), vec!["\":W\"".to_string()], "{answer}");
}
