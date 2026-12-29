//! Reviewer finding F1 of the 2.1.5 work, a wrong answer of every release up
//! to 2.1.4 on every route: the operands of `DisjointClasses` and
//! `DisjointUnion` were simplified first and repeated ones removed afterwards,
//! so two DIFFERENT operands with the same simplified form counted as one and
//! their disjointness was lost. `DisjointClasses(A ObjectIntersectionOf(A
//! owl:Thing))` makes `A` unsatisfiable (two operands with the members of `A`
//! are disjoint); KM said satisfiable.
//!
//! Each expected answer is derived by hand in the comment of its case; HermiT
//! and Konclude give the same (reviewer cases p01, p02, p06, p11, p14 and,
//! for the unchanged answers, p03, p04, p07).
use std::collections::BTreeSet;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};

static NEXT: AtomicUsize = AtomicUsize::new(0);

/// (consistent, unsatisfiable classes, subsumptions), or `None` when KM refuses.
type Answer = (bool, BTreeSet<String>, BTreeSet<(String, String)>);

fn classify(axioms: &str, settings: &[(&str, &str)]) -> Option<Answer> {
    let text = format!(
        "Prefix(:=<http://ex.org/>)\nPrefix(owl:=<http://www.w3.org/2002/07/owl#>)\nOntology(<http://ex.org/t>\n\
         Declaration(Class(:A))\nDeclaration(Class(:B))\nDeclaration(Class(:C))\nDeclaration(Class(:D))\n\
         Declaration(ObjectProperty(:r))\n{axioms}\n)\n"
    );
    let path: PathBuf = std::env::temp_dir().join(format!(
        "km-disjoint-operands-{}-{}.ofn",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    std::fs::write(&path, text).unwrap();
    let mut command = Command::new(env!("CARGO_BIN_EXE_km"));
    for (key, _) in std::env::vars_os() {
        if key.to_string_lossy().starts_with("KM_") {
            command.env_remove(key);
        }
    }
    command.env("KM_THREADS", "1").envs(settings.iter().copied());
    let out = command.args(["classify", "--lines"]).arg(&path).stdin(Stdio::null()).output().unwrap();
    let _ = std::fs::remove_file(&path);
    if !out.status.success() {
        return None;
    }
    let stdout = String::from_utf8(out.stdout).unwrap();
    let (mut consistent, mut unsat, mut subs) = (None, BTreeSet::new(), BTreeSet::new());
    for line in stdout.lines() {
        let fields: Vec<&str> = line.split('\t').collect();
        let short = |name: &str| name.trim_start_matches(':').to_string();
        match fields.as_slice() {
            ["CONSISTENT 1"] => consistent = Some(true),
            ["CONSISTENT 0"] => consistent = Some(false),
            ["DROPPED 0"] => {}
            [dropped] if dropped.starts_with("DROPPED") => panic!("{dropped} for {axioms}"),
            ["UNSAT", class] => drop(unsat.insert(short(class))),
            ["SUB", sub, sup] => drop(subs.insert((short(sub), short(sup)))),
            _ => {}
        }
    }
    Some((consistent.expect("a CONSISTENT line"), unsat, subs))
}

/// Every route answers; the method for very large ontologies may refuse an
/// input but may not answer differently.
fn on_every_route(axioms: &str, consistent: bool, unsat: &[&str], subs: &[(&str, &str)]) {
    let expected: Answer = (
        consistent,
        unsat.iter().map(|c| c.to_string()).collect(),
        subs.iter().map(|(a, b)| (a.to_string(), b.to_string())).collect(),
    );
    for route in [None, Some("cb_plain1"), Some("ht_bridge"), Some("certified_nominals")] {
        let settings: Vec<(&str, &str)> = route.iter().map(|r| ("KM_ROUTE", *r)).collect();
        let answer = classify(axioms, &settings);
        assert_eq!(answer.as_ref(), Some(&expected), "route {route:?}: {axioms}");
    }
    for settings in [[("KM_HORN_CONTEXTS", "only")], [("KM_LARGE_HANDOFF_TEST", "1")]] {
        if let Some(answer) = classify(axioms, &settings) {
            assert_eq!(answer, expected, "{settings:?}: {axioms}");
        } else {
            assert_eq!(settings[0].0, "KM_HORN_CONTEXTS", "the default route refused {axioms}");
        }
    }
}

/// Two different operands with the same members are disjoint, so they have no
/// members. `B` stays satisfiable and is disjoint from `A` (which shows only
/// as `A` unsatisfiable).
#[test]
fn different_operands_with_the_same_members_are_empty() {
    for other in [
        "ObjectIntersectionOf(:A owl:Thing)", // p01
        "ObjectUnionOf(:A owl:Nothing)",      // p02
        "ObjectIntersectionOf(:A :A)",        // p11
        "ObjectUnionOf(:A :A)",
        "ObjectIntersectionOf(owl:Thing ObjectUnionOf(owl:Nothing :A))",
    ] {
        on_every_route(&format!("DisjointClasses(:A {other} :B)"), true, &["A"], &[]);
        on_every_route(&format!("DisjointClasses({other} :A)"), true, &["A"], &[]);
        // C below A: unsatisfiable with it.
        on_every_route(&format!("DisjointClasses(:B {other} :A)\nSubClassOf(:C :A)"), true, &["A", "C"], &[]);
    }
}

/// p06: `D` is the union of `A` and of an operand with the members of `A`, and
/// the two are disjoint: `A` is empty, and so is `D`.
#[test]
fn disjoint_union_of_a_class_with_itself_written_differently() {
    on_every_route("DisjointUnion(:D :A ObjectIntersectionOf(:A owl:Thing))", true, &["A", "D"], &[]);
    // With B as a third operand D is B: A empty, B and D equivalent.
    on_every_route(
        "DisjointUnion(:D :A ObjectUnionOf(:A owl:Nothing) :B)",
        true,
        &["A"],
        &[("B", "D"), ("D", "B")],
    );
}

/// p14: `A` is empty and has the member `i`: inconsistent.
#[test]
fn a_member_of_the_empty_class_is_an_inconsistency() {
    let axioms = "Declaration(NamedIndividual(:i))\nDisjointClasses(:A ObjectIntersectionOf(:A owl:Thing) :B)\nClassAssertion(:A :i)";
    for settings in [vec![], vec![("KM_ROUTE", "ht_bridge")], vec![("KM_ROUTE", "certified_nominals")]] {
        let answer = classify(axioms, &settings).unwrap_or_else(|| panic!("refused with {settings:?}"));
        assert!(!answer.0, "{settings:?}: consistent");
    }
    // The method may refuse; it may not say consistent.
    for settings in [[("KM_HORN_CONTEXTS", "only")], [("KM_HORN_CONTEXTS", "1")]] {
        if let Some(answer) = classify(axioms, &settings) {
            assert!(!answer.0, "{settings:?}: consistent");
        }
    }
}

/// The same expression written again is one operand, as before (p03, p04,
/// p07): the operands of an intersection or union form a set, a name is the
/// same name in any spelling, a cardinality without a class is the one with
/// `owl:Thing`. Nothing is unsatisfiable.
#[test]
fn the_same_operand_again_is_one_operand() {
    for axioms in [
        "DisjointClasses(:B :A :A)",
        "DisjointClasses(:B :A <http://ex.org/A>)",
        "DisjointClasses(:B ObjectIntersectionOf(:A :C) ObjectIntersectionOf(:C :A))",
        "DisjointClasses(:B ObjectUnionOf(:A :C) ObjectUnionOf(:C :A :C))",
        "DisjointClasses(:B ObjectSomeValuesFrom(:r :A) ObjectSomeValuesFrom(:r :A))",
        "DisjointClasses(:B ObjectMinCardinality(1 :r) ObjectMinCardinality(1 :r owl:Thing))",
    ] {
        on_every_route(axioms, true, &[], &[]);
    }
    on_every_route("DisjointUnion(:D :A :B :B)", true, &[], &[("A", "D"), ("B", "D")]);
}
