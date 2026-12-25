//! A blocked node may not stand for its blocker when that puts two disjoint
//! roles on one pair of elements, or a self link on an irreflexive role
//! (completion/u19.rs, KM-SOUNDNESS-GATE[role-axiom-blocking]).
//!
//! Releases up to 2.1.2 tested only labels and number restrictions, as
//! Konclude does. With a nominal in the model the missing test accepted
//! graphs that no model has. The expected answers are proved in the comment
//! above each test.
use std::collections::BTreeSet;
use std::path::PathBuf;
use std::process::Command;

/// Runs `km classify --lines`; returns consistency and the `UNSAT` / `SUB` rows.
fn classify(name: &str, body: &str, env: &[(&str, &str)]) -> (bool, BTreeSet<String>) {
    let mut declarations = String::new();
    for class in ["A", "B", "C", "Q"] {
        declarations.push_str(&format!("Declaration(Class(:{class}))\n"));
    }
    for role in ["f", "g", "h", "r", "s", "t"] {
        declarations.push_str(&format!("Declaration(ObjectProperty(:{role}))\n"));
    }
    declarations.push_str("Declaration(NamedIndividual(:o))\n");
    static CALL: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let path = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!(
        "role_axiom_blocking_{}_{}_{name}.ofn",
        std::process::id(),
        CALL.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
    ));
    std::fs::write(
        &path,
        format!("Prefix(:=<http://ex.org/x#>)\nOntology(<http://ex.org/o>\n{declarations}{body}\n)\n"),
    )
    .unwrap();
    let mut command = Command::new(env!("CARGO_BIN_EXE_km"));
    for (key, _) in std::env::vars() {
        if key.starts_with("KM_") {
            command.env_remove(key);
        }
    }
    command.env("KM_THREADS", "1");
    for (key, value) in env {
        command.env(key, value);
    }
    let output = command.args(["classify", "--lines"]).arg(&path).output().unwrap();
    let _ = std::fs::remove_file(&path);
    assert!(
        output.status.success(),
        "{name} {env:?}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let text = String::from_utf8(output.stdout).unwrap();
    let consistent = text.lines().any(|line| line == "CONSISTENT 1");
    let rows = text
        .lines()
        .filter(|line| line.starts_with("UNSAT") || line.starts_with("SUB"))
        .map(|line| line.replace('\t', " ").replace(':', ""))
        .collect();
    (consistent, rows)
}

const CONFIGURATIONS: [&[(&str, &str)]; 4] = [
    &[],
    &[("KM_ROUTE", "ht_bridge")],
    &[("KM_ROUTE", "ht_bridge"), ("KM_HT_NO_SATURATION", "1")],
    &[("KM_ROUTE", "ht_bridge"), ("KM_HT_NO_SATCACHE", "1"), ("KM_HT_NO_SAT_EXP_CACHE", "1")],
];

fn expect(name: &str, body: &str, rows: &[&str]) {
    let rows: BTreeSet<String> = rows.iter().map(|row| row.to_string()).collect();
    for env in CONFIGURATIONS {
        assert_eq!(classify(name, body, env), (true, rows.clone()), "{name} {env:?}");
    }
}

fn expect_inconsistent(name: &str, body: &str) {
    for env in CONFIGURATIONS {
        assert!(!classify(name, body, env).0, "{name} {env:?}: reported consistent");
    }
}

/// `A` has the one element o. o in A gives o r y with y in B, y has an
/// f-predecessor in A, which is o: o f y and o r y. So A is empty, and B,
/// which needs an A, is empty.
#[test]
fn disjoint_roles_from_a_nominal_parent() {
    let axioms = "SubClassOf(:B ObjectSomeValuesFrom(ObjectInverseOf(:f) :A)) \
         SubClassOf(:A ObjectSomeValuesFrom(:r :B)) SubClassOf(:A ObjectOneOf(:o)) ";
    expect(
        "nominal_parent",
        &format!("{axioms} DisjointObjectProperties(:f :r)"),
        &["UNSAT A", "UNSAT B"],
    );
    expect("nominal_parent_free", axioms, &[]);
}

/// As above; the disjoint roles are super-roles of the asserted ones.
#[test]
fn disjoint_super_roles_from_a_nominal_parent() {
    expect(
        "nominal_parent_super",
        "DisjointObjectProperties(:f :r) SubObjectPropertyOf(:g :f) SubObjectPropertyOf(:h :r) \
         SubClassOf(:B ObjectSomeValuesFrom(ObjectInverseOf(:g) :A)) \
         SubClassOf(:A ObjectSomeValuesFrom(:h :B)) SubClassOf(:A ObjectOneOf(:o))",
        &["UNSAT A", "UNSAT B"],
    );
}

/// o r y with y in B, and y r x with x in A = {o}: o r y and y r o.
#[test]
fn asymmetric_role_through_a_nominal() {
    expect(
        "nominal_asymmetric",
        "AsymmetricObjectProperty(:r) SubClassOf(:B ObjectSomeValuesFrom(:r :A)) \
         SubClassOf(:A ObjectSomeValuesFrom(:r :B)) SubClassOf(:A ObjectOneOf(:o))",
        &["UNSAT A", "UNSAT B"],
    );
}

/// All elements outside B have the g-successor o and g is inverse functional:
/// there is at most one, e. For x in A outside B, x = e; some u outside C has
/// u f e, and u has an r-successor outside B, which is e: u f e and u r e.
/// So A is a subclass of B.
#[test]
fn disjoint_roles_to_one_counted_element() {
    expect(
        "counted_element",
        "DisjointObjectProperties(:f :r) InverseFunctionalObjectProperty(:g) \
         SubClassOf(:A ObjectSomeValuesFrom(ObjectInverseOf(:f) ObjectComplementOf(:C))) \
         SubClassOf(ObjectComplementOf(:C) ObjectSomeValuesFrom(:r ObjectComplementOf(:B))) \
         SubClassOf(:A ObjectSomeValuesFrom(:f ObjectComplementOf(:C))) \
         SubClassOf(ObjectComplementOf(:B) ObjectHasValue(:g :o))",
        &["SUB A B"],
    );
}

/// Every A is an s-successor of o, and o has at most `n`.
fn bounded(n: usize) -> String {
    format!(
        "SubClassOf(ObjectOneOf(:o) ObjectSomeValuesFrom(:s :A)) \
         SubClassOf(ObjectOneOf(:o) ObjectMaxCardinality({n} :s)) \
         SubClassOf(:A ObjectSomeValuesFrom(ObjectInverseOf(:s) ObjectOneOf(:o))) "
    )
}

/// o has an s-successor in A, so an unsatisfiable A makes the ontology
/// inconsistent. With one A, its r-successor in A is itself; with two A and an
/// asymmetric r, a r b and b r a (or a self link).
#[test]
fn bounded_class_with_a_cyclic_role() {
    let step = "SubClassOf(:A ObjectSomeValuesFrom(:r :A)) ";
    let one = bounded(1);
    let two = bounded(2);
    expect_inconsistent("one_irreflexive", &format!("{one}{step}IrreflexiveObjectProperty(:r)"));
    expect_inconsistent("one_asymmetric", &format!("{one}{step}AsymmetricObjectProperty(:r)"));
    expect_inconsistent("two_asymmetric", &format!("{two}{step}AsymmetricObjectProperty(:r)"));
    expect_inconsistent(
        "one_disjoint",
        &format!("{one}{step}SubClassOf(:A ObjectSomeValuesFrom(:f :A)) DisjointObjectProperties(:r :f)"),
    );
    // Satisfiable: a r a; and a r b, b r a with r irreflexive only.
    expect("one_free", &format!("{one}{step}"), &[]);
    expect("two_irreflexive", &format!("{two}{step}IrreflexiveObjectProperty(:r)"), &[]);
}

/// One A, which is both the r- and the f-successor of any B: B is empty.
#[test]
fn disjoint_roles_to_a_bounded_class() {
    expect(
        "bounded_target",
        &format!(
            "{}SubClassOf(:B ObjectSomeValuesFrom(:r :A)) SubClassOf(:B ObjectSomeValuesFrom(:f :A)) \
             DisjointObjectProperties(:r :f)",
            bounded(1)
        ),
        &["UNSAT B"],
    );
}

/// No nominal: the same patterns have infinite tree models.
#[test]
fn role_axioms_without_nominals_stay_satisfiable() {
    expect(
        "tree",
        "AsymmetricObjectProperty(:r) IrreflexiveObjectProperty(:g) DisjointObjectProperties(:f :r) \
         SubClassOf(:B ObjectSomeValuesFrom(ObjectInverseOf(:f) :A)) \
         SubClassOf(:A ObjectSomeValuesFrom(:r :B)) SubClassOf(:A ObjectSomeValuesFrom(:g :A))",
        &[],
    );
}

/// Not a defect; HermiT 1.4.5 misses this one. Take x in Q outside C. x r y,
/// z r y with z in B, and y is in B because x is not in C. z t w with w in A
/// puts z in C. If u f z with u outside C, then u t w by the chain and u is in
/// C. Otherwise z has an r-successor outside B, which is y as r is functional.
#[test]
fn chain_and_functional_role_entail_a_subsumption() {
    expect(
        "chain",
        "SubObjectPropertyOf(ObjectPropertyChain(:f :t) :t) SubObjectPropertyOf(:f :t) \
         FunctionalObjectProperty(:r) SubClassOf(:B ObjectSomeValuesFrom(:t :A)) \
         SubClassOf(:A ObjectAllValuesFrom(ObjectInverseOf(:t) :C)) \
         SubClassOf(:C ObjectUnionOf(ObjectSomeValuesFrom(ObjectInverseOf(:f) ObjectComplementOf(:C)) \
         ObjectSomeValuesFrom(:r ObjectComplementOf(:B)))) \
         SubClassOf(ObjectSomeValuesFrom(:r ObjectComplementOf(:B)) :C) \
         SubClassOf(:Q ObjectSomeValuesFrom(:r ObjectSomeValuesFrom(ObjectInverseOf(:r) :B)))",
        &["SUB B C", "SUB Q C"],
    );
}
