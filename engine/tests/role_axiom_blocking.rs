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
    classify_within(name, body, env, 1800)
}

/// As `classify`; stops the program and fails after `seconds`.
fn classify_within(
    name: &str,
    body: &str,
    env: &[(&str, &str)],
    seconds: u64,
) -> (bool, BTreeSet<String>) {
    let mut declarations = String::new();
    for class in ["A", "B", "C", "Q", "A0", "A1", "A2", "A3", "Q1", "M", "N", "W"] {
        declarations.push_str(&format!("Declaration(Class(:{class}))\n"));
    }
    for role in ["f", "g", "h", "r", "s", "t"] {
        declarations.push_str(&format!("Declaration(ObjectProperty(:{role}))\n"));
    }
    for individual in ["o", "a", "b", "c"] {
        declarations.push_str(&format!("Declaration(NamedIndividual(:{individual}))\n"));
    }
    static CALL: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let path = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!(
        "role_axiom_blocking_{}_{}_{name}.ofn",
        std::process::id(),
        CALL.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
    ));
    std::fs::write(
        &path,
        format!("Prefix(:=<http://ex.org/x#>)\nPrefix(owl:=<http://www.w3.org/2002/07/owl#>)\nOntology(<http://ex.org/o>\n{declarations}{body}\n)\n"),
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
    let mut child = command
        .args(["classify", "--lines"])
        .arg(&path)
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    // The output of these inputs is a few lines, so the pipes do not fill up.
    let end = std::time::Instant::now() + std::time::Duration::from_secs(seconds);
    while child.try_wait().unwrap().is_none() {
        if std::time::Instant::now() > end {
            let _ = child.kill();
            let _ = child.wait();
            panic!("{name} {env:?}: no answer after {seconds} s");
        }
        std::thread::sleep(std::time::Duration::from_millis(5));
    }
    let output = child.wait_with_output().unwrap();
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

/// x in M outside W has an s-successor in M; its only s-successor is a, so a is
/// in M. a has an r-predecessor z in M, and z s a: r and s are disjoint.
#[test]
fn nominal_successor_is_the_disjoint_predecessor() {
    expect(
        "x100199",
        "DisjointObjectProperties(:r :s)
         SubClassOf(:M ObjectSomeValuesFrom(ObjectInverseOf(:r) :M))
         SubClassOf(ObjectComplementOf(:W) ObjectSomeValuesFrom(:s :M))
         SubClassOf(:M ObjectIntersectionOf(ObjectSomeValuesFrom(:s ObjectOneOf(:a)) ObjectMaxCardinality(1 :s) ObjectAllValuesFrom(:s ObjectUnionOf(ObjectComplementOf(:N) ObjectComplementOf(:W)))))",
        &["SUB M W"],
    );
}

/// A2 is empty. Let x be in A2. x in A0 is in A1 and not in A3; it has
/// r-successors y outside A3 and z in A2, y forces z outside A1, so z is in A0
/// (axiom 4) and in A1: clash. Otherwise x = b in A1; its r-successor y outside
/// A3 is outside A1, so in A0, and y has an r-successor in A2, which is b. b
/// is an r-predecessor of y in A0, so b has an f-predecessor w outside A1, and
/// w has a g-successor in A2, again b: f and g are disjoint.
/// As A2 is empty, every element is in A1 (axiom 1) and in A3 (outside A3 it
/// would need an r-successor in A2), so every class is below both.
#[test]
fn two_disjoint_links_from_a_merged_node() {
    expect(
        "N3384",
        "SubClassOf(ObjectComplementOf(:A1) ObjectSomeValuesFrom(:g :A2))
         DisjointObjectProperties(:g :f)
         SubClassOf(ObjectIntersectionOf(:A0 :A2) ObjectIntersectionOf(:A1 ObjectComplementOf(:A3)))
         EquivalentClasses(ObjectComplementOf(:A0) ObjectIntersectionOf(:A1 ObjectOneOf(:b)))
         SubClassOf(:A2 ObjectSomeValuesFrom(:r ObjectComplementOf(:A3)))
         SubClassOf(:A0 ObjectAllValuesFrom(ObjectInverseOf(:r) ObjectSomeValuesFrom(ObjectInverseOf(:f) ObjectComplementOf(:A1))))
         SubClassOf(ObjectComplementOf(:A3) ObjectSomeValuesFrom(:r :A2))
         SubClassOf(ObjectComplementOf(:A3) ObjectAllValuesFrom(ObjectInverseOf(:r) ObjectAllValuesFrom(:r ObjectComplementOf(:A1))))",
        &[
            "UNSAT A2",
            "SUB A0 A1",
            "SUB A0 A3",
            "SUB A1 A3",
            "SUB A3 A1",
            "SUB A A1",
            "SUB A A3",
            "SUB B A1",
            "SUB B A3",
            "SUB C A1",
            "SUB C A3",
            "SUB M A1",
            "SUB M A3",
            "SUB N A1",
            "SUB N A3",
            "SUB Q A1",
            "SUB Q A3",
            "SUB Q1 A1",
            "SUB Q1 A3",
            "SUB W A1",
            "SUB W A3",
        ],
    );
}

/// No element of A0 has an f-predecessor (last axiom), so every f-successor is
/// a or b. Take x in Q1 outside A2: x is outside A3 and has an f-predecessor,
/// so x is a or b, and its f-successor z in A3 is the other one. x has a
/// g-successor in A1, which has an f-predecessor and is not z: it is x, so x
/// is in A1. So some p outside A3 has p f x; also p f z. If p is outside A2, it
/// has a g-successor in A1, which is x or z: clash. If p is in A2, it is an
/// f-successor, outside A3, so p = x, which is outside A2.
#[test]
fn counted_f_successors() {
    expect(
        "N105729",
        "SubClassOf(ObjectComplementOf(:A2) ObjectSomeValuesFrom(:g :A1))
         SubClassOf(:A2 ObjectSomeValuesFrom(ObjectInverseOf(:f) :A0))
         SubClassOf(:A2 ObjectUnionOf(ObjectAllValuesFrom(ObjectInverseOf(:f) :A1) ObjectOneOf(:c :a) :A1))
         SubClassOf(:A1 ObjectSomeValuesFrom(ObjectInverseOf(:f) ObjectComplementOf(:A3)))
         SubClassOf(ObjectComplementOf(:A3) ObjectIntersectionOf(ObjectSomeValuesFrom(:f :A3) ObjectSomeValuesFrom(:g :A3)))
         SubClassOf(ObjectComplementOf(:A0) ObjectOneOf(:a :b))
         DisjointObjectProperties(:g :f)
         SubClassOf(:Q1 ObjectIntersectionOf(ObjectSomeValuesFrom(ObjectInverseOf(:f) :A2) ObjectComplementOf(:A3)))
         SubClassOf(:A0 ObjectAllValuesFrom(ObjectInverseOf(:f) ObjectAllValuesFrom(:f ObjectComplementOf(:A0))))",
        &["SUB Q1 A2"],
    );
}

/// (i) An element with an f-successor has a g-predecessor outside A0 and an
/// r-predecessor outside A3, and its f-successors are all c.
/// (ii) If p r q with q outside A1, some u outside A3 has u f p; u has
/// f-successors, so p = c.
/// Take x in A3 outside A2. It has an f-successor outside A1, which is c, so A1
/// has at most the element a. x r y with y outside A0, so every r-successor of
/// x is outside A3. If y is outside A1, x = c by (ii), and the r-predecessor of
/// c from (i) is c by (ii): c r c puts x = c outside A3, clash. So y = a, a is
/// outside A0 and A3, and x is not a, so x is outside A1. The r-predecessor of
/// x from (i) is c by (ii): c r x, and c is outside A3. a, outside A3, has an
/// f-successor, so e g a with e outside A0, and e r z with z outside A2. If z is
/// in A1, z = a: e g a and e r a clash. Otherwise e = c by (ii), so c is outside
/// A0. c, outside A3, has an f-successor, and its r-predecessor from (i) is c:
/// c r c, so every r-successor of c is outside A3, but c r x.
#[test]
fn disjoint_roles_and_one_of_three() {
    expect(
        "N258",
        "SubClassOf(ObjectSomeValuesFrom(:f owl:Thing) ObjectSomeValuesFrom(ObjectInverseOf(:g) ObjectComplementOf(:A0)))
         SubClassOf(ObjectComplementOf(:A1) ObjectAllValuesFrom(ObjectInverseOf(:r) ObjectSomeValuesFrom(ObjectInverseOf(:f) ObjectComplementOf(:A3))))
         SubClassOf(ObjectComplementOf(:A2) ObjectSomeValuesFrom(:f ObjectComplementOf(:A1)))
         SubClassOf(ObjectComplementOf(:A2) ObjectSomeValuesFrom(ObjectInverseOf(:g) ObjectComplementOf(:A3)))
         SubClassOf(ObjectComplementOf(:A0) ObjectAllValuesFrom(ObjectInverseOf(:r) ObjectAllValuesFrom(:r ObjectComplementOf(:A3))))
         SubClassOf(ObjectComplementOf(:A0) ObjectSomeValuesFrom(:r ObjectComplementOf(:A2)))
         SubClassOf(ObjectComplementOf(:A2) ObjectSomeValuesFrom(:r ObjectComplementOf(:A0)))
         SubClassOf(ObjectComplementOf(:A3) ObjectSomeValuesFrom(:f ObjectComplementOf(:A1)))
         SubClassOf(ObjectSomeValuesFrom(:f owl:Thing) ObjectSomeValuesFrom(ObjectInverseOf(:r) ObjectComplementOf(:A3)))
         DisjointObjectProperties(:g :r)
         SubClassOf(:A1 ObjectUnionOf(ObjectSomeValuesFrom(ObjectInverseOf(:g) ObjectComplementOf(:A0)) ObjectOneOf(:a :b)))
         SubClassOf(:A1 ObjectOneOf(:c :a))
         SubClassOf(ObjectSomeValuesFrom(ObjectInverseOf(:g) ObjectComplementOf(:A0)) ObjectAllValuesFrom(:f ObjectOneOf(:c)))",
        &["SUB A3 A2"],
    );
}

/// Inconsistent. There are at most three elements (o has three s-successors
/// and everything is one). g has no loop and no pair in both directions, and
/// every element has a g-successor and a g-predecessor, so g is a cycle of
/// three. The predecessor of b has b as its only g-successor, so b is in A0.
///
/// The second disjointness axiom on one pair of nodes erased the record of
/// the first (process/distinct.rs), and a g self link was accepted.
#[test]
fn two_disjointness_axioms_on_one_pair() {
    expect_inconsistent(
        "two_axioms",
        "SubClassOf(owl:Thing ObjectSomeValuesFrom(ObjectInverseOf(:s) ObjectOneOf(:o)))
         SubClassOf(ObjectOneOf(:o) ObjectMaxCardinality(3 :s))
         AsymmetricObjectProperty(:g)
         SubClassOf(owl:Thing ObjectSomeValuesFrom(:g :A0))
         SubClassOf(owl:Thing ObjectSomeValuesFrom(ObjectInverseOf(:g) :A1))
         SubClassOf(owl:Thing ObjectHasValue(:r :a))
         DisjointObjectProperties(:r ObjectInverseOf(:h))
         ClassAssertion(ObjectComplementOf(:A0) :b)",
    );
}

/// A1 and A0 are equal. A1 below A0: let y be in A1, so y f z. If y is not in
/// A0, its t-predecessors are in A1; z t y, and with it every r-predecessor of
/// z has a t-link to y, but z has an r-predecessor outside A1. A0 below A1: o
/// has two s-successors, so A0 has at most two elements, and A1 is not empty.
/// With an element of A0 outside A1, A1 has one element. It has an
/// f-predecessor in A1, which is itself, but f is irreflexive.
///
/// The only f-predecessor of a nominal was pruned in a merge elsewhere, and
/// the nominal's restriction was not applied again.
#[test]
fn pruned_witness_of_a_nominal() {
    expect(
        "pruned_witness",
        "SubClassOf(:A0 ObjectSomeValuesFrom(ObjectInverseOf(:s) ObjectOneOf(:o)))
         SubClassOf(:A0 ObjectMaxCardinality(1 ObjectInverseOf(:g)))
         SubClassOf(ObjectOneOf(:o) ObjectMaxCardinality(2 :s))
         SubClassOf(ObjectComplementOf(:A0) ObjectAllValuesFrom(ObjectInverseOf(:t) :A1))
         SubClassOf(:A1 ObjectSomeValuesFrom(:f :A0))
         SubClassOf(ObjectHasValue(ObjectInverseOf(:h) :a) ObjectMaxCardinality(1 ObjectInverseOf(:h)))
         IrreflexiveObjectProperty(:f)
         SubClassOf(owl:Thing ObjectSomeValuesFrom(ObjectInverseOf(:r) ObjectComplementOf(:A1)))
         SubObjectPropertyOf(ObjectPropertyChain(:r :t) :t)
         SubObjectPropertyOf(ObjectInverseOf(:f) :t)
         SubClassOf(owl:Thing ObjectSomeValuesFrom(ObjectInverseOf(:f) :A1))
         SubClassOf(ObjectComplementOf(:A0) ObjectSomeValuesFrom(:g :A0))",
        &["SUB A0 A1", "SUB A1 A0"],
    );
}

/// Every class is below Q, nothing else is entailed.
fn expect_all_below_q(name: &str, body: &str) {
    expect(
        name,
        body,
        &[
            "SUB A Q", "SUB B Q", "SUB C Q", "SUB A0 Q", "SUB A1 Q", "SUB A2 Q", "SUB A3 Q",
            "SUB Q1 Q", "SUB M Q", "SUB N Q", "SUB W Q",
        ],
    );
}

/// Inconsistent. Some element is in A1: any element is in A0 or not, and
/// either way needs one. o has one s-successor, so A0 has one element x. Every
/// element of A1 has a g-link to x, and x has one g-predecessor, so A1 has one
/// element e. Its r-successor in A1 is e, but r is asymmetric.
///
/// The blocker's g-successor merges into the nominal after the blocks were
/// accepted, and only then does the nominal count the blocker.
#[test]
fn nominal_counts_the_blocker_after_the_block() {
    expect_inconsistent(
        "late_count",
        "SubClassOf(:A1 ObjectSomeValuesFrom(:r :A1))
         SubClassOf(ObjectOneOf(:o) ObjectMaxCardinality(1 :s))
         SubClassOf(:A1 ObjectSomeValuesFrom(:g ObjectComplementOf(:A1)))
         SubClassOf(:A0 ObjectSomeValuesFrom(ObjectInverseOf(:s) ObjectOneOf(:o)))
         AsymmetricObjectProperty(:r)
         SubClassOf(:A1 ObjectSomeValuesFrom(:g :A0))
         SubClassOf(:A0 ObjectSomeValuesFrom(ObjectInverseOf(:g) :A1))
         SubClassOf(:A0 ObjectMaxCardinality(1 ObjectInverseOf(:g)))
         SubClassOf(ObjectComplementOf(:A0) ObjectSomeValuesFrom(:f :A1))",
    );
}

/// Every element has an s-link to o, which has at most two such neighbours.
/// So there are at most two elements, and every element has at most two
/// f-successors.
///
/// Counted successors that share one blocker need a copy of it each; the
/// nominal has no room for the copies.
#[test]
fn counted_successors_with_one_blocker() {
    expect_all_below_q(
        "shared_blocker",
        "SubClassOf(owl:Thing ObjectSomeValuesFrom(:s ObjectOneOf(:o)))
         SubClassOf(ObjectOneOf(:o) ObjectMaxCardinality(2 ObjectInverseOf(:s)))
         SubClassOf(ObjectOneOf(:o) ObjectSomeValuesFrom(ObjectInverseOf(:s) :C))
         SubClassOf(owl:Thing ObjectSomeValuesFrom(ObjectInverseOf(:f) :B))
         SubClassOf(ObjectMaxCardinality(2 :f) :Q)",
    );
}

/// As above with at most three elements; h has no loop, so every element has
/// at most two h-successors.
#[test]
fn counted_successors_over_an_asymmetric_role() {
    expect_all_below_q(
        "shared_blocker_asymmetric",
        "SubClassOf(owl:Thing ObjectSomeValuesFrom(:s ObjectOneOf(:o)))
         SubClassOf(ObjectOneOf(:o) ObjectSomeValuesFrom(ObjectInverseOf(:s) :A0))
         SubClassOf(ObjectComplementOf(:A0) ObjectIntersectionOf(ObjectSomeValuesFrom(ObjectInverseOf(:g) :A0) ObjectHasValue(:h :o)))
         SubClassOf(ObjectOneOf(:o) ObjectMaxCardinality(3 ObjectInverseOf(:s)))
         AsymmetricObjectProperty(:h)
         EquivalentClasses(:Q ObjectMaxCardinality(2 :h))",
    );
}

/// Every class is unsatisfiable. A0 has at most one element x, the only
/// s-successor of o. Every element of A1 has an h-link, so a g-link, to x,
/// and x has one g-predecessor, so A1 has at most one element. Its
/// r-successor in A1 is itself, but r is asymmetric: A1 is empty. A0 needs a
/// g-predecessor in A1.
///
/// The blocker is a child of the nominal x and has a second link to it,
/// because its own h-successor merged into x. The blocking test took the
/// second link as proof that no restriction of x counts the blocker.
#[test]
fn child_of_a_nominal_with_a_second_link_to_it() {
    expect(
        "second_link",
        "SubClassOf(:A0 ObjectMaxCardinality(1 ObjectInverseOf(:g)))
         SubClassOf(:A1 ObjectSomeValuesFrom(:r :A1))
         SubObjectPropertyOf(:h :g)
         AsymmetricObjectProperty(:r)
         SubClassOf(:A0 ObjectSomeValuesFrom(ObjectInverseOf(:s) ObjectOneOf(:o)))
         SubClassOf(:A0 ObjectSomeValuesFrom(ObjectInverseOf(:g) :A1))
         SubClassOf(:A1 ObjectSomeValuesFrom(:h :A0))
         SubClassOf(ObjectOneOf(:o) ObjectMaxCardinality(1 :s))",
        &["UNSAT A0", "UNSAT A1"],
    );
}

/// A and B are equivalent. An element x of A has an r-successor y in B. o has
/// an r-link to everything, so to y, and o is in A. Then o has one
/// r-successor, so there is one element and x = y.
///
/// The r-successor of o in B merged into its own neighbour, and o, whose
/// restriction had used it as witness, did not make another.
#[test]
fn nominal_with_a_late_number_limit() {
    expect(
        "late_limit",
        "SubClassOf(:A ObjectMaxCardinality(1 :r))
         SubClassOf(owl:Thing ObjectHasValue(ObjectInverseOf(:r) :o))
         EquivalentClasses(:A ObjectSomeValuesFrom(:r :B))",
        &["SUB A B", "SUB B A"],
    );
}

/// r is inverse functional and a has no r-predecessor, so the r-chain that
/// starts at a never returns: it has infinitely many elements. All are in C
/// and have an s-link to o. Q wants an o with at most three of them.
///
/// The consistency graph has no Q, and one of its blocks makes the chain
/// finite. In the job for Q that block is no longer allowed. The NN-rule would
/// hide this, so it is off; the check compares each skipped block test with
/// the full test and aborts on a difference.
#[test]
fn limit_on_a_nominal_of_the_kept_graph() {
    let body = "ClassAssertion(:C :a)
         SubClassOf(:C ObjectSomeValuesFrom(:r :C))
         SubClassOf(:C ObjectSomeValuesFrom(:s ObjectOneOf(:o)))
         InverseFunctionalObjectProperty(:r)
         SubClassOf(ObjectOneOf(:a) ObjectAllValuesFrom(ObjectInverseOf(:r) owl:Nothing))
         SubClassOf(:Q ObjectSomeValuesFrom(:t ObjectIntersectionOf(ObjectOneOf(:o) ObjectMaxCardinality(3 ObjectInverseOf(:s)))))";
    expect("kept_graph", body, &["UNSAT Q"]);
    let env = [
        ("KM_ROUTE", "ht_bridge"),
        ("KM_HT_NO_NN_RULE", "1"),
        ("KM_HT_VERIFY_BASE_BLOCKS", "1"),
    ];
    let rows: BTreeSet<String> = ["UNSAT Q".to_string()].into();
    assert_eq!(classify("kept_graph_check", body, &env), (true, rows));
}

/// The first four inputs below have answers in milliseconds. A number restriction
/// of a nominal waits for a merge. A block that is refused while it waits lets
/// the chain next to the nominal grow, and the rules that grow it come first:
/// the merge never happened and the search did not end. The time limit is far
/// above the time needed.
fn expect_soon(name: &str, body: &str, rows: &[&str]) {
    let rows: BTreeSet<String> = rows.iter().map(|row| row.to_string()).collect();
    for env in CONFIGURATIONS {
        assert_eq!(classify_within(name, body, env, 60), (true, rows.clone()), "{name} {env:?}");
    }
}

/// s is inverse functional, so all elements of A that have an s-link to b are
/// one element x, and x is its own s-predecessor in A. The assertions make b
/// and c equal. The model with x = b is a model with A not empty.
#[test]
fn search_ends_with_a_chain_of_predecessors() {
    expect_soon(
        "chain_of_predecessors",
        "SubClassOf(:B ObjectSomeValuesFrom(ObjectInverseOf(:s) ObjectOneOf(:c)))
         SubClassOf(:A ObjectMaxCardinality(1 :s :A))
         SubClassOf(:A ObjectSomeValuesFrom(ObjectInverseOf(:s) :A))
         ObjectPropertyAssertion(:s :b :a)
         SubClassOf(:A ObjectSomeValuesFrom(:s ObjectOneOf(:b)))
         InverseFunctionalObjectProperty(:s)
         ClassAssertion(:B :a)",
        &[],
    );
}

/// a is an r-successor of each element of A, so it has one r-predecessor and A
/// has at most one element x, with r from x to x and to a. With x = a this is
/// a model with A not empty. t is functional, so a and o are equal.
#[test]
fn search_ends_with_a_limit_from_a_universal_restriction() {
    expect_soon(
        "limit_from_universal",
        "SubClassOf(:A ObjectSomeValuesFrom(:r :A))
         SubClassOf(:A ObjectAllValuesFrom(:r ObjectMaxCardinality(1 ObjectInverseOf(:r) owl:Thing)))
         SubClassOf(:A ObjectSomeValuesFrom(:r ObjectOneOf(:a)))
         FunctionalObjectProperty(:t)
         SubClassOf(:B ObjectSomeValuesFrom(:t ObjectOneOf(:o)))
         ObjectPropertyAssertion(:t :c :a)
         ClassAssertion(:B :c)",
        &[],
    );
}

/// a is in C, so it has an s-link to itself, and s is inverse functional: c
/// and every element of B, which all have an s-link to a, are a. So B is
/// below C, and below A because an element of B has an s-link to a in A.
#[test]
fn search_ends_with_a_nominal_that_is_its_own_predecessor() {
    expect_soon(
        "own_predecessor",
        "ClassAssertion(:C :a)
         SubClassOf(:B ObjectSomeValuesFrom(:s :B))
         InverseFunctionalObjectProperty(:s)
         ObjectPropertyAssertion(:s :c :a)
         SubClassOf(:B ObjectSomeValuesFrom(:s ObjectIntersectionOf(ObjectOneOf(:a) :A)))
         SubClassOf(:C ObjectSomeValuesFrom(ObjectInverseOf(:s) ObjectOneOf(:a)))",
        &["SUB B A", "SUB B C"],
    );
}

/// Every element of A has an r-link to b and r is inverse functional, so A has
/// at most one element, its own s-successor. t is functional, so b and o are
/// equal.
#[test]
fn search_ends_with_two_inverse_functional_roles() {
    expect_soon(
        "two_inverse_functional",
        "SubClassOf(:A ObjectSomeValuesFrom(:s :A))
         SubClassOf(:A ObjectSomeValuesFrom(:r ObjectOneOf(:b)))
         ClassAssertion(:B :b)
         ObjectPropertyAssertion(:t :b :b)
         SubClassOf(:B ObjectSomeValuesFrom(:t ObjectOneOf(:o)))
         FunctionalObjectProperty(:t)
         InverseFunctionalObjectProperty(:s)
         InverseFunctionalObjectProperty(:r)",
        &[],
    );
}

/// x in A has an s-successor y, and s is the inverse of r, so x is a
/// t-successor of itself and in B. B is below A by an axiom. One element o
/// with all classes and roles is a model with A not empty.
///
/// Each element of the chain of s-successors can choose Q and then has an
/// r-link to o, so o in A counts it as a witness of its own restriction. The
/// former test refused every block that removes a witness, although o has
/// others, and the chain grew for ever.
#[test]
fn search_ends_with_a_nominal_that_has_other_witnesses() {
    expect_soon(
        "other_witnesses",
        "SubClassOf(:A ObjectSomeValuesFrom(:s owl:Thing))
         SubObjectPropertyOf(ObjectPropertyChain(:s :r) :t)
         SubClassOf(ObjectComplementOf(:Q) :N)
         SubObjectPropertyOf(:f :r)
         SubClassOf(ObjectSomeValuesFrom(:t :C) :A)
         SubObjectPropertyOf(ObjectPropertyChain(:t ObjectInverseOf(:r)) :t)
         SubClassOf(:Q ObjectSomeValuesFrom(:f ObjectOneOf(:o)))
         InverseObjectProperties(:r :s)
         SubClassOf(:A ObjectAllValuesFrom(:t :B))
         SubClassOf(:B :A)
         SubObjectPropertyOf(ObjectPropertyChain(:s :t) :t)",
        &["SUB A B", "SUB B A"],
    );
}

/// The input from which the one above was reduced. A and B are equal as above.
/// x in C is in Q or not. In Q, it has an f-predecessor p, so x s p r x makes x
/// a t-successor of itself, in C: x is in A. Not in Q, it has an f-successor z;
/// z s x r z gives z t z, and with t after s z t x: z is in A, so x is in B.
/// W is a. b is in C, so in A, and has a t-link to a: a is in B. HermiT finds
/// the same rows and no others.
#[test]
fn search_ends_with_disjoint_roles_and_other_witnesses() {
    expect_soon(
        "disjoint_other_witnesses",
        "SubClassOf(:W ObjectOneOf(:a))
         SubClassOf(:A ObjectSomeValuesFrom(:s ObjectComplementOf(:N)))
         DisjointObjectProperties(:g :f)
         SubObjectPropertyOf(ObjectPropertyChain(:s :r) :t)
         SubClassOf(ObjectOneOf(:o) ObjectSomeValuesFrom(:g :Q))
         SubClassOf(ObjectComplementOf(:Q) ObjectSomeValuesFrom(:f :N))
         SubObjectPropertyOf(:f :r)
         SubClassOf(:M ObjectSomeValuesFrom(:r ObjectComplementOf(:B)))
         SubClassOf(ObjectSomeValuesFrom(:t :C) :A)
         SubObjectPropertyOf(ObjectPropertyChain(:t ObjectInverseOf(:r)) :t)
         ObjectPropertyAssertion(:t :b :a)
         SubClassOf(:Q ObjectSomeValuesFrom(:f ObjectOneOf(:o)))
         SubClassOf(:B ObjectSomeValuesFrom(:t ObjectComplementOf(:W)))
         ClassAssertion(:C :b)
         InverseObjectProperties(:r :s)
         SubClassOf(:A ObjectAllValuesFrom(:t :B))
         ObjectPropertyAssertion(:t :a :a)
         SubClassOf(:B :A)
         SubClassOf(:Q ObjectSomeValuesFrom(ObjectInverseOf(:f) :Q))
         SubObjectPropertyOf(ObjectPropertyChain(:s :t) :t)",
        &["SUB A B", "SUB B A", "SUB C A", "SUB C B", "SUB W A", "SUB W B"],
    );
}

/// An element x of B is a and has an s-successor y in C. y has an
/// s-predecessor that is a and in A. So a is in A: B is below A.
///
/// The at-most rule merges the s-predecessor that y needs into a, the parent
/// of y. The node y was then stored as satisfiable without a nominal, and the
/// job that tests B with a outside A accepted y from that entry.
#[test]
fn cached_node_whose_witness_merged_into_its_nominal_parent() {
    expect(
        "cached_witness",
        "SubClassOf(:B ObjectIntersectionOf(ObjectOneOf(:a) ObjectSomeValuesFrom(:s :C)))
         SubClassOf(:C ObjectSomeValuesFrom(ObjectInverseOf(:s) ObjectIntersectionOf(ObjectOneOf(:a) :A)))
         SubClassOf(:C ObjectMaxCardinality(1 ObjectInverseOf(:s) :A))",
        &["SUB B A"],
    );
}

/// The same over the inverse role.
#[test]
fn cached_node_whose_successor_merged_into_its_nominal_parent() {
    expect(
        "cached_witness_inverse",
        "SubClassOf(:C ObjectMaxCardinality(1 :s :A))
         SubClassOf(:B ObjectIntersectionOf(ObjectOneOf(:a) ObjectSomeValuesFrom(ObjectInverseOf(:s) :C)))
         SubClassOf(:C ObjectSomeValuesFrom(:s ObjectIntersectionOf(ObjectOneOf(:a) :A)))",
        &["SUB B A"],
    );
}

/// The number restriction holds for every element. x in B is b and has an
/// r-predecessor in A, which has an r-link to b in C. So b is in C.
#[test]
fn cached_node_under_a_global_limit() {
    expect(
        "cached_witness_global",
        "SubClassOf(owl:Thing ObjectMaxCardinality(1 :r :C))
         SubClassOf(:A ObjectSomeValuesFrom(:r ObjectIntersectionOf(ObjectOneOf(:b) :C)))
         SubClassOf(:B ObjectIntersectionOf(ObjectOneOf(:b) ObjectSomeValuesFrom(ObjectInverseOf(:r) :A)))",
        &["SUB B C"],
    );
}

/// A nominal class above its element: a and b are the same element, M is a
/// part of {a}. x in B is b and has an r-predecessor in C, which has an
/// r-successor in M, so a is in M: B is below M. M is not empty only if a is
/// in it.
#[test]
fn cached_node_with_a_class_below_a_nominal() {
    expect(
        "cached_witness_class",
        "SameIndividual(:a :b)
         SubClassOf(:B ObjectIntersectionOf(ObjectOneOf(:b) ObjectSomeValuesFrom(ObjectInverseOf(:r) :C)))
         SubClassOf(:M ObjectOneOf(:a))
         SubClassOf(:C ObjectMaxCardinality(1 :r :M))
         SubClassOf(:C ObjectSomeValuesFrom(:r :M))",
        &["SUB B M"],
    );
}
