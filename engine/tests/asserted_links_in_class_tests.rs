//! Links between individuals that a class test must load from the record of
//! the consistency graph before a rule counts or passes over them
//! (docs/HYBRID-CB-HT.md section 31).
//!
//! Releases up to 2.1.2 give a wrong answer on each input, except the one with
//! two individuals that count each other. The last three inputs got no answer
//! from development versions after 2.1.2; the releases are right on them.
//! The expected answers are proved in the comment above each test.
use std::collections::BTreeSet;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

const CONFIGURATIONS: [&[(&str, &str)]; 3] = [
    &[],
    &[("KM_ROUTE", "ht_bridge")],
    &[("KM_ROUTE", "ht_bridge"), ("KM_HT_NO_SATURATION", "1")],
];

/// The `UNSAT` and `SUB` rows of `km classify --lines` for a consistent input.
fn classify(name: &str, axioms: &[&str], env: &[(&str, &str)]) -> BTreeSet<String> {
    static CALL: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let mut text = String::from(
        "Prefix(:=<http://ex.org/x#>)\nPrefix(owl:=<http://www.w3.org/2002/07/owl#>)\n\
         Ontology(<http://ex.org/o>\n",
    );
    for class in ["A", "B", "C", "D", "E", "F", "G", "H"] {
        text.push_str(&format!("Declaration(Class(:{class}))\n"));
    }
    for role in ["r", "s", "t"] {
        text.push_str(&format!("Declaration(ObjectProperty(:{role}))\n"));
    }
    for individual in ["a", "b", "c", "d"] {
        text.push_str(&format!("Declaration(NamedIndividual(:{individual}))\n"));
    }
    text.push_str(&axioms.join("\n"));
    text.push_str("\n)\n");
    let path = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!(
        "asserted_links_{}_{}_{name}.ofn",
        std::process::id(),
        CALL.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
    ));
    std::fs::write(&path, text).unwrap();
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
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .unwrap();
    // The answer is a few lines, so the pipe does not fill up. A correct
    // build needs well under a second; the limit catches an endless search.
    let end = Instant::now() + Duration::from_secs(300);
    while child.try_wait().unwrap().is_none() {
        if Instant::now() > end {
            let _ = child.kill();
            let _ = child.wait();
            panic!("{name} {env:?}: no answer");
        }
        std::thread::sleep(Duration::from_millis(5));
    }
    let output = child.wait_with_output().unwrap();
    let _ = std::fs::remove_file(&path);
    assert!(output.status.success(), "{name} {env:?}");
    let text = String::from_utf8(output.stdout).unwrap();
    assert!(text.lines().any(|line| line == "CONSISTENT 1"), "{name} {env:?}: {text}");
    text.lines()
        .filter(|line| line.starts_with("UNSAT") || line.starts_with("SUB"))
        .map(|line| line.replace('\t', " ").replace(':', ""))
        .collect()
}

fn expect(name: &str, axioms: &[&str], rows: &[&str]) {
    let rows: BTreeSet<String> = rows.iter().map(|row| row.to_string()).collect();
    for env in CONFIGURATIONS {
        assert_eq!(classify(name, axioms, env), rows, "{name} {env:?}");
    }
}

/// D = {b} at most, and b is in B and G. The only r-neighbour of b is b, as r
/// is functional and b r b. G gives b an r-neighbour in H, so b is in H; B
/// gives C to it. The class test adds the new r-link when b r b is loaded
/// for one role only.
#[test]
fn functional_role_over_an_asserted_self_link() {
    expect(
        "functional_self",
        &[
            "ClassAssertion(:B :b)",
            "FunctionalObjectProperty(:r)",
            "ObjectPropertyAssertion(:r :b :b)",
            "SubClassOf(:B ObjectAllValuesFrom(:r :C))",
            "SubClassOf(:D ObjectAllValuesFrom(:s ObjectAllValuesFrom(ObjectInverseOf(:s) :E)))",
            "SubClassOf(:D ObjectIntersectionOf(ObjectOneOf(:b) :G))",
            "SubClassOf(:G ObjectSomeValuesFrom(:r :H))",
        ],
        &["SUB D B", "SUB D C", "SUB D G", "SUB D H"],
    );
}

/// As above with b r c and c not in H: an element of D is b, its only
/// r-neighbour c would be in H. So D is empty.
#[test]
fn functional_role_over_an_asserted_link() {
    expect(
        "functional_other",
        &[
            "ClassAssertion(:B :b)",
            "FunctionalObjectProperty(:r)",
            "ObjectPropertyAssertion(:r :b :c)",
            "ClassAssertion(ObjectComplementOf(:H) :c)",
            "SubClassOf(:B ObjectAllValuesFrom(:r :C))",
            "SubClassOf(:D ObjectAllValuesFrom(:s ObjectAllValuesFrom(ObjectInverseOf(:s) :E)))",
            "SubClassOf(:D ObjectIntersectionOf(ObjectOneOf(:b) :G))",
            "SubClassOf(:G ObjectSomeValuesFrom(:r :H))",
        ],
        &["UNSAT D"],
    );
}

/// Let x be in C. By the last axiom a r x. By the last but one x has an
/// r-neighbour a, so a is an r-predecessor of x and has at most one
/// r-neighbour; a r b, so x = b. Now b is in C and b r b, so b has at most
/// one r-neighbour too; b r a, so a = b. Hence x = a is in A.
#[test]
fn class_test_releases_the_last_block_of_an_individual() {
    expect(
        "released_block",
        &[
            "ClassAssertion(:A :a)",
            "ObjectPropertyAssertion(:r :a :b)",
            "ObjectPropertyAssertion(:r :b :b)",
            "SubClassOf(:B ObjectAllValuesFrom(:r ObjectUnionOf(:C :E)))",
            "SubClassOf(:C ObjectAllValuesFrom(ObjectInverseOf(:r) ObjectMaxCardinality(1 :r owl:Thing)))",
            "SubClassOf(:C ObjectSomeValuesFrom(:r ObjectIntersectionOf(ObjectOneOf(:a) ObjectUnionOf(:H :B))))",
            "SubClassOf(:C ObjectSomeValuesFrom(ObjectInverseOf(:r) ObjectOneOf(:a)))",
        ],
        &["SUB C A"],
    );
}

/// d and b have the r-predecessors a and b. a is in A, so in B, and gives G
/// to both. An element of F is b, in D and not in E; b r b, so b is in E or B,
/// thus in B. Then a and b are r-predecessors of d in B, and G allows one:
/// a = b, so b is in A, and as an r-neighbour of itself in G. The change
/// happens at b, the restriction that must count again is at d.
#[test]
fn neighbour_counts_a_new_member_of_its_filler() {
    expect(
        "neighbour_counts",
        &[
            "ClassAssertion(:A :a)",
            "ObjectPropertyAssertion(:r :a :d)",
            "ObjectPropertyAssertion(:r :b :b)",
            "ObjectPropertyAssertion(:r :b :d)",
            "SubClassOf(:A :B)",
            "SubClassOf(:D ObjectAllValuesFrom(ObjectInverseOf(:r) ObjectUnionOf(:E :B)))",
            "SubClassOf(:F ObjectComplementOf(:E))",
            "SubClassOf(:F ObjectIntersectionOf(ObjectOneOf(:b) :D))",
            "SubClassOf(:G ObjectMaxCardinality(1 ObjectInverseOf(:r) :B))",
            "SubClassOf(ObjectSomeValuesFrom(ObjectInverseOf(:r) :A) :G)",
        ],
        &["SUB A B", "SUB F A", "SUB F B", "SUB F D", "SUB F G"],
    );
}

/// The same without choices. An element of D is a, in C. a and b are
/// r-predecessors of b in C, and b is in B, which allows one. So a = b is in B.
#[test]
fn neighbour_counts_a_new_member_of_its_filler_without_choice() {
    expect(
        "neighbour_counts_plain",
        &[
            "ObjectPropertyAssertion(:r :a :b)",
            "ObjectPropertyAssertion(:r :b :b)",
            "SubClassOf(:B ObjectMaxCardinality(1 ObjectInverseOf(:r) :C))",
            "SubClassOf(:D ObjectIntersectionOf(ObjectOneOf(:a) :C))",
            "ClassAssertion(:B :b)",
            "ClassAssertion(:C :b)",
        ],
        &["SUB D B", "SUB D C"],
    );
}

/// Two individuals that count each other: a test of D puts a in C and b in E,
/// so each must count the other again. Each has one counted neighbour, so
/// nothing merges and the search must end. D gives C, and a is in B. (Without
/// the revision in `native_load_label_counting_neighbours` it did not end.)
#[test]
fn search_ends_with_two_individuals_that_count_each_other() {
    expect(
        "count_each_other",
        &[
            "ObjectPropertyAssertion(:r :a :b)",
            "ObjectPropertyAssertion(:r :b :a)",
            "ClassAssertion(:B :a)",
            "ClassAssertion(:B :b)",
            "SubClassOf(:B ObjectMaxCardinality(1 :r ObjectUnionOf(:C :E)))",
            "SubClassOf(:D ObjectIntersectionOf(ObjectOneOf(:a) :C \
             ObjectSomeValuesFrom(:r ObjectIntersectionOf(ObjectOneOf(:b) :E))))",
        ],
        &["SUB D B", "SUB D C"],
    );
}

/// b is in D, and D passes to r-predecessors, so a is in D and H is under D.
/// E is not under D: let D = {a, b}, e r d, d in F, and d different from a and
/// b. If d were a (from d in H), then e would be in D; this must not remain.
#[test]
fn links_of_a_merged_individual_depend_on_the_merge() {
    expect(
        "merged_links",
        &[
            "SubClassOf(:D ObjectAllValuesFrom(ObjectInverseOf(:r) :D))",
            "ClassAssertion(:D :b)",
            "SubClassOf(:H ObjectOneOf(:a))",
            "SubClassOf(:E ObjectAllValuesFrom(:r ObjectUnionOf(:F :H)))",
            "ObjectPropertyAssertion(:r :a :d)",
            "ObjectPropertyAssertion(:r :a :b)",
            "SubClassOf(:A ObjectMaxCardinality(2 :r owl:Thing))",
            "ObjectPropertyAssertion(:r :d :d)",
            "SubClassOf(:E ObjectSomeValuesFrom(:r ObjectOneOf(:d)))",
            "ClassAssertion(:A :d)",
        ],
        &["SUB H D"],
    );
}

/// F is satisfiable: a in F, B and G, b in C, a t a, b r a, nothing in E or D.
/// F is under G: otherwise a is in D, so a = b is in C, and a t a puts a in E,
/// which B excludes. The link a t a must not count for b without a = b.
#[test]
fn refuted_merge_leaves_the_class_satisfiable() {
    expect(
        "refuted_merge",
        &[
            "ClassAssertion(:C :b)",
            "SubClassOf(ObjectSomeValuesFrom(:t :C) :E)",
            "ObjectPropertyAssertion(:t :a :a)",
            "SubClassOf(:B ObjectComplementOf(:E))",
            "SubClassOf(:D ObjectIntersectionOf(ObjectOneOf(:b) ObjectAllValuesFrom(:r :B)))",
            "ObjectPropertyAssertion(:r :b :a)",
            "SubClassOf(:F ObjectIntersectionOf(ObjectOneOf(:a) :B))",
            "SubClassOf(:B ObjectUnionOf(:G :D))",
        ],
        &["SUB D C", "SUB F B", "SUB F G"],
    );
}

/// H is not under C: h r b, b r b, b in A with an s-neighbour, a the only
/// element of C, b t a. Only if b were a (from F) would b, and so h, be in C.
#[test]
fn propagation_over_a_merged_self_link_depends_on_the_merge() {
    expect(
        "merged_self_link",
        &[
            "SubClassOf(:A ObjectUnionOf(:F ObjectSomeValuesFrom(:s owl:Thing)))",
            "SubClassOf(ObjectSomeValuesFrom(:r :C) :C)",
            "ObjectPropertyAssertion(:r :b :b)",
            "SubClassOf(:H ObjectSomeValuesFrom(:r ObjectIntersectionOf(ObjectOneOf(:b) :A)))",
            "SubClassOf(:F ObjectIntersectionOf(ObjectOneOf(:a) \
             ObjectAllValuesFrom(ObjectInverseOf(:t) :G)))",
            "ClassAssertion(:C :a)",
            "ObjectPropertyAssertion(:t :b :a)",
        ],
        &["SUB F C"],
    );
}

/// D is empty. An element of D is a and b, and in A. b r b, so a r a, and F
/// puts a in C; a r c puts c in C. Then c has the t-neighbours a and c in C
/// and may have one, so a = c, but c is not in A.
#[test]
fn neighbour_counts_the_survivor_of_a_merge() {
    expect(
        "neighbour_of_a_merge",
        &[
            "ClassAssertion(ObjectComplementOf(:A) :c)",
            "ObjectPropertyAssertion(:r :b :b)",
            "ObjectPropertyAssertion(:t :a :b)",
            "ObjectPropertyAssertion(:t :c :a)",
            "SubClassOf(:D ObjectIntersectionOf(ObjectOneOf(:a) ObjectSomeValuesFrom(:r :C)))",
            "ClassAssertion(:B :a)",
            "ObjectPropertyAssertion(:t :c :c)",
            "ClassAssertion(:F :a)",
            "ObjectPropertyAssertion(:r :a :c)",
            "SubClassOf(:B ObjectMaxCardinality(1 :t :B))",
            "SubClassOf(:F ObjectAllValuesFrom(:r :C))",
            "SubClassOf(:D ObjectIntersectionOf(ObjectOneOf(:b) :A))",
            "SubClassOf(:C ObjectMaxCardinality(1 :t :C))",
        ],
        &["UNSAT D"],
    );
}

/// B is not under D: a in A, G and D, b in B, different from a, with b r b and
/// b r a, is a model. The consistency search may first take a = b (from a in
/// D). Then b r b is a link of a as well, but only with that choice; if the
/// record of a calls it certain, a in G puts b in D.
#[test]
fn record_of_a_merged_individual_marks_links_as_uncertain() {
    expect(
        "record_of_merged",
        &[
            "SubClassOf(:D ObjectUnionOf(ObjectOneOf(:b) :A))",
            "SubClassOf(ObjectSomeValuesFrom(ObjectInverseOf(:r) :G) :D)",
            "ObjectPropertyAssertion(:r :b :b)",
            "ClassAssertion(:D :a)",
            "SubClassOf(:B ObjectOneOf(:b))",
            "ObjectPropertyAssertion(:r :b :a)",
            "SubClassOf(:D ObjectMaxCardinality(1 :r :G))",
            "SubClassOf(:A :G)",
        ],
        &["SUB A G"],
    );
}

/// A is empty. An element of A is a and b, so a is in C. d has the
/// r-neighbours a and c in C and may have one, so a = c is in E and F, which
/// are disjoint. The merge changes a; the restriction to count again is at d.
#[test]
fn neighbour_counts_again_after_a_merge() {
    expect(
        "recount_after_merge",
        &[
            "ObjectPropertyAssertion(:r :d :a)",
            "ObjectPropertyAssertion(:r :d :c)",
            "ClassAssertion(ObjectMaxCardinality(1 :r :C) :d)",
            "ClassAssertion(:C :c)",
            "ClassAssertion(:C :b)",
            "ClassAssertion(:F :c)",
            "ClassAssertion(:E :b)",
            "DisjointClasses(:E :F)",
            "SubClassOf(:A ObjectIntersectionOf(ObjectOneOf(:a) ObjectOneOf(:b)))",
        ],
        &["UNSAT A"],
    );
}

/// D is empty. Let x be in D: x r b, and some y in H has y r x. a r y and
/// a r a, so y = a, as r is functional; then a r x gives x = a, and a r b gives
/// b = a. Now b r c gives c = a, which is in H; but c is not. The last merge
/// needs the link b r c, which only the merge of b into a brings.
#[test]
fn functional_role_over_links_that_a_merge_brings() {
    expect(
        "functional_after_merge",
        &[
            "FunctionalObjectProperty(:r)",
            "ObjectPropertyAssertion(:r :a :a)",
            "ObjectPropertyAssertion(:r :b :c)",
            "ClassAssertion(ObjectComplementOf(:H) :c)",
            "SubClassOf(:D ObjectSomeValuesFrom(:r ObjectOneOf(:b)))",
            "SubClassOf(:D ObjectSomeValuesFrom(ObjectInverseOf(:r) :H))",
            "SubClassOf(:H ObjectSomeValuesFrom(ObjectInverseOf(:r) ObjectOneOf(:a)))",
        ],
        &["UNSAT D"],
    );
}

/// B is below F: every B has an r-link to a, a is in F, and F is in all r-.F.
/// The search paused just after a had received F over a merge, and the rest of
/// the work of a was lost. The first axioms move the pause to that place.
#[test]
fn a_pause_of_the_search_keeps_the_work_of_an_individual() {
    expect(
        "pause",
        &[
            "SubClassOf(ObjectIntersectionOf(:H :F) owl:Nothing)",
            "ClassAssertion(:F :a)",
            "SubClassOf(ObjectSomeValuesFrom(ObjectInverseOf(:s) :C) :H)",
            "SubClassOf(:D ObjectIntersectionOf(ObjectOneOf(:b) ObjectAllValuesFrom(:r :B)))",
            "SubClassOf(:D ObjectUnionOf(ObjectIntersectionOf(ObjectOneOf(:c) :C) ObjectSomeValuesFrom(:r :E)))",
            "SubClassOf(:F ObjectAllValuesFrom(ObjectInverseOf(:r) :F))",
            "SubClassOf(:B ObjectSomeValuesFrom(:r ObjectOneOf(:a)))",
            "SubClassOf(:B ObjectSomeValuesFrom(:s ObjectIntersectionOf(ObjectOneOf(:b) :D)))",
            "SubClassOf(:B ObjectAllValuesFrom(:s :G))",
            "SubClassOf(:G ObjectUnionOf(ObjectAllValuesFrom(:s owl:Thing) :D))",
            "FunctionalObjectProperty(:r)",
            "SubClassOf(:B ObjectUnionOf(ObjectOneOf(:d :c) ObjectSomeValuesFrom(:s ObjectOneOf(:d))))",
            "SubClassOf(:H ObjectSomeValuesFrom(ObjectInverseOf(:r) :G))",
            "SubClassOf(:H ObjectSomeValuesFrom(:s :G))",
        ],
        &["SUB B F"],
    );
}

/// A is below F: let x be in A, so x r b; b must be in H. From a in H starts an
/// r-chain w1, w2, ... in H and E, from w2 on also in D (at most one successor).
/// If some wi differs from d, then w(i+1) is in A and has the successors b and
/// w(i+2) (for i = 1: w3 in H), which are equal, so b is in H. If all are d,
/// then d r d; d is in F and needs a successor in A, so d is in A, and b = d.
/// The search also tried b = d for a chain that differs from d. The merge
/// removed a node of the chain, and its parent stayed without a successor.
#[test]
fn a_merge_of_individuals_keeps_the_successors_of_other_nodes() {
    expect(
        "merge_keeps_successors",
        &[
            "SubClassOf(:E ObjectUnionOf(ObjectOneOf(:d) ObjectAllValuesFrom(:r :A)))",
            "SubClassOf(ObjectSomeValuesFrom(ObjectInverseOf(:r) :H) :E)",
            "SubClassOf(:D ObjectMaxCardinality(1 :r))",
            "SubClassOf(:H ObjectSomeValuesFrom(:r :H))",
            "SubClassOf(ObjectSomeValuesFrom(:r :H) :F)",
            "SubClassOf(:F ObjectSomeValuesFrom(:r :A))",
            "SubClassOf(:E ObjectAllValuesFrom(:r :D))",
            "ClassAssertion(:H :a)",
            "SubClassOf(:A ObjectSomeValuesFrom(:r ObjectOneOf(:b)))",
        ],
        &["SUB A F", "SUB H F"],
    );
}

/// F is below H: an element of F has an r-successor in F, whose r-predecessors
/// are all in H. Nothing else is asked. The test for a block queued a restriction
/// at a node while another one was out of its queue; the queue lost the new one
/// and the engine stopped on a wrong count.
#[test]
fn a_block_test_keeps_the_queue_of_the_node() {
    expect(
        "block_test_queue",
        &[
            "SubClassOf(:F ObjectAllValuesFrom(ObjectInverseOf(:r) :H))",
            "SubClassOf(:H ObjectMaxCardinality(1 ObjectInverseOf(:r) :D))",
            "SubClassOf(:G ObjectUnionOf(ObjectAllValuesFrom(ObjectInverseOf(:r) owl:Thing) :A))",
            "SubClassOf(:E ObjectSomeValuesFrom(ObjectInverseOf(:r) ObjectOneOf(:c)))",
            "SubClassOf(:F ObjectSomeValuesFrom(:r :F))",
            "ClassAssertion(:G :a)",
            "ObjectPropertyAssertion(:r :b :a)",
            "SubClassOf(:C ObjectUnionOf(:H ObjectSomeValuesFrom(:r ObjectOneOf(:c))))",
            "SubClassOf(:F ObjectSomeValuesFrom(ObjectInverseOf(:r) :A))",
            "ClassAssertion(:F :b)",
            "SubClassOf(ObjectSomeValuesFrom(:r :A) :D)",
        ],
        &["SUB F H"],
    );
}

/// B, C and F are below H: each has an r-successor (F is empty or a = b, and a is
/// in C). F is below C for the same reason. Same defect as in the test before.
#[test]
fn a_block_test_keeps_the_queue_of_an_individual() {
    expect(
        "block_test_queue_individual",
        &[
            "SubClassOf(:B ObjectSomeValuesFrom(:r ObjectOneOf(:b)))",
            "ObjectPropertyAssertion(:r :b :a)",
            "SubClassOf(:H ObjectMaxCardinality(1 ObjectInverseOf(:r) :F))",
            "SubClassOf(:F ObjectOneOf(:a))",
            "SubClassOf(:F ObjectOneOf(:b))",
            "SubClassOf(:C ObjectSomeValuesFrom(:r :C))",
            "SubClassOf(:C ObjectSomeValuesFrom(ObjectInverseOf(:r) owl:Thing))",
            "ClassAssertion(:C :a)",
            "SubClassOf(ObjectSomeValuesFrom(:r owl:Thing) :H)",
        ],
        &["SUB B H", "SUB C H", "SUB F C", "SUB F H"],
    );
}

/// No subclass relation: let a start an infinite r-chain, the only members of C;
/// another such chain is E; d is the only member of A, b r d, b is the only member
/// of D, and h s b with h the only member of H. The block that the chain of C needs
/// is refused at the end of the search when a is in E too. The node then has to be
/// expanded, but the request was dropped and the engine gave up.
#[test]
fn a_refused_block_is_expanded() {
    expect(
        "refused_block",
        &[
            "SubClassOf(:C ObjectSomeValuesFrom(:r :C))",
            "AsymmetricObjectProperty(:r)",
            "SubClassOf(:A ObjectOneOf(:d))",
            "ClassAssertion(:C :a)",
            "SubClassOf(:E ObjectSomeValuesFrom(:r :E))",
            "SubClassOf(:H ObjectSomeValuesFrom(:s ObjectIntersectionOf(ObjectOneOf(:b) :D)))",
            "SubClassOf(:D ObjectUnionOf(ObjectIntersectionOf(ObjectOneOf(:a) :E) ObjectSomeValuesFrom(:r :A)))",
            "SubClassOf(:E ObjectMaxCardinality(1 :r))",
        ],
        &[],
    );
}
