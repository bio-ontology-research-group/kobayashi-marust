//! Reviewer findings F3 and F2 of the 2.1.5 work, wrong answers of every
//! release up to 2.1.4 on the default route.
//!
//! F3: a source rewrite that runs before the parser wrote two DIFFERENT
//! operands of an n-ary `DisjointClasses` / `DisjointUnion` as the same text
//! (existence-only data properties, defined datatypes, top and bottom
//! properties, unions of datatypes under the tolerant flags); the parser took
//! the second for a repeat and their disjointness, which makes both empty,
//! was lost: "consistent" for an inconsistent ontology.
//!
//! F2: one literal in its two spellings (`"a"` and `"a"^^xsd:string`,
//! `"a"@en` and `"a@en"^^rdf:PlainLiteral`) counted as two operands, which
//! made "has that value" empty: "inconsistent" for a consistent ontology.
//!
//! The cases are the reviewer's reproducers (names in the comments); the
//! expected answers are HermiT's and are derived in the comments.
use std::collections::BTreeSet;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};

static NEXT: AtomicUsize = AtomicUsize::new(0);

/// (consistent, unsatisfiable classes, subsumptions), or `None` when KM refuses.
type Answer = (bool, BTreeSet<String>, BTreeSet<(String, String)>);

fn classify(axioms: &str, flags: &[&str], settings: &[(&str, &str)]) -> Option<Answer> {
    let text = format!(
        "Prefix(:=<urn:t:>)\nPrefix(owl:=<http://www.w3.org/2002/07/owl#>)\n\
         Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\nPrefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)\n\
         Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)\nOntology(<urn:t:ont>\n\
         Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C)) Declaration(Class(:D))\n\
         Declaration(ObjectProperty(:r)) Declaration(DataProperty(:p))\n\
         Declaration(NamedIndividual(:i)) Declaration(NamedIndividual(:a))\n{axioms}\n)\n"
    );
    let path: PathBuf = std::env::temp_dir().join(format!(
        "km-disjoint-before-rewrites-{}-{}.ofn",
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
    let out = command.args(["classify", "--lines"]).args(flags).arg(&path).stdin(Stdio::null()).output().unwrap();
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

/// `None` for an inconsistent ontology, else its unsatisfiable classes and
/// subsumptions.
type Expected<'a> = Option<(&'a [&'a str], &'a [(&'a str, &'a str)])>;

fn same(answer: &Answer, expected: Expected) -> bool {
    match expected {
        None => !answer.0,
        Some((unsat, subs)) => {
            answer.0
                && answer.1 == unsat.iter().map(|c| c.to_string()).collect()
                && answer.2 == subs.iter().map(|(a, b)| (a.to_string(), b.to_string())).collect()
        }
    }
}

/// The default route, without flags and with the tolerant ones, has to give
/// the answer. The forced hand-over and the method for very large ontologies
/// alone may refuse an input; they may not answer differently.
fn everywhere(axioms: &str, expected: Expected) {
    for flags in [&[][..], &["--lenient"], &["--unknown-datatypes=free"], &["--lenient", "--unknown-datatypes=free"]] {
        let answer = classify(axioms, flags, &[]).unwrap_or_else(|| panic!("refused with {flags:?}: {axioms}"));
        assert!(same(&answer, expected), "{flags:?}: {axioms}\n{answer:?}");
        for settings in [[("KM_LARGE_HANDOFF_TEST", "1")], [("KM_HORN_CONTEXTS", "only")], [("KM_HORN_CONTEXTS", "1")]] {
            if let Some(answer) = classify(axioms, flags, &settings) {
                assert!(same(&answer, expected), "{flags:?} {settings:?}: {axioms}\n{answer:?}");
            } else {
                assert_eq!(settings[0], ("KM_HORN_CONTEXTS", "only"), "refused with {flags:?}: {axioms}");
            }
        }
    }
}

const INCONSISTENT: Expected<'static> = None;

/// "Has a p-value" written in two ways: two operands with the same members,
/// disjoint, so nothing has a p-value. The rewrite of existence-only data
/// properties writes both as one fresh class.
#[test]
fn existence_only_data_properties() {
    let both = "DataSomeValuesFrom(:p rdfs:Literal) DataMinCardinality(1 :p)";
    // p53 / s10, s09: i has a p-value.
    everywhere(&format!("DisjointClasses(:B {both})\nDataPropertyAssertion(:p :i \"x\")"), INCONSISTENT);
    everywhere(
        &format!("DisjointClasses(:B {both})\nClassAssertion(DataSomeValuesFrom(:p rdfs:Literal) :i)"),
        INCONSISTENT,
    );
    // s01: A is below "has a p-value".
    everywhere(
        &format!("DisjointClasses(:B {both})\nSubClassOf(:A DataSomeValuesFrom(:p rdfs:Literal))"),
        Some((&["A"], &[])),
    );
    // s03: D is the union of two empty classes.
    everywhere(
        &format!("DisjointUnion(:D {both})\nSubClassOf(:A DataSomeValuesFrom(:p rdfs:Literal))\nSubClassOf(:C :D)"),
        Some((&["A", "C", "D"], &[])),
    );
    // y09: the same with one operand written twice.
    everywhere(
        &format!("DisjointClasses(:B DataSomeValuesFrom(:p rdfs:Literal) {both})\nDataPropertyAssertion(:p :i \"x\")"),
        INCONSISTENT,
    );
    // s07: "no p-value" twice, and i has none.
    everywhere(
        "DisjointClasses(:B DataMaxCardinality(0 :p) DataExactCardinality(0 :p))\nClassAssertion(DataMaxCardinality(0 :p) :i)",
        INCONSISTENT,
    );
    // s08: both operands are everything, and something exists.
    everywhere("DisjointClasses(:B DataAllValuesFrom(:p rdfs:Literal) DataMinCardinality(0 :p))", INCONSISTENT);
    // s18: with p functional "at most one p-value" is everything.
    everywhere("DisjointClasses(:B DataMaxCardinality(1 :p) owl:Thing)\nFunctionalDataProperty(:p)", INCONSISTENT);
}

/// s05, s06: every `xsd:int` is an `xsd:integer`, so the union is
/// `xsd:integer`; the tolerant flags simplify it before the parser.
#[test]
fn unions_of_datatypes() {
    let axiom = "DisjointClasses(:B DataSomeValuesFrom(:p DataUnionOf(xsd:integer xsd:int)) DataSomeValuesFrom(:p xsd:integer))";
    everywhere(&format!("{axiom}\nSubClassOf(:A DataSomeValuesFrom(:p xsd:integer))"), Some((&["A"], &[])));
    everywhere(&format!("{axiom}\nDataPropertyAssertion(:p :i \"3\"^^xsd:integer)"), INCONSISTENT);
}

/// h01, h02, h05, y12: a defined datatype is its definition.
#[test]
fn defined_datatypes() {
    let integer = "Declaration(Datatype(:T))\nDatatypeDefinition(:T xsd:integer)";
    let operands = "DataSomeValuesFrom(:p :T) DataSomeValuesFrom(:p xsd:integer)";
    everywhere(
        &format!("{integer}\nDisjointClasses(:B {operands})\nSubClassOf(:A DataSomeValuesFrom(:p xsd:integer))"),
        Some((&["A"], &[])),
    );
    everywhere(
        &format!("{integer}\nDisjointClasses(:B {operands})\nDataPropertyAssertion(:p :i \"1\"^^xsd:integer)"),
        INCONSISTENT,
    );
    everywhere(
        &format!(
            "{integer}\nDisjointUnion(:D {operands})\nSubClassOf(:A DataSomeValuesFrom(:p xsd:integer))\nSubClassOf(:C :D)"
        ),
        Some((&["A", "C", "D"], &[])),
    );
    everywhere(
        "Declaration(Datatype(:T))\nDatatypeDefinition(:T DataOneOf(\"a\"))\n\
         DisjointClasses(:B DataSomeValuesFrom(:p :T) DataSomeValuesFrom(:p DataOneOf(\"a\")))\n\
         ClassAssertion(DataHasValue(:p \"a\") :i)",
        INCONSISTENT,
    );
}

/// h06, h07, h08, h10, h35, y10, y14, y15: a restriction over a bottom
/// property that is everything, one over the top property that is everything;
/// two operands that are everything are disjoint only in an empty domain.
#[test]
fn top_and_bottom_properties() {
    for axiom in [
        "DisjointClasses(:B ObjectAllValuesFrom(owl:bottomObjectProperty :A) owl:Thing)",
        "DisjointClasses(:B ObjectMaxCardinality(0 owl:bottomObjectProperty) ObjectAllValuesFrom(owl:bottomObjectProperty owl:Nothing))",
        "DisjointClasses(:B DataAllValuesFrom(owl:bottomDataProperty xsd:integer) owl:Thing)",
        "DisjointClasses(:B ObjectAllValuesFrom(owl:bottomObjectProperty :A) ObjectAllValuesFrom(owl:bottomObjectProperty :C))",
        "DisjointClasses(:B ObjectSomeValuesFrom(owl:topObjectProperty owl:Thing) owl:Thing)",
        "DisjointUnion(:D ObjectAllValuesFrom(owl:bottomObjectProperty :A) owl:Thing)",
        "DisjointClasses(:B ObjectHasValue(owl:topObjectProperty :a) owl:Thing)",
        "DisjointClasses(:B ObjectAllValuesFrom(ObjectInverseOf(owl:bottomObjectProperty) :A) owl:Thing)",
    ] {
        everywhere(axiom, INCONSISTENT);
    }
}

/// F2 (p01, p02, p04, p42, q08, q09): one literal in two spellings is one
/// operand, so the axiom says only that B and "p has that value" are
/// disjoint, and i may have the value.
#[test]
fn one_literal_in_two_spellings_is_one_operand() {
    for (first, second, member) in [
        ("DataHasValue(:p \"a\")", "DataHasValue(:p \"a\"^^xsd:string)", "DataHasValue(:p \"a\")"),
        ("DataHasValue(:p \"a\"@en)", "DataHasValue(:p \"a@en\"^^rdf:PlainLiteral)", "DataHasValue(:p \"a\"@en)"),
        (
            "DataSomeValuesFrom(:p DataOneOf(\"a\"))",
            "DataSomeValuesFrom(:p DataOneOf(\"a\"^^xsd:string))",
            "DataSomeValuesFrom(:p DataOneOf(\"a\"))",
        ),
        (
            "DataHasValue(:p \"a\")",
            "DataHasValue(:p \"a\"^^<http://www.w3.org/2001/XMLSchema#string>)",
            "DataHasValue(:p \"a\")",
        ),
        (
            "DataSomeValuesFrom(:p DataOneOf(\"a\" \"b\"))",
            "DataSomeValuesFrom(:p DataOneOf(\"b\"^^xsd:string \"a\"))",
            "DataHasValue(:p \"a\")",
        ),
        ("DataHasValue(:p \"a\")", "DataHasValue(:p \"a@\"^^rdf:PlainLiteral)", "DataHasValue(:p \"a\")"),
    ] {
        everywhere(&format!("DisjointClasses(:B {first} {second})\nClassAssertion({member} :i)"), Some((&[], &[])));
        // The other order, and as a binary axiom of one operand written twice:
        // that one is "the operand is empty", as for any `DisjointClasses(X X)`.
        everywhere(&format!("DisjointClasses({second} :B {first})\nClassAssertion({member} :i)"), Some((&[], &[])));
        everywhere(&format!("DisjointClasses({first} {second})\nClassAssertion({member} :i)"), INCONSISTENT);
    }
    // q08: D is the union of B and "p has value a".
    everywhere(
        "DisjointUnion(:D DataHasValue(:p \"a\") DataHasValue(:p \"a\"^^xsd:string) :B)\nClassAssertion(DataHasValue(:p \"a\") :i)",
        Some((&[], &[("B", "D")])),
    );
}

/// Two different literals stay two operands, also with the same value: a
/// string and the same string with a language tag, two language tags (p03:
/// a tag is compared as written), two lexical forms of one boolean (p46).
/// The operands then have the same members or none in common; where they
/// have the same, the member i makes the ontology inconsistent.
#[test]
fn different_literals_are_different_operands() {
    everywhere(
        "DisjointClasses(:B DataHasValue(:p \"a\"@en) DataHasValue(:p \"a\"@EN))\nClassAssertion(DataHasValue(:p \"a\"@en) :i)",
        INCONSISTENT,
    );
    everywhere(
        "DisjointClasses(:B DataHasValue(:p \"true\"^^xsd:boolean) DataHasValue(:p \"1\"^^xsd:boolean))\n\
         DataPropertyAssertion(:p :i \"true\"^^xsd:boolean)",
        INCONSISTENT,
    );
    // "a" and "a"@en are different values: i may have one of them.
    everywhere(
        "DisjointClasses(:B DataHasValue(:p \"a\") DataHasValue(:p \"a\"@en))\nClassAssertion(DataHasValue(:p \"a\") :i)",
        Some((&[], &[])),
    );
}

/// An axiom over class names with one restriction keeps the disjointness of
/// every pair (the names stay in one axiom, the restriction gets binary ones).
#[test]
fn names_and_a_restriction() {
    everywhere(
        "DisjointClasses(:A :B ObjectSomeValuesFrom(:r :C) :D)\n\
         SubClassOf(:C ObjectIntersectionOf(:A :B))",
        Some((&["C"], &[])),
    );
    everywhere(
        "DisjointClasses(:A :B ObjectSomeValuesFrom(:r :C) :D)\n\
         ClassAssertion(:D :i) ObjectPropertyAssertion(:r :i :a) ClassAssertion(:C :a)",
        INCONSISTENT,
    );
    everywhere(
        "DisjointClasses(:A :B ObjectSomeValuesFrom(:r :C) :D)\nSubClassOf(:C :A)",
        Some((&[], &[("C", "A")])),
    );
}
