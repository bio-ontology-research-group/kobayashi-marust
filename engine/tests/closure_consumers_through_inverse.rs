//! Consumers of a role that reaches a transitive role through an inverse.
//!
//! The CB clause stream drops the raw transitivity axioms and encodes each
//! consumer of a non-simple role by markers. For a role whose language has a
//! transitive closure but no chain word, the markers covered `∃p.C ⊑ D` only
//! when the closure lies below `p` in the same orientation. With
//! `Trans(r)`, `r ⊑ u`, `Inverse(u w)`, `w ⊑ s` the consumer `∃s.A ⊑ B` was
//! read over single edges, and `A ⊑ ∃k.∃r.∃k.C` with `k ⊑ r` missed `B` at
//! the end of the path (released 2.1.3 and every release back to 1.9.0
//! answered "A satisfiable"). Each case carries its proof; every route that
//! answers must agree with it.
//!
//! All cases share the path `A ⊑ ∃k.∃r.∃k.C` with `k ⊑ r` and `r`
//! transitive: an instance x of A has k(x,y), r(y,z), k(z,v) with v in C,
//! hence r(x,v).

use std::path::PathBuf;
use std::process::Command;

const P: &str = "Prefix(:=<http://ex.org/>)\nPrefix(owl:=<http://www.w3.org/2002/07/owl#>)\n";
const DECL: &str = "Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C)) Declaration(Class(:E))\n\
    Declaration(Class(:F)) Declaration(ObjectProperty(:k)) Declaration(ObjectProperty(:r))\n\
    Declaration(ObjectProperty(:s)) Declaration(ObjectProperty(:u)) Declaration(ObjectProperty(:w))\n\
    Declaration(ObjectProperty(:p)) Declaration(ObjectProperty(:q)) Declaration(ObjectProperty(:m))\n";
const PATH: &str = "SubObjectPropertyOf(:k :r)\n\
    SubClassOf(:A ObjectSomeValuesFrom(:k ObjectSomeValuesFrom(:r ObjectSomeValuesFrom(:k :C))))\n";

enum Expect {
    /// The class is unsatisfiable.
    Unsat(&'static str),
    /// The class is satisfiable (a control: the closure must not be read
    /// where it does not hold).
    Sat(&'static str),
    /// The subsumption row `sub sup`.
    Sub(&'static str),
}

/// (name, axioms besides the shared path, expectation).
const CASES: &[(&str, &str, Expect)] = &[
    (
        // r(x,v), so u(x,v), w(v,x), s(v,x): v is in ∃s.A ⊑ B and in C.
        "inverse_pair_between_sub_roles",
        "TransitiveObjectProperty(:r) SubObjectPropertyOf(:r :u) InverseObjectProperties(:u :w)\n\
         SubObjectPropertyOf(:w :s) SubClassOf(ObjectSomeValuesFrom(:s :A) :B) DisjointClasses(:B :C)",
        Expect::Unsat("A"),
    ),
    (
        // r ⊑ s⁻: r(x,v) gives s(v,x).
        "sub_role_of_an_inverse",
        "TransitiveObjectProperty(:r) SubObjectPropertyOf(:r ObjectInverseOf(:s))\n\
         SubClassOf(ObjectSomeValuesFrom(:s :A) :B) DisjointClasses(:B :C)",
        Expect::Unsat("A"),
    ),
    (
        // r ⊑ u, u symmetric, u ⊑ s: u(x,v), u(v,x), s(v,x).
        "symmetric_super_role",
        "TransitiveObjectProperty(:r) SubObjectPropertyOf(:r :u) SymmetricObjectProperty(:u)\n\
         SubObjectPropertyOf(:u :s) SubClassOf(ObjectSomeValuesFrom(:s :A) :B) DisjointClasses(:B :C)",
        Expect::Unsat("A"),
    ),
    (
        // v is in B ≡ ∃s.A and in C ⊑ F, and r(x,v): x is in E ≡ ∃r.(B ⊓ F).
        "defined_class_gives_a_subsumption",
        "TransitiveObjectProperty(:r) SubObjectPropertyOf(:r :u) InverseObjectProperties(:u :w)\n\
         SubObjectPropertyOf(:w :s) EquivalentClasses(:B ObjectSomeValuesFrom(:s :A)) SubClassOf(:C :F)\n\
         EquivalentClasses(:E ObjectSomeValuesFrom(:r ObjectIntersectionOf(:B :F)))",
        Expect::Sub("A E"),
    ),
    (
        // v is in C and in ∃s.A, which are disjoint.
        "disjoint_with_the_existential",
        "TransitiveObjectProperty(:r) SubObjectPropertyOf(:r :u) InverseObjectProperties(:u :w)\n\
         SubObjectPropertyOf(:w :s) DisjointClasses(:C ObjectSomeValuesFrom(:s :A))",
        Expect::Unsat("A"),
    ),
    (
        // The same with an unrelated chain in the ontology (the chain
        // encoding is then active for other roles).
        "beside_an_unrelated_chain",
        "TransitiveObjectProperty(:r) SubObjectPropertyOf(ObjectPropertyChain(:p :q) :m)\n\
         SubObjectPropertyOf(:r :u) InverseObjectProperties(:u :w) SubObjectPropertyOf(:w :s)\n\
         SubClassOf(ObjectSomeValuesFrom(:s :A) :B) DisjointClasses(:B :C)\n\
         SubClassOf(:A ObjectSomeValuesFrom(:p ObjectSomeValuesFrom(:q :C)))",
        Expect::Unsat("A"),
    ),
    (
        // The universal form of the same reader: A ⊑ ∀s⁻.B.
        "universal_over_the_inverse",
        "TransitiveObjectProperty(:r) SubObjectPropertyOf(:r :u) InverseObjectProperties(:u :w)\n\
         SubObjectPropertyOf(:w :s) SubClassOf(:A ObjectAllValuesFrom(ObjectInverseOf(:s) :B))\n\
         DisjointClasses(:B :C)",
        Expect::Unsat("A"),
    ),
    (
        // Control: without transitivity only s(y,x) and s(v,z) hold; no
        // element of C has an s-edge to an instance of A.
        "control_not_transitive",
        "SubObjectPropertyOf(:r :u) InverseObjectProperties(:u :w) SubObjectPropertyOf(:w :s)\n\
         SubClassOf(ObjectSomeValuesFrom(:s :A) :B) DisjointClasses(:B :C)",
        Expect::Sat("A"),
    ),
    (
        // Control: the reader looks along the path, not back: s-edges run
        // from later to earlier path elements, and v has none to a C.
        "control_other_direction",
        "TransitiveObjectProperty(:r) SubObjectPropertyOf(:r :u) InverseObjectProperties(:u :w)\n\
         SubObjectPropertyOf(:w :s) SubClassOf(ObjectSomeValuesFrom(:s :C) :B) DisjointClasses(:B :C)",
        Expect::Sat("A"),
    ),
];

/// The domain of a transitive role that has a chain target below it. The
/// domain reader of a transitive role was left to the closure encoding of
/// that role alone, which does not read the chain words of a sub-role:
/// `∃p.∃q.⊤ ⊑ B` was missed (same releases). These cases do not use the
/// shared path.
const DOMAIN_CASES: &[(&str, &str, Expect)] = &[
    (
        // p(x,y), q(y,z) give u(x,z), t(x,z): x is in B by the domain.
        "domain_of_transitive_role_over_chain_of_equivalent_role",
        "TransitiveObjectProperty(:r) EquivalentObjectProperties(:r :u)\n\
         SubObjectPropertyOf(ObjectPropertyChain(:p :q) :u) ObjectPropertyDomain(:r :B)\n\
         SubClassOf(:A ObjectSomeValuesFrom(:p ObjectSomeValuesFrom(:q :C))) DisjointClasses(:A :B)",
        Expect::Unsat("A"),
    ),
    (
        "domain_of_transitive_role_over_chain_of_sub_role",
        "TransitiveObjectProperty(:r) SubObjectPropertyOf(:u :r)\n\
         SubObjectPropertyOf(ObjectPropertyChain(:p :q) :u) ObjectPropertyDomain(:r :B)\n\
         SubClassOf(:A ObjectSomeValuesFrom(:p ObjectSomeValuesFrom(:q :C))) DisjointClasses(:A :B)",
        Expect::Unsat("A"),
    ),
    (
        // q ≡ p⁻: q(x,y) gives p(y,x), so u(y,y) and y, in C, is in B.
        "domain_of_transitive_role_over_chain_closing_a_loop",
        "TransitiveObjectProperty(:r) EquivalentObjectProperties(:r :u)\n\
         SubObjectPropertyOf(ObjectPropertyChain(:p :q) :u) EquivalentObjectProperties(:q ObjectInverseOf(:p))\n\
         ObjectPropertyDomain(:r :B) SubClassOf(:A ObjectSomeValuesFrom(:q :C)) DisjointClasses(:C :B)",
        Expect::Unsat("A"),
    ),
    (
        // Control: the chain target lies above the transitive role, so the
        // domain of the transitive role says nothing about x.
        "control_chain_above_the_transitive_role",
        "TransitiveObjectProperty(:r) SubObjectPropertyOf(:r :u)\n\
         SubObjectPropertyOf(ObjectPropertyChain(:p :q) :u) ObjectPropertyDomain(:r :B)\n\
         SubClassOf(:A ObjectSomeValuesFrom(:p ObjectSomeValuesFrom(:q :C))) DisjointClasses(:A :B)",
        Expect::Sat("A"),
    ),
];

fn write_case(name: &str, shared: &str, axioms: &str) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("closure_consumers_through_inverse");
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join(format!("{name}.ofn"));
    std::fs::write(&path, format!("{P}Ontology(<http://ex.org/{name}>\n{DECL}{shared}{axioms}\n)\n")).unwrap();
    path
}

/// The `SUB` rows (`sub sup`) and `UNSAT` classes, or `None` when the route
/// declines (non-zero exit).
fn answer(path: &PathBuf, route: &str) -> Option<(Vec<String>, Vec<String>)> {
    let mut command = Command::new(env!("CARGO_BIN_EXE_km"));
    for (key, _) in std::env::vars() {
        if key.starts_with("KM_") {
            command.env_remove(key);
        }
    }
    command.env("KM_THREADS", "1").env("KM_ROUTE", route).arg("classify").arg("--lines").arg(path);
    let out = command.output().unwrap();
    if !out.status.success() {
        return None;
    }
    let text = String::from_utf8(out.stdout).unwrap();
    let short = |t: &str| t.trim_start_matches(':').to_string();
    let subs = text
        .lines()
        .filter_map(|l| l.strip_prefix("SUB\t"))
        .map(|l| l.split('\t').map(short).collect::<Vec<_>>().join(" "))
        .collect();
    let unsat = text.lines().filter_map(|l| l.strip_prefix("UNSAT\t")).map(short).collect();
    Some((subs, unsat))
}

#[test]
fn closure_consumers_through_an_inverse_on_every_route() {
    check(CASES, PATH);
}

#[test]
fn domain_of_a_transitive_role_over_a_chain_on_every_route() {
    check(DOMAIN_CASES, "");
}

fn check(cases: &[(&str, &str, Expect)], shared: &str) {
    for (name, axioms, expected) in cases {
        let path = write_case(name, shared, axioms);
        let mut answered = 0;
        for route in ["auto", "production_all", "cb_plain1", "cb_absorb1", "cb_trigger1", "lean", "ht_bridge", "elc_cert"] {
            let Some((subs, unsat)) = answer(&path, route) else { continue };
            answered += 1;
            match expected {
                Expect::Unsat(class) => {
                    assert!(unsat.iter().any(|c| c == class), "{name} on {route}: {class} must be unsatisfiable: {unsat:?}")
                }
                Expect::Sat(class) => {
                    assert!(!unsat.iter().any(|c| c == class), "{name} on {route}: {class} must be satisfiable: {unsat:?}")
                }
                Expect::Sub(row) => {
                    assert!(subs.iter().any(|r| r == row), "{name} on {route}: missing SUB {row}: {subs:?}")
                }
            }
        }
        assert!(answered >= 3, "{name}: fewer than three routes answered");
        assert!(answer(&path, "auto").is_some(), "{name}: the automatic route must answer");
    }
}
