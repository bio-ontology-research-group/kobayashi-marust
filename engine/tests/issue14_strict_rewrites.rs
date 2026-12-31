//! Regression tests for GitHub issue 14: `km classify` without `--lenient`.
//!
//! Two exact source rewrites ran only in the tolerant mode, so without the
//! flag (a) data property assertions whose value cannot matter (metadata such
//! as `skos:definition`) sent an ontology to the nominal routes, where the
//! hypertableau declined and the consequence-based engine was left alone, and
//! (b) under `--unknown-datatypes=free` a datatype outside the OWL 2 datatype
//! map stayed a symbol that the hypertableau's datatype gate does not admit.
//!
//! The expected answers are by proof under the reading `--unknown-datatypes=free`
//! documents: the datatype is an arbitrary set of data values, and a literal
//! of it one fixed data value about which nothing else is known.
use std::collections::BTreeSet;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

static SEQ: AtomicUsize = AtomicUsize::new(0);

const XSD: &str = "http://www.w3.org/2001/XMLSchema#";

/// Datatypes outside the OWL 2 datatype map: IRI and two lexical forms.
const TYPES: &[(&str, &str, &str)] = &[
    ("http://www.w3.org/2001/XMLSchema#gDay", "---07", "---08"),
    ("http://www.w3.org/2001/XMLSchema#gMonth", "--07", "--08"),
    ("http://www.w3.org/2001/XMLSchema#gYear", "2024", "2025"),
    ("http://www.w3.org/2001/XMLSchema#gYearMonth", "2024-07", "2024-08"),
    ("http://www.w3.org/2001/XMLSchema#gMonthDay", "--07-15", "--07-16"),
    ("http://www.w3.org/2001/XMLSchema#date", "2024-07-15", "2024-07-16"),
    ("http://www.w3.org/2001/XMLSchema#time", "12:00:00", "13:00:00"),
    ("http://www.w3.org/2001/XMLSchema#duration", "P1D", "P2D"),
    ("http://ex.org/dt#custom", "x", "y"),
    // Issue #15: the names of RDF 1.1 and XSD 1.1 that the OWL 2 datatype map
    // does not have. `rdf:langString` was treated as known by the rewrite.
    ("http://www.w3.org/1999/02/22-rdf-syntax-ns#langString", "x", "y"),
    ("http://www.w3.org/1999/02/22-rdf-syntax-ns#HTML", "<b>x</b>", "<i>y</i>"),
    ("http://www.w3.org/1999/02/22-rdf-syntax-ns#JSON", "{}", "[]"),
    ("http://www.w3.org/2001/XMLSchema#dayTimeDuration", "P1D", "P2D"),
    ("http://www.w3.org/2001/XMLSchema#yearMonthDuration", "P1Y", "P2Y"),
    ("http://www.w3.org/2001/XMLSchema#QName", "a:b", "a:c"),
    ("http://www.w3.org/2001/XMLSchema#NMTOKENS", "a b", "a c"),
    ("http://www.w3.org/2001/XMLSchema#anySimpleType", "x", "y"),
];

const RDF: &str = "http://www.w3.org/1999/02/22-rdf-syntax-ns#";

#[derive(Debug, PartialEq, Eq, Clone)]
enum Answer {
    Inconsistent,
    /// Unsatisfiable classes among A, B, C and the strict subsumptions among
    /// the satisfiable ones (transitively closed).
    Consistent(BTreeSet<String>, BTreeSet<(String, String)>),
}

fn consistent(unsat: &[&str], subs: &[(&str, &str)]) -> Answer {
    Answer::Consistent(
        unsat.iter().map(|s| s.to_string()).collect(),
        subs.iter().map(|(a, b)| (a.to_string(), b.to_string())).collect(),
    )
}

fn local(raw: &str) -> String {
    let trimmed = raw.trim_start_matches('<').trim_end_matches('>');
    trimmed.rsplit(['#', ':']).next().unwrap_or(trimmed).to_string()
}

fn answer(value: &serde_json::Value) -> Answer {
    if !value["consistent"].as_bool().unwrap() {
        return Answer::Inconsistent;
    }
    let names = ["A", "B", "C"];
    let unsat: BTreeSet<String> = value["unsatisfiable"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| local(v.as_str().unwrap()))
        .filter(|name| names.contains(&name.as_str()))
        .collect();
    let mut edges: BTreeSet<(String, String)> = value["subsumptions"]
        .as_array()
        .unwrap()
        .iter()
        .map(|pair| (local(pair[0].as_str().unwrap()), local(pair[1].as_str().unwrap())))
        .collect();
    loop {
        let mut more = Vec::new();
        for (a, b) in &edges {
            for (c, d) in &edges {
                if b == c && !edges.contains(&(a.clone(), d.clone())) {
                    more.push((a.clone(), d.clone()));
                }
            }
        }
        if more.is_empty() {
            break;
        }
        edges.extend(more);
    }
    let subs = edges
        .into_iter()
        .filter(|(a, b)| {
            a != b
                && names.contains(&a.as_str())
                && names.contains(&b.as_str())
                && !unsat.contains(a)
                && !unsat.contains(b)
        })
        .collect();
    Answer::Consistent(unsat, subs)
}

struct Run {
    code: Option<i32>,
    answer: Option<Answer>,
    stderr: String,
    elapsed: Duration,
}

fn run_km(ofn: &str, args: &[&str], env: &[(&str, &str)], cap: Duration) -> Run {
    let id = SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp = PathBuf::from(env!("CARGO_TARGET_TMPDIR"));
    let stem = format!("issue14_{}_{}", std::process::id(), id);
    let input = tmp.join(format!("{stem}.ofn"));
    let out = tmp.join(format!("{stem}.json"));
    let err = tmp.join(format!("{stem}.err"));
    std::fs::write(&input, ofn).unwrap();
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_km"));
    for (key, _) in std::env::vars() {
        if key.starts_with("KM_") {
            cmd.env_remove(key);
        }
    }
    cmd.env("KM_THREADS", "1").env("KM_TIMING", "1");
    for &(key, value) in env {
        cmd.env(key, value);
    }
    cmd.arg("classify").arg("--iris").arg("full");
    for &arg in args {
        cmd.arg(arg);
    }
    cmd.arg(&input)
        .stdin(Stdio::null())
        .stdout(std::fs::File::create(&out).unwrap())
        .stderr(std::fs::File::create(&err).unwrap());
    let start = Instant::now();
    let mut child = cmd.spawn().expect("spawn km");
    let status = loop {
        if let Some(status) = child.try_wait().unwrap() {
            break Some(status);
        }
        if start.elapsed() >= cap {
            let _ = child.kill();
            let _ = child.wait();
            break None;
        }
        std::thread::sleep(Duration::from_millis(10));
    };
    let elapsed = start.elapsed();
    let stderr = std::fs::read_to_string(&err).unwrap_or_default();
    let parsed = if status.is_some_and(|s| s.success()) {
        std::fs::read_to_string(&out)
            .ok()
            .and_then(|text| serde_json::from_str::<serde_json::Value>(&text).ok())
            .map(|value| answer(&value))
    } else {
        None
    };
    for path in [&input, &out, &err] {
        let _ = std::fs::remove_file(path);
    }
    Run { code: status.and_then(|s| s.code()), answer: parsed, stderr, elapsed }
}

fn document(datatype: &str, body: &str, v1: &str, v2: &str) -> String {
    let declared = if datatype.starts_with(XSD) || datatype.starts_with(RDF) || datatype.ends_with("rdf-schema#Literal") {
        String::new()
    } else {
        format!("Declaration(Datatype(<{datatype}>))\n")
    };
    format!(
        "Prefix(:=<http://ex.org/i14#>)\nPrefix(xsd:=<{XSD}>)\nPrefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)\n\
         Ontology(<http://ex.org/i14>\n\
         Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C))\n\
         Declaration(DataProperty(:p)) Declaration(DataProperty(:q))\n\
         Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))\n{declared}{}\n)\n",
        body.replace("%D", &format!("<{datatype}>")).replace("%1", v1).replace("%2", v2)
    )
}

/// Position of the datatype, axioms (`%D` the datatype, `%1` `%2` lexical
/// forms), the answer under `free`, and whether KM must answer (`false`: an
/// honest refusal with exit code 3 is accepted, a wrong answer never).
fn cases() -> Vec<(&'static str, &'static str, Answer, bool)> {
    vec![
        // A range: all data values is one of the readings, and the weakest.
        (
            "range",
            "DataPropertyRange(:p %D) SubClassOf(:A DataSomeValuesFrom(:p xsd:string)) \
             SubClassOf(:B DataSomeValuesFrom(:p %D)) SubClassOf(:C :A)",
            consistent(&[], &[("C", "A")]),
            true,
        ),
        // A range and a value outside it: unsatisfiable under every reading.
        (
            "range and its complement",
            "DataPropertyRange(:p %D) SubClassOf(:A DataSomeValuesFrom(:p DataComplementOf(%D))) SubClassOf(:C :B)",
            consistent(&["A"], &[("C", "B")]),
            false,
        ),
        // On the left the datatype may be empty: A is not below B, C is.
        (
            "restriction on the left",
            "SubClassOf(DataSomeValuesFrom(:p %D) :B) SubClassOf(:A DataSomeValuesFrom(:p xsd:string)) \
             SubClassOf(:C DataSomeValuesFrom(:p %D))",
            consistent(&[], &[("C", "B")]),
            false,
        ),
        (
            "definition and domain",
            "EquivalentClasses(:B DataSomeValuesFrom(:p %D)) DataPropertyDomain(:p :A) SubClassOf(:C :B)",
            consistent(&[], &[("B", "A"), ("C", "A"), ("C", "B")]),
            false,
        ),
        (
            "all values and one outside",
            "SubClassOf(:A DataAllValuesFrom(:p %D)) SubClassOf(:A DataSomeValuesFrom(:p DataComplementOf(%D))) SubClassOf(:C :B)",
            consistent(&["A"], &[("C", "B")]),
            false,
        ),
        // The datatype may hold integers.
        (
            "all values twice",
            "SubClassOf(:A DataAllValuesFrom(:p %D)) SubClassOf(:A DataAllValuesFrom(:p xsd:integer)) \
             SubClassOf(:A DataSomeValuesFrom(:p rdfs:Literal)) SubClassOf(:C :A)",
            consistent(&[], &[("C", "A")]),
            true,
        ),
        // Two values of D against at most one value (A), against at most one
        // string (B: the values need not be strings), and at most one value
        // of D with two values (C).
        (
            "cardinalities",
            "SubClassOf(:A DataMinCardinality(2 :p %D)) SubClassOf(:A DataMaxCardinality(1 :p)) \
             SubClassOf(:B DataMinCardinality(2 :p %D)) SubClassOf(:B DataMaxCardinality(1 :p xsd:string)) \
             SubClassOf(:C DataMaxCardinality(1 :p %D)) SubClassOf(:C DataMinCardinality(2 :p))",
            consistent(&["A"], &[]),
            false,
        ),
        (
            "functional property with range",
            "FunctionalDataProperty(:p) DataPropertyRange(:p %D) SubClassOf(:A DataExactCardinality(1 :p %D)) \
             SubClassOf(:B DataMinCardinality(2 :p %D)) SubClassOf(:C :A)",
            consistent(&["B"], &[("C", "A")]),
            true,
        ),
        // A literal of D is one unknown value; it may be an integer.
        (
            "assertion",
            "DataPropertyAssertion(:p :a \"%1\"^^%D) ClassAssertion(:A :a) SubClassOf(:A DataAllValuesFrom(:p xsd:integer)) \
             SubClassOf(:C :B)",
            consistent(&[], &[("C", "B")]),
            true,
        ),
        // Two literals may denote one value.
        (
            "two assertions on a functional property",
            "FunctionalDataProperty(:p) DataPropertyAssertion(:p :a \"%1\"^^%D) DataPropertyAssertion(:p :a \"%2\"^^%D) \
             SubClassOf(:C :B)",
            consistent(&[], &[("C", "B")]),
            true,
        ),
        // The same literal is the same value.
        (
            "asserted and denied",
            "DataPropertyAssertion(:p :a \"%1\"^^%D) NegativeDataPropertyAssertion(:p :a \"%1\"^^%D) SubClassOf(:C :B)",
            Answer::Inconsistent,
            false,
        ),
        (
            "assertion and domain",
            "DataPropertyAssertion(:p :a \"%1\"^^%D) DataPropertyDomain(:p :A) DisjointClasses(:A :B) ClassAssertion(:B :a)",
            Answer::Inconsistent,
            false,
        ),
        // The shape of the issue: a range outside OWL 2, cardinalities on the
        // property, and metadata assertions on another property.
        (
            "range, cardinalities and metadata assertions",
            "DataPropertyRange(:p %D) SubClassOf(:A DataMaxCardinality(1 :p)) SubClassOf(:B DataMinCardinality(2 :p)) \
             SubClassOf(:C ObjectIntersectionOf(:A :B)) DataPropertyAssertion(:q :a \"a note\") \
             DataPropertyAssertion(:q :b \"another note\")",
            consistent(&["C"], &[]),
            true,
        ),
    ]
}

/// The default mode keeps rejecting every one of these inputs: a datatype
/// outside the OWL 2 datatype map is not OWL 2 DL.
#[test]
fn default_mode_rejects_datatypes_outside_the_owl2_map() {
    for &(datatype, v1, v2) in TYPES {
        for (name, body, _, _) in cases() {
            let run = run_km(&document(datatype, body, v1, v2), &[], &[], Duration::from_secs(60));
            assert_eq!(run.code, Some(2), "{datatype} / {name}: {}", run.stderr);
        }
    }
}

/// Under `--unknown-datatypes=free`, with and without `--lenient`: never a
/// wrong answer, never a run that does not end; the cases marked so answer.
#[test]
fn free_mode_answers_or_refuses_and_is_never_wrong() {
    for &(datatype, v1, v2) in TYPES {
        for (name, body, expected, must_answer) in cases() {
            let text = document(datatype, body, v1, v2);
            for args in [&["--unknown-datatypes=free"][..], &["--unknown-datatypes=free", "--lenient"][..]] {
                let run = run_km(&text, args, &[], Duration::from_secs(60));
                match run.code {
                    Some(0) => assert_eq!(
                        run.answer.as_ref(),
                        Some(&expected),
                        "{datatype} / {name} {args:?}: {}",
                        run.stderr
                    ),
                    Some(3) => assert!(!must_answer, "{datatype} / {name} {args:?} declined: {}", run.stderr),
                    other => panic!("{datatype} / {name} {args:?}: exit {other:?} after {:?}: {}", run.elapsed, run.stderr),
                }
            }
        }
    }
}

/// The small form of the issue's second input. 2.1.4 declined it (exit 3):
/// the hypertableau deferred at its datatype gate ("is not in the exact atomic
/// map") and the consequence-based side dropped the cardinality.
#[test]
fn unknown_range_with_metadata_assertions_reaches_the_hypertableau() {
    let (_, body, expected, _) = cases().pop().unwrap();
    for &(datatype, v1, v2) in TYPES {
        let text = document(datatype, body, v1, v2);
        let run = run_km(&text, &["--unknown-datatypes=free"], &[], Duration::from_secs(60));
        assert_eq!(run.code, Some(0), "{datatype}: {}", run.stderr);
        assert_eq!(run.answer, Some(expected.clone()), "{datatype}");
        assert!(
            !run.stderr.contains("is not in the exact atomic map"),
            "{datatype}: the datatype reached the gate as a symbol: {}",
            run.stderr
        );
        assert!(
            run.stderr.contains("free datatypes: 1 range occurrence(s) read as rdfs:Literal"),
            "{datatype}: {}",
            run.stderr
        );
        // The same ontology with the range written as rdfs:Literal.
        let plain = run_km(&document("http://www.w3.org/2000/01/rdf-schema#Literal", body, v1, v2), &[], &[], Duration::from_secs(60));
        assert_eq!(plain.code, Some(0), "{}", plain.stderr);
        assert_eq!(plain.answer, run.answer);
        // 2.1.4's path stays reachable for comparison and is never wrong.
        let old = run_km(
            &text,
            &["--unknown-datatypes=free"],
            &[("KM_NO_STRICT_SOURCE_REWRITES", "1")],
            Duration::from_secs(60),
        );
        match old.code {
            Some(0) => assert_eq!(old.answer, Some(expected.clone())),
            Some(3) => {}
            other => panic!("{datatype}: exit {other:?}: {}", old.stderr),
        }
    }
}

const METADATA: &str = "Prefix(:=<http://ex.org/i14#>)
Prefix(skos:=<http://www.w3.org/2004/02/skos/core#>)
Ontology(<http://ex.org/i14m>
Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C)) Declaration(Class(:D))
Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:hasCode)) Declaration(ObjectProperty(:partOf))
Declaration(DataProperty(skos:definition))
InverseObjectProperties(:r :partOf)
TransitiveObjectProperty(:partOf)
SubClassOf(:A ObjectSomeValuesFrom(:r :B))
SubClassOf(:B ObjectAllValuesFrom(:partOf :C))
SubClassOf(:D ObjectIntersectionOf(:A ObjectComplementOf(:C)))
ObjectPropertyDomain(:hasCode ObjectUnionOf(:A :B))
DataPropertyAssertion(skos:definition :hasCode \"coded information\")
DataPropertyAssertion(skos:definition :partOf \"part of a whole\")
DataPropertyAssertion(skos:definition :partOf \"a second definition\")
)
";

/// The small form of the issue's first input: metadata assertions on
/// individuals that pun object properties. In 2.1.4 the hypertableau declined
/// them; now they are read as "has some value" and the ontology is classified
/// as the one without them.
#[test]
fn metadata_assertions_are_read_as_having_some_value() {
    // A ⊑ ∃r.B, B ⊑ ∀partOf.C, r inverse of partOf: A ⊑ C, so D is unsatisfiable.
    let run = run_km(METADATA, &[], &[], Duration::from_secs(60));
    assert_eq!(run.code, Some(0), "{}", run.stderr);
    assert_eq!(run.answer, Some(consistent(&[], &[("A", "C")])), "{}", run.stderr);
    assert!(
        run.stderr.contains("value-blind data properties: 3 assertion(s) read as having some value"),
        "{}",
        run.stderr
    );
    // The hypertableau no longer declines the assertions as metadata it
    // cannot place (2.1.4: "nominal metadata is not covered").
    assert!(!run.stderr.contains("nominal metadata is not covered"), "{}", run.stderr);
    let without: String = METADATA.lines().filter(|line| !line.starts_with("DataPropertyAssertion")).collect::<Vec<_>>().join("\n");
    let plain = run_km(&without, &[], &[], Duration::from_secs(60));
    assert_eq!(plain.code, Some(0), "{}", plain.stderr);
    assert_eq!(plain.answer, run.answer);
    let lenient = run_km(METADATA, &["--lenient"], &[], Duration::from_secs(60));
    assert_eq!(lenient.answer, run.answer, "{}", lenient.stderr);
    let old = run_km(METADATA, &[], &[("KM_NO_STRICT_SOURCE_REWRITES", "1")], Duration::from_secs(60));
    assert_eq!(old.answer, run.answer, "{}", old.stderr);
}

/// An assertion whose value matters is not touched: the property has a range,
/// a functional axiom or a value restriction.
#[test]
fn assertions_whose_value_matters_stay() {
    let head = "Prefix(:=<http://ex.org/i14#>)\nPrefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\nOntology(<http://ex.org/i14v>\n\
                Declaration(Class(:A)) Declaration(DataProperty(:p)) Declaration(NamedIndividual(:a))\n";
    for (axioms, inconsistent) in [
        ("DataPropertyRange(:p xsd:integer) DataPropertyAssertion(:p :a \"text\")", true),
        ("FunctionalDataProperty(:p) DataPropertyAssertion(:p :a \"x\") DataPropertyAssertion(:p :a \"y\")", true),
        (
            "SubClassOf(:A DataAllValuesFrom(:p xsd:integer)) ClassAssertion(:A :a) DataPropertyAssertion(:p :a \"text\")",
            true,
        ),
        ("DataPropertyRange(:p xsd:string) DataPropertyAssertion(:p :a \"text\")", false),
    ] {
        let run = run_km(&format!("{head}{axioms}\n)\n"), &[], &[], Duration::from_secs(60));
        assert_eq!(run.code, Some(0), "{axioms}: {}", run.stderr);
        assert_eq!(run.answer == Some(Answer::Inconsistent), inconsistent, "{axioms}: {}", run.stderr);
        assert!(!run.stderr.contains("value-blind data properties"), "{axioms}: {}", run.stderr);
    }
}

/// The two rewrites happen before a route is chosen, so a forced route sees
/// the same ontology as the automatic schedule: the hypertableau route is not
/// stopped by the datatype as an opaque symbol, and whatever it answers is
/// the answer of the automatic schedule.
#[test]
fn a_forced_route_sees_the_rewritten_source() {
    let (_, body, expected, _) = cases().pop().unwrap();
    for route in ["ht_bridge", "certified_nominals", "production_all"] {
        for &(datatype, v1, v2) in TYPES {
            let text = document(datatype, body, v1, v2);
            let run = run_km(
                &text,
                &["--unknown-datatypes=free", "--route", route],
                &[],
                Duration::from_secs(60),
            );
            assert!(
                !run.stderr.contains("is not in the exact atomic map"),
                "{route} {datatype}: the datatype reached the gate as a symbol: {}",
                run.stderr
            );
            match run.code {
                Some(0) => assert_eq!(run.answer, Some(expected.clone()), "{route} {datatype}"),
                Some(3) => {}
                other => panic!("{route} {datatype}: exit {other:?}: {}", run.stderr),
            }
            // Without the flag the forced route rejects the input as well.
            let strict = run_km(&text, &["--route", route], &[], Duration::from_secs(60));
            assert_eq!(strict.code, Some(2), "{route} {datatype}: {}", strict.stderr);
        }
        let run = run_km(METADATA, &["--route", route], &[], Duration::from_secs(60));
        match run.code {
            Some(0) => assert_eq!(run.answer, Some(consistent(&[], &[("A", "C")])), "{route}: {}", run.stderr),
            Some(3) => {}
            other => panic!("{route}: exit {other:?}: {}", run.stderr),
        }
    }
}
