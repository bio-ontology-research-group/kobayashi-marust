//! Regression tests for GitHub issue 15: `rdf:langString` under `--lenient`
//! and `--unknown-datatypes=free`.
//!
//! `rdf:langString` is a datatype of RDF 1.1, not of the OWL 2 datatype map
//! (OWL 2 has `rdf:PlainLiteral`). The validator and the clause compiler
//! treated it as unknown, but the rewrite that reads unknown datatypes as
//! `rdfs:Literal` listed it as known. So it reached the hypertableau as an
//! uninterpreted symbol, was declined at the datatype gate, and the
//! consequence-based engine was left alone: with seven individuals in an
//! `ObjectOneOf` it did not answer. A third place, the assertion checker,
//! read it with the RDF 1.1 value space.
//!
//! Now it is an unknown datatype everywhere: rejected without a flag, and
//! under `free` an arbitrary set of data values, like `xsd:date`. The
//! expected answers below are by proof under that reading.
use std::collections::BTreeSet;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

static SEQ: AtomicUsize = AtomicUsize::new(0);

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
    let stem = format!("issue15_{}_{}", std::process::id(), id);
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


/// The ontology of the issue with `n` individuals in the `ObjectOneOf` and
/// `datatype` in the `DataMinCardinality`.
fn issue(n: usize, datatype: &str) -> String {
    let names: Vec<String> = (1..=n).map(|i| format!(":i{i}")).collect();
    let declarations: String = names.iter().map(|i| format!("Declaration(NamedIndividual({i}))\n")).collect();
    format!(
        "Prefix(:=<http://ex.org/i15#>)\nPrefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)\n\
         Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)\nPrefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n\
         Ontology(<http://ex.org/i15>\n\
         Declaration(Class(:Role)) Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C))\n\
         Declaration(Class(:Form)) Declaration(ObjectProperty(:argument)) Declaration(DataProperty(:writtenRep))\n\
         {declarations}\
         SubClassOf(:Role ObjectSomeValuesFrom(:argument :A))\n\
         EquivalentClasses(:A ObjectUnionOf(:B :C))\n\
         SubClassOf(:B ObjectOneOf({}))\n\
         SubClassOf(:Form DataMinCardinality(1 :writtenRep {datatype}))\n)\n",
        names.join(" ")
    )
}

/// The issue's ontology (classes renamed: Argument = A, Modifier = B,
/// Numbered = C): B and C are below A and nothing else follows. With 7 and
/// more individuals 2.1.5 gave no answer in 110 s.
#[test]
fn the_issue_ontology_is_answered_at_once() {
    let expected = consistent(&[], &[("B", "A"), ("C", "A")]);
    for n in [2, 6, 7, 11, 40] {
        let text = issue(n, "rdf:langString");
        let top = run_km(&issue(n, "rdfs:Literal"), &[], &[], Duration::from_secs(60));
        assert_eq!(top.answer, Some(expected.clone()), "{n}: {}", top.stderr);
        for args in [&["--lenient"][..], &["--unknown-datatypes=free"][..], &["--lenient", "--unknown-datatypes=free"][..]] {
            let run = run_km(&text, args, &[], Duration::from_secs(60));
            assert_eq!(run.code, Some(0), "{n} {args:?} after {:?}: {}", run.elapsed, run.stderr);
            assert_eq!(run.answer, Some(expected.clone()), "{n} {args:?}");
            assert!(
                !run.stderr.contains("is not in the exact atomic map"),
                "{n} {args:?}: rdf:langString reached the datatype gate as a symbol: {}",
                run.stderr
            );
            assert!(
                run.stderr.contains("free datatypes: 1 range occurrence(s) read as rdfs:Literal"),
                "{n} {args:?}: {}",
                run.stderr
            );
            assert!(run.elapsed < Duration::from_secs(20), "{n} {args:?}: {:?}", run.elapsed);
        }
        // Without a flag the input is not OWL 2 DL, as before.
        let strict = run_km(&text, &[], &[], Duration::from_secs(60));
        assert_eq!(strict.code, Some(2), "{n}: {}", strict.stderr);
    }
}

fn last(raw: &str) -> String {
    let trimmed = raw.trim_start_matches('<').trim_end_matches('>');
    trimmed.rsplit(['#', '/', ':']).next().unwrap_or(trimmed).to_string()
}

/// The reporter's file as it was sent, and with 11 individuals.
#[test]
fn the_reporters_files_are_answered() {
    for (name, text) in [
        ("langstring-7.ofn", include_str!("issue15/langstring-7.ofn")),
        ("langstring-11.ofn", include_str!("issue15/langstring-11.ofn")),
    ] {
        for args in [&["--lenient"][..], &["--unknown-datatypes=free"][..]] {
            let start = Instant::now();
            let out = Command::new(env!("CARGO_BIN_EXE_km"))
                .env("KM_THREADS", "1")
                .arg("classify")
                .arg("--iris")
                .arg("full")
                .args(args)
                .arg(PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/issue15").join(name))
                .stdin(Stdio::null())
                .output()
                .expect("run km");
            assert!(out.status.success(), "{name} {args:?}: {}", String::from_utf8_lossy(&out.stderr));
            assert!(start.elapsed() < Duration::from_secs(30), "{name} {args:?}: {:?}", start.elapsed());
            let value: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
            assert_eq!(value["consistent"], true, "{name}");
            assert!(value["unsatisfiable"].as_array().unwrap().is_empty(), "{name}");
            let subs: BTreeSet<(String, String)> = value["subsumptions"]
                .as_array()
                .unwrap()
                .iter()
                .map(|pair| (last(pair[0].as_str().unwrap()), last(pair[1].as_str().unwrap())))
                .filter(|(_, sup)| sup != "Thing")
                .collect();
            let expected: BTreeSet<(String, String)> =
                [("Modifier", "Argument"), ("Numbered", "Argument")].iter().map(|(a, b)| (a.to_string(), b.to_string())).collect();
            assert_eq!(subs, expected, "{name} {args:?}");
        }
        assert!(text.contains("rdf:langString"));
    }
}

fn document(body: &str) -> String {
    format!(
        "Prefix(:=<http://ex.org/i15#>)\nPrefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)\n\
         Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)\nPrefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n\
         Ontology(<http://ex.org/i15>\n\
         Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C))\n\
         Declaration(DataProperty(:p)) Declaration(ObjectProperty(:r))\n\
         Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b)) Declaration(NamedIndividual(:c))\n{body}\n)\n"
    )
}

/// Axioms, the answer when `rdf:langString` is an arbitrary set of data
/// values (the reading of `free`), and whether KM must answer (`false`: an
/// honest refusal, exit code 3, is accepted; a wrong answer never). Several
/// of these have another answer when `rdf:langString` is read with its RDF
/// 1.1 value space (the language-tagged strings); that reading is noted. KM
/// does not claim it: a datatype outside the OWL 2 map is free or rejected.
fn langstring_cases() -> Vec<(&'static str, &'static str, Answer, bool)> {
    vec![
        // RDF 1.1: inconsistent (a plain string is not language-tagged).
        (
            "range and a plain string",
            "DataPropertyRange(:p rdf:langString) DataPropertyAssertion(:p :a \"x\") SubClassOf(:C :B)",
            consistent(&[], &[("C", "B")]),
            true,
        ),
        (
            "range and a language-tagged string",
            "DataPropertyRange(:p rdf:langString) DataPropertyAssertion(:p :a \"x\"@en) SubClassOf(:C :B)",
            consistent(&[], &[("C", "B")]),
            true,
        ),
        // RDF 1.1: inconsistent.
        (
            "range and an integer",
            "DataPropertyRange(:p rdf:langString) DataPropertyAssertion(:p :a \"1\"^^xsd:integer) SubClassOf(:C :B)",
            consistent(&[], &[("C", "B")]),
            true,
        ),
        // RDF 1.1: A unsatisfiable.
        (
            "some value in it, all values strings",
            "SubClassOf(:A DataSomeValuesFrom(:p rdf:langString)) SubClassOf(:A DataAllValuesFrom(:p xsd:string)) SubClassOf(:C :B)",
            consistent(&[], &[("C", "B")]),
            true,
        ),
        (
            "some value in it, all values plain literals",
            "SubClassOf(:A DataSomeValuesFrom(:p rdf:langString)) SubClassOf(:A DataAllValuesFrom(:p rdf:PlainLiteral)) SubClassOf(:C :B)",
            consistent(&[], &[("C", "B")]),
            true,
        ),
        // RDF 1.1: A unsatisfiable.
        (
            "at least one value in it, range string",
            "SubClassOf(:A DataMinCardinality(1 :p rdf:langString)) DataPropertyRange(:p xsd:string) SubClassOf(:C :B)",
            consistent(&[], &[("C", "B")]),
            true,
        ),
        (
            "all values in it, a language-tagged value",
            "SubClassOf(:A DataHasValue(:p \"x\"@en)) SubClassOf(:A DataAllValuesFrom(:p rdf:langString)) SubClassOf(:C :A)",
            consistent(&[], &[("C", "A")]),
            true,
        ),
        // RDF 1.1: A and C unsatisfiable.
        (
            "all values in it, a plain value",
            "SubClassOf(:A DataHasValue(:p \"x\")) SubClassOf(:A DataAllValuesFrom(:p rdf:langString)) SubClassOf(:C :A)",
            consistent(&[], &[("C", "A")]),
            true,
        ),
        // On the left the set may be empty: A is not below B. RDF 1.1: A below B.
        (
            "on the left, a language-tagged value",
            "SubClassOf(DataSomeValuesFrom(:p rdf:langString) :B) SubClassOf(:A DataHasValue(:p \"x\"@en)) SubClassOf(:C :B)",
            consistent(&[], &[("C", "B")]),
            true,
        ),
        // RDF 1.1: inconsistent.
        (
            "on the left, an asserted language-tagged value",
            "SubClassOf(DataSomeValuesFrom(:p rdf:langString) :B) DataPropertyAssertion(:p :a \"x\"@en) \
             DisjointClasses(:B :C) ClassAssertion(:C :a)",
            consistent(&[], &[]),
            false,
        ),
        // RDF 1.1: A unsatisfiable (the two ranges are the same set).
        (
            "its complement against plain literal without string",
            "SubClassOf(:A DataSomeValuesFrom(:p DataIntersectionOf(rdf:PlainLiteral DataComplementOf(xsd:string)))) \
             SubClassOf(:A DataAllValuesFrom(:p DataComplementOf(rdf:langString))) SubClassOf(:C :B)",
            consistent(&[], &[("C", "B")]),
            true,
        ),
        // A literal typed with it is one unknown value; it may be an integer.
        (
            "a literal typed with it",
            "DataPropertyAssertion(:p :a \"x\"^^rdf:langString) DataPropertyRange(:p xsd:integer) SubClassOf(:C :B)",
            consistent(&[], &[("C", "B")]),
            true,
        ),
        // Two different language-tagged strings on a functional property:
        // inconsistent under every reading.
        (
            "functional property, two language-tagged values",
            "FunctionalDataProperty(:p) DataPropertyRange(:p rdf:langString) DataPropertyAssertion(:p :a \"x\"@en) \
             DataPropertyAssertion(:p :a \"x\"@fr) SubClassOf(:C :B)",
            Answer::Inconsistent,
            true,
        ),
        // RDF 1.1: A below B.
        (
            "definition by at least one value in it",
            "EquivalentClasses(:B DataMinCardinality(1 :p rdf:langString)) SubClassOf(:A DataHasValue(:p \"x\"@en)) SubClassOf(:C :B)",
            consistent(&[], &[("C", "B")]),
            true,
        ),
        // The set may be empty. RDF 1.1: A and C unsatisfiable.
        (
            "no value in it, a language-tagged value",
            "SubClassOf(:A DataMaxCardinality(0 :p rdf:langString)) SubClassOf(:A DataHasValue(:p \"x\"@en)) SubClassOf(:C :A)",
            consistent(&[], &[("C", "A")]),
            true,
        ),
        // RDF 1.1: A unsatisfiable.
        (
            "in a union",
            "SubClassOf(:A DataSomeValuesFrom(:p DataUnionOf(rdf:langString xsd:integer))) \
             SubClassOf(:A DataAllValuesFrom(:p xsd:string)) SubClassOf(:C :B)",
            consistent(&[], &[("C", "B")]),
            true,
        ),
        (
            "an enumerated language-tagged value",
            "SubClassOf(:A DataSomeValuesFrom(:p DataOneOf(\"x\"@en))) SubClassOf(:A DataAllValuesFrom(:p rdf:langString)) SubClassOf(:C :A)",
            consistent(&[], &[("C", "A")]),
            true,
        ),
        // Both sides, and a functional property with different values: the
        // individuals are different, z has a value outside the set, x1 and
        // x2 have values in it; z's value is x2's, so inconsistent under
        // every reading.
        (
            "both sides with a functional property",
            "FunctionalDataProperty(:p) SubClassOf(:A DataSomeValuesFrom(:p rdf:langString)) \
             SubClassOf(:B DataAllValuesFrom(:p DataComplementOf(rdf:langString))) \
             ClassAssertion(:A :a) DataPropertyAssertion(:p :a \"1.5\"^^xsd:double) \
             ClassAssertion(:A :b) DataPropertyAssertion(:p :b \"2.5\"^^xsd:double) \
             ClassAssertion(:B :c) DataPropertyAssertion(:p :c \"2.5\"^^xsd:double)",
            Answer::Inconsistent,
            false,
        ),
    ]
}

/// Under `--lenient` and `--unknown-datatypes=free`: the answer of the free
/// reading or an honest refusal, never another answer and never a run that
/// does not end. Without a flag: rejected as not OWL 2 DL.
#[test]
fn rdf_langstring_is_a_free_datatype() {
    for (name, body, expected, must_answer) in langstring_cases() {
        let text = document(body);
        for args in [&["--lenient"][..], &["--unknown-datatypes=free"][..], &["--unknown-datatypes=free", "--lenient"][..]] {
            let run = run_km(&text, args, &[], Duration::from_secs(60));
            match run.code {
                Some(0) => assert_eq!(run.answer.as_ref(), Some(&expected), "{name} {args:?}: {}", run.stderr),
                Some(3) => assert!(!must_answer, "{name} {args:?} declined: {}", run.stderr),
                other => panic!("{name} {args:?}: exit {other:?} after {:?}: {}", run.elapsed, run.stderr),
            }
        }
        let strict = run_km(&text, &[], &[], Duration::from_secs(60));
        assert_eq!(strict.code, Some(2), "{name}: {}", strict.stderr);
    }
}

/// The same answers with `rdf:langString` replaced by a user datatype and by
/// `xsd:gDay`: it has no special reading.
#[test]
fn rdf_langstring_behaves_like_any_other_unknown_datatype() {
    for (name, body, _, _) in langstring_cases() {
        if body.contains("^^rdf:langString") {
            continue;
        }
        let run = run_km(&document(body), &["--lenient"], &[], Duration::from_secs(60));
        for other in ["xsd:gDay", "<http://ex.org/dt#custom>"] {
            let text = document(&body.replace("rdf:langString", other));
            let same = run_km(&text, &["--lenient"], &[], Duration::from_secs(60));
            assert_eq!(run.code, same.code, "{name} with {other}: {} / {}", run.stderr, same.stderr);
            assert_eq!(run.answer, same.answer, "{name} with {other}");
        }
    }
}
