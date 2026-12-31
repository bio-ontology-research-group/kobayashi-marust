//! Regression tests for the findings of review r6 (release 2.1.6).
//!
//! 1. A literal of `rdf:PlainLiteral` in OWL/XML. The text of a `Literal`
//!    element is the lexical form, and a lexical form of `rdf:PlainLiteral`
//!    ends with `@` and an empty or well-formed language tag. Up to 2.1.5 the
//!    OWL/XML reader took `x@en` with that datatype as the plain string
//!    `x@en`; the functional-syntax reader took it as `x` with the tag `en`.
//!    Four of the reviewer's eight cases had opposite answers in the two
//!    syntaxes. Every syntax now gives the answer of the functional one.
//! 2. A property range of a datatype outside the OWL 2 map next to an
//!    asserted value: `classify` answered, `--realize`, `--values`,
//!    `--different`, `--data-properties`, `--properties` and the sessions
//!    declined. They now give the answer of the same ontology with
//!    `rdfs:Literal` in the place of the datatype, which is exact.
//! 3. `km --version`, which the Protégé plugin reads.
use std::collections::BTreeSet;
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};

static SEQ: AtomicUsize = AtomicUsize::new(0);

const RDF: &str = "http://www.w3.org/1999/02/22-rdf-syntax-ns#";
const XSD: &str = "http://www.w3.org/2001/XMLSchema#";

fn km() -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_km"));
    for (key, _) in std::env::vars() {
        if key.starts_with("KM_") {
            cmd.env_remove(key);
        }
    }
    cmd.env("KM_THREADS", "1");
    cmd
}

fn fixture(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/review_r6").join(name)
}

fn temp(text: &str, extension: &str) -> PathBuf {
    let id = SEQ.fetch_add(1, Ordering::Relaxed);
    let path = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("r6_{}_{}.{}", std::process::id(), id, extension));
    std::fs::write(&path, text).unwrap();
    path
}

/// Exit code and, for exit code 0, the parsed standard output.
fn classify(path: &std::path::Path, args: &[&str]) -> (Option<i32>, Option<serde_json::Value>, String) {
    let output = km()
        .arg("classify")
        .arg("--iris")
        .arg("full")
        .args(args)
        .arg(path)
        .stdin(Stdio::null())
        .output()
        .expect("run km");
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    let value = if output.status.success() {
        Some(serde_json::from_slice::<serde_json::Value>(&output.stdout).unwrap_or_else(|error| {
            panic!("{}: not JSON ({error}): {}", path.display(), String::from_utf8_lossy(&output.stdout))
        }))
    } else {
        None
    };
    (output.status.code(), value, stderr)
}

/// The answer of `km classify`, or `None` when it declines (exit 3) or is
/// still running after `limit` (it is stopped then). Any other exit fails.
fn classify_within(path: &std::path::Path, args: &[&str], limit: std::time::Duration) -> Option<serde_json::Value> {
    let out = temp("", "json");
    let mut child = km()
        .arg("classify")
        .arg("--iris")
        .arg("full")
        .args(args)
        .arg(path)
        .stdin(Stdio::null())
        .stdout(std::fs::File::create(&out).unwrap())
        .stderr(Stdio::null())
        .spawn()
        .expect("run km");
    let started = std::time::Instant::now();
    let status = loop {
        if let Some(status) = child.try_wait().unwrap() {
            break Some(status);
        }
        if started.elapsed() >= limit {
            let _ = child.kill();
            let _ = child.wait();
            break None;
        }
        std::thread::sleep(std::time::Duration::from_millis(20));
    };
    let text = std::fs::read_to_string(&out).unwrap();
    let _ = std::fs::remove_file(&out);
    match status?.code() {
        Some(0) => Some(serde_json::from_str(&text).unwrap_or_else(|error| panic!("{}: not JSON ({error}): {text}", path.display()))),
        Some(3) => None,
        other => panic!("{} {args:?}: exit {other:?}", path.display()),
    }
}

/// Consistency, unsatisfiable classes and subsumptions of an answer.
fn core(value: &serde_json::Value) -> (bool, BTreeSet<String>, BTreeSet<(String, String)>) {
    let bare = |v: &serde_json::Value| v.as_str().unwrap().trim_matches(['<', '>']).to_string();
    (
        value["consistent"].as_bool().unwrap(),
        value["unsatisfiable"].as_array().unwrap().iter().map(bare).collect(),
        value["subsumptions"]
            .as_array()
            .unwrap()
            .iter()
            .map(|pair| (bare(&pair[0]), bare(&pair[1])))
            .collect(),
    )
}

const MODES: &[&[&str]] = &[&[], &["--lenient"], &["--unknown-datatypes=free"]];

/// The reviewer's files: the expected consistency is by the OWL 2 reading,
/// `"x@en"^^rdf:PlainLiteral` = `"x"@en` and `"x@"^^rdf:PlainLiteral` =
/// `"x"^^xsd:string`, and both syntaxes give it.
#[test]
fn the_reviewers_owl_xml_cases_agree_with_functional_syntax() {
    let cases = [
        // range xsd:string, value "x"@en: a tagged string is not in xsd:string.
        ("x1_str_plainlit_tagged", false),
        ("x2_int_plainlit_tagged", false),
        // "x@" is the string x.
        ("x3_str_plainlit_empty", true),
        // range not xsd:string, value "x"@en.
        ("x4_notstr_plainlit_tagged", true),
        ("x5_notstr_plainlit_empty", false),
        // the spelling with xml:lang, read correctly before.
        ("x6_str_lang_attr", false),
        // range {"x"@en}, the same literal in the other spelling.
        ("x7_oneof", true),
        // range {"x@en"^^xsd:string}, a different value.
        ("x8_oneof_str", false),
    ];
    for (name, consistent) in cases {
        for mode in MODES {
            let (code_f, functional, err_f) = classify(&fixture(&format!("{name}.ofn")), mode);
            let (code_x, xml, err_x) = classify(&fixture(&format!("{name}.owx")), mode);
            let functional = functional.unwrap_or_else(|| panic!("{name}.ofn {mode:?}: exit {code_f:?}: {err_f}"));
            let xml = xml.unwrap_or_else(|| panic!("{name}.owx {mode:?}: exit {code_x:?}: {err_x}"));
            assert_eq!(core(&functional).0, consistent, "{name}.ofn {mode:?}: {functional}");
            assert_eq!(core(&xml), core(&functional), "{name}.owx {mode:?}: {xml} against {functional}");
        }
    }
}

fn ofn(body: &str) -> String {
    format!(
        "Prefix(:=<http://ex.org/r6#>)\nPrefix(xsd:=<{XSD}>)\nPrefix(rdf:=<{RDF}>)\n\
         Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)\nOntology(<http://ex.org/r6>\n\
         Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C))\n\
         Declaration(DataProperty(:p)) Declaration(DataProperty(:q))\n\
         Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b)) Declaration(NamedIndividual(:c))\n\
         SubClassOf(:C :B)\n{body}\n)\n"
    )
}

fn owx(body: &str) -> String {
    let mut text = String::from(
        "<?xml version=\"1.0\"?>\n<Ontology xmlns=\"http://www.w3.org/2002/07/owl#\" \
         xml:base=\"http://ex.org/r6\" ontologyIRI=\"http://ex.org/r6\">\n",
    );
    for class in ["A", "B", "C"] {
        text += &format!("<Declaration><Class IRI=\"http://ex.org/r6#{class}\"/></Declaration>\n");
    }
    for property in ["p", "q"] {
        text += &format!("<Declaration><DataProperty IRI=\"http://ex.org/r6#{property}\"/></Declaration>\n");
    }
    for individual in ["a", "b", "c"] {
        text += &format!("<Declaration><NamedIndividual IRI=\"http://ex.org/r6#{individual}\"/></Declaration>\n");
    }
    text += "<SubClassOf><Class IRI=\"http://ex.org/r6#C\"/><Class IRI=\"http://ex.org/r6#B\"/></SubClassOf>\n";
    text += body;
    text += "\n</Ontology>\n";
    text
}

fn owx_literal(attributes: &str, text: &str) -> String {
    format!("<Literal{attributes}>{text}</Literal>")
}

fn owx_range_one_of(literal: &str) -> String {
    format!(
        "<DataPropertyRange><DataProperty IRI=\"http://ex.org/r6#p\"/><DataOneOf>{literal}</DataOneOf></DataPropertyRange>"
    )
}

fn owx_value(literal: &str) -> String {
    format!(
        "<DataPropertyAssertion><DataProperty IRI=\"http://ex.org/r6#p\"/>\
         <NamedIndividual IRI=\"http://ex.org/r6#a\"/>{literal}</DataPropertyAssertion>"
    )
}

/// One value against a one-value range: consistent exactly when the two
/// literals are one data value. Each OWL/XML spelling against each
/// functional spelling.
#[test]
fn spellings_of_one_literal_are_one_value_in_owl_xml() {
    let plain = format!(" datatypeIRI=\"{RDF}PlainLiteral\"");
    let string = format!(" datatypeIRI=\"{XSD}string\"");
    let tagged = format!(" xml:lang=\"en\" datatypeIRI=\"{RDF}PlainLiteral\"");
    // (OWL/XML literal, the same literal in functional syntax)
    let spellings: Vec<(String, &str)> = vec![
        (owx_literal(&plain, "x@en"), "\"x\"@en"),
        (owx_literal(&tagged, "x"), "\"x\"@en"),
        (owx_literal(" xml:lang=\"en\"", "x"), "\"x\"@en"),
        (owx_literal(&plain, "x@"), "\"x\""),
        (owx_literal(&string, "x"), "\"x\""),
        (owx_literal("", "x"), "\"x\""),
        (owx_literal(&string, "x@en"), "\"x@en\""),
        (owx_literal("", "x@en"), "\"x@en\""),
        (owx_literal(&plain, "x@y@en"), "\"x@y\"@en"),
        (owx_literal(&plain, "x@en-GB"), "\"x\"@en-GB"),
        // The tag is compared without regard to case.
        (owx_literal(&plain, "x@EN"), "\"x\"@en"),
        // A text with xml:lang is the string itself, whatever it contains.
        (owx_literal(&tagged, "x@fr"), "\"x@fr\"@en"),
        // Not a lexical form of rdf:PlainLiteral (no final tag): the plain
        // string, as version 3 of the OWL API wrote it.
        (owx_literal(&plain, "x"), "\"x\""),
        (owx_literal(&plain, "a@b.c"), "\"a@b.c\""),
        (owx_literal(&plain, "see x@en for more"), "\"see x@en for more\""),
    ];
    let values = ["\"x\"@en", "\"x\"", "\"x@en\"", "\"x@y\"@en", "\"x\"@en-GB", "\"x@fr\"@en", "\"a@b.c\"",
        "\"see x@en for more\"", "\"x@en\"^^rdf:PlainLiteral", "\"x@\"^^rdf:PlainLiteral",
        "\"x\"^^xsd:string"];
    let same = |a: &str, b: &str| {
        let norm = |v: &str| match v {
            "\"x@en\"^^rdf:PlainLiteral" => "\"x\"@en".to_string(),
            "\"x@\"^^rdf:PlainLiteral" | "\"x\"^^xsd:string" => "\"x\"".to_string(),
            other => other.to_string(),
        };
        norm(a) == norm(b)
    };
    for (xml, meaning) in &spellings {
        for value in values {
            let expected = same(meaning, value);
            // The OWL/XML literal as the asserted value, the functional one as the range ...
            let as_value = temp(
                &owx(&format!(
                    "{}\n{}",
                    owx_value(xml),
                    "<DataPropertyRange><DataProperty IRI=\"http://ex.org/r6#q\"/>\
                     <Datatype IRI=\"http://www.w3.org/2001/XMLSchema#string\"/></DataPropertyRange>"
                )),
                "owx",
            );
            let (code, answer, err) = classify(&as_value, &[]);
            let answer = answer.unwrap_or_else(|| panic!("{xml}: exit {code:?}: {err}"));
            assert!(core(&answer).0, "{xml}: {answer}");
            let _ = std::fs::remove_file(&as_value);
            // ... compared through the functional twin of the whole ontology.
            let twin = temp(
                &ofn(&format!("DataPropertyRange(:p DataOneOf({value}))\nDataPropertyAssertion(:p :a {meaning})")),
                "ofn",
            );
            let (code, twin_answer, err) = classify(&twin, &[]);
            let twin_answer = twin_answer.unwrap_or_else(|| panic!("{meaning} in {{{value}}}: exit {code:?}: {err}"));
            assert_eq!(core(&twin_answer).0, expected, "functional: {meaning} in {{{value}}}: {twin_answer}");
            let _ = std::fs::remove_file(&twin);
            // The OWL/XML literal as the range, each OWL/XML spelling of the
            // same meaning as the value.
            for (other, other_meaning) in &spellings {
                if other_meaning != &value {
                    continue;
                }
                let both = temp(&owx(&format!("{}\n{}", owx_range_one_of(xml), owx_value(other))), "owx");
                let (code, answer, err) = classify(&both, &[]);
                let answer = answer.unwrap_or_else(|| panic!("{xml} / {other}: exit {code:?}: {err}"));
                assert_eq!(core(&answer).0, expected, "range {{{xml}}}, value {other}: {answer}");
                let _ = std::fs::remove_file(&both);
            }
        }
    }
}

/// The typed spelling in Turtle and RDF/XML is the typed literal of the
/// functional syntax: the same answers.
#[test]
fn the_typed_spelling_in_rdf_agrees_with_functional_syntax() {
    for (lexical, range, consistent) in [
        ("x@en", "string", false),
        ("x@", "string", true),
        ("x@en", "integer", false),
        ("x@en", "token", false),
    ] {
        let turtle = format!(
            "@prefix : <http://ex.org/r6#> .\n@prefix owl: <http://www.w3.org/2002/07/owl#> .\n\
             @prefix rdf: <{RDF}> .\n@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .\n\
             @prefix xsd: <{XSD}> .\n<http://ex.org/r6> a owl:Ontology .\n\
             :B a owl:Class . :C a owl:Class ; rdfs:subClassOf :B .\n\
             :p a owl:DatatypeProperty ; rdfs:range xsd:{range} .\n\
             :a a owl:NamedIndividual ; :p \"{lexical}\"^^rdf:PlainLiteral .\n"
        );
        let rdf_xml = format!(
            "<?xml version=\"1.0\"?>\n<rdf:RDF xmlns:rdf=\"{RDF}\" xmlns:rdfs=\"http://www.w3.org/2000/01/rdf-schema#\" \
             xmlns:owl=\"http://www.w3.org/2002/07/owl#\" xmlns=\"http://ex.org/r6#\">\n\
             <owl:Ontology rdf:about=\"http://ex.org/r6\"/>\n\
             <owl:Class rdf:about=\"http://ex.org/r6#B\"/>\n\
             <owl:Class rdf:about=\"http://ex.org/r6#C\"><rdfs:subClassOf rdf:resource=\"http://ex.org/r6#B\"/></owl:Class>\n\
             <owl:DatatypeProperty rdf:about=\"http://ex.org/r6#p\"><rdfs:range rdf:resource=\"{XSD}{range}\"/></owl:DatatypeProperty>\n\
             <owl:NamedIndividual rdf:about=\"http://ex.org/r6#a\"><p rdf:datatype=\"{RDF}PlainLiteral\">{lexical}</p></owl:NamedIndividual>\n\
             </rdf:RDF>\n"
        );
        let functional = format!(
            "Prefix(:=<http://ex.org/r6#>)\nOntology(<http://ex.org/r6>\nDeclaration(Class(:B)) Declaration(Class(:C))\n\
             Declaration(DataProperty(:p)) Declaration(NamedIndividual(:a))\nSubClassOf(:C :B)\n\
             DataPropertyRange(:p <{XSD}{range}>)\nDataPropertyAssertion(:p :a \"{lexical}\"^^<{RDF}PlainLiteral>)\n)\n"
        );
        let mut answers = Vec::new();
        for (text, extension) in [(&functional, "ofn"), (&turtle, "ttl"), (&rdf_xml, "rdf")] {
            let path = temp(text, extension);
            let (code, answer, err) = classify(&path, &[]);
            let answer = answer.unwrap_or_else(|| panic!("{lexical} {range} .{extension}: exit {code:?}: {err}"));
            assert_eq!(core(&answer).0, consistent, "{lexical} {range} .{extension}: {answer}");
            answers.push(core(&answer));
            let _ = std::fs::remove_file(&path);
        }
        assert!(answers.windows(2).all(|pair| pair[0] == pair[1]), "{lexical} {range}: {answers:?}");
    }
}

/// A text that is not a lexical form of `rdf:PlainLiteral` is refused in
/// functional syntax, Turtle and RDF/XML, as before. Only OWL/XML has the
/// old spelling of the OWL API (tested above).
#[test]
fn a_text_outside_the_lexical_space_is_still_refused_outside_owl_xml() {
    let functional = ofn("DataPropertyAssertion(:p :a \"x\"^^rdf:PlainLiteral)");
    let path = temp(&functional, "ofn");
    let (code, answer, err) = classify(&path, &[]);
    assert_eq!(code, Some(2), "{answer:?} {err}");
    assert!(err.contains("lexical space of rdf:PlainLiteral"), "{err}");
    let _ = std::fs::remove_file(&path);
}

fn without_notes(mut value: serde_json::Value) -> serde_json::Value {
    if let Some(object) = value.as_object_mut() {
        object.remove("lenient");
    }
    value
}

/// A datatype outside the OWL 2 map in weakening positions only, next to
/// asserted values: every mode gives the answer of the ontology with
/// `rdfs:Literal` in its place. Before 2.1.6 the modes other than the plain
/// classification declined (exit 3).
#[test]
fn a_free_range_is_answered_by_every_mode_like_the_top_range() {
    let bodies = [
        "DataPropertyRange(:p %D) DataPropertyAssertion(:p :a \"x\")",
        "DataPropertyRange(:p %D) DataPropertyAssertion(:p :a \"x\"@en) DataPropertyAssertion(:p :b \"1\"^^xsd:integer)",
        "DataPropertyRange(:p %D) SubDataPropertyOf(:q :p) DataPropertyAssertion(:q :a \"x\") \
         DataPropertyAssertion(:p :b \"1\"^^xsd:integer) ClassAssertion(:C :a) \
         SubClassOf(DataSomeValuesFrom(:p rdfs:Literal) :B) SubClassOf(:A DataSomeValuesFrom(:q %D)) \
         ClassAssertion(:A :c) DifferentIndividuals(:a :b)",
        "SubClassOf(:A DataAllValuesFrom(:p %D)) ClassAssertion(:A :a) DataPropertyAssertion(:p :a \"x\") \
         FunctionalDataProperty(:p) DataPropertyAssertion(:p :b \"x\") SameIndividual(:b :c)",
    ];
    let datatypes = [format!("{RDF}langString"), format!("{XSD}date"), "http://ex.org/r6#mine".to_string()];
    let commands: &[&[&str]] = &[
        &[],
        &["--realize"],
        &["--realize=direct"],
        &["--values"],
        &["--different"],
        &["--data-properties"],
        &["--properties"],
        &["--realize", "--values", "--different"],
    ];
    for body in bodies {
        let top = temp(&ofn(&body.replace("%D", "rdfs:Literal")), "ofn");
        for datatype in &datatypes {
            let declared = if datatype.starts_with("http://ex.org/") {
                format!("Declaration(Datatype(<{datatype}>)) ")
            } else {
                String::new()
            };
            let free = temp(&ofn(&format!("{declared}{}", body.replace("%D", &format!("<{datatype}>")))), "ofn");
            for flag in ["--lenient", "--unknown-datatypes=free"] {
                for command in commands {
                    let mut args = vec![flag];
                    args.extend_from_slice(command);
                    let (code_top, expected, err_top) = classify(&top, &args);
                    // A mode that declines the top range itself is not the
                    // subject here; it must then decline the free one too.
                    let Some(expected) = expected else {
                        assert_eq!(code_top, Some(3), "rdfs:Literal, {body} {args:?}: {err_top}");
                        let (code, answer, _) = classify(&free, &args);
                        assert!(answer.is_none() && code == Some(3), "{datatype}, {body} {args:?}: {answer:?}");
                        continue;
                    };
                    let (code, answer, err) = classify(&free, &args);
                    let answer =
                        answer.unwrap_or_else(|| panic!("{datatype}, {body} {args:?}: exit {code:?}: {err}"));
                    assert_eq!(
                        without_notes(answer.clone()),
                        without_notes(expected.clone()),
                        "{datatype}, {body} {args:?}"
                    );
                }
            }
            // Without a flag it is not OWL 2 DL, in every mode.
            for command in commands {
                let (code, answer, _) = classify(&free, command);
                assert_eq!(code, Some(2), "{datatype} {command:?} without a flag: {answer:?}");
            }
            let _ = std::fs::remove_file(&free);
        }
        let _ = std::fs::remove_file(&top);
    }
}

/// Where the datatype also occurs in a position that does not weaken, no
/// mode may answer as if it were all data values: each mode declines or
/// gives the answer of the plain classification's reading.
#[test]
fn a_free_datatype_on_both_sides_is_not_widened_in_any_mode() {
    // p has a value outside D for a, and every p value of a is in D:
    // inconsistent under every reading; with D read as all values the
    // complement is empty and it is inconsistent as well. The discriminating
    // case: A = "has a p value in D", a has a p value. Under "D = all" a is
    // in A; under the free reading that does not follow.
    let body = "EquivalentClasses(:A DataSomeValuesFrom(:p %D)) DataPropertyRange(:q %D) \
                DataPropertyAssertion(:p :a \"x\") DataPropertyAssertion(:q :b \"y\")";
    let a_is_typed_a = |value: &serde_json::Value| {
        value["types"].as_array().is_some_and(|rows| {
            rows.iter().any(|row| {
                row[0].as_str().is_some_and(|name| name.trim_end_matches('>').ends_with("#a"))
                    && row[1].as_str().is_some_and(|name| name.trim_end_matches('>').ends_with("#A"))
            })
        })
    };
    // Control: with all data values in the place of D, a is in A, and the
    // output shows it in the place this test looks at.
    let top = temp(&ofn(&body.replace("%D", "rdfs:Literal")), "ofn");
    let (code, answer, err) = classify(&top, &["--lenient", "--realize"]);
    let answer = answer.unwrap_or_else(|| panic!("control: exit {code:?}: {err}"));
    assert!(a_is_typed_a(&answer), "control: {answer}");
    let _ = std::fs::remove_file(&top);
    for datatype in [format!("{RDF}langString"), format!("{XSD}date")] {
        let path = temp(&ofn(&body.replace("%D", &format!("<{datatype}>"))), "ofn");
        for flag in ["--lenient", "--unknown-datatypes=free"] {
            for command in ["--realize", "--values", "--different", "--data-properties", "--properties"] {
                let (code, answer, err) = classify(&path, &[flag, command]);
                match answer {
                    None => assert_eq!(code, Some(3), "{datatype} {flag} {command}: {err}"),
                    Some(value) => assert!(
                        !a_is_typed_a(&value),
                        "{datatype} {flag} {command}: a is reported in A, which holds only for D = all values: {value}"
                    ),
                }
            }
        }
        let _ = std::fs::remove_file(&path);
    }
}

fn session(lines: &[serde_json::Value], flags: &[&str]) -> Vec<serde_json::Value> {
    let mut child = km()
        .arg("incremental-source")
        .args(flags)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .expect("start a session");
    {
        let mut stdin = child.stdin.take().unwrap();
        for line in lines {
            writeln!(stdin, "{line}").unwrap();
        }
    }
    let output = child.wait_with_output().unwrap();
    String::from_utf8_lossy(&output.stdout)
        .lines()
        .filter(|line| !line.trim().is_empty())
        .map(|line| serde_json::from_str(line).unwrap_or_else(|error| panic!("{line}: {error}")))
        .collect()
}

/// The session the Protégé plugin uses (`--lenient --unknown-datatypes=free`):
/// a range of `rdf:langString` next to a value is classified, with the
/// answer of the `rdfs:Literal` twin. 2.1.6 before this repair declined it
/// ("clause(s) were dropped"); 2.1.5 called it inconsistent.
#[test]
fn the_lenient_session_classifies_a_free_range_with_a_value() {
    let body = "DataPropertyRange(:p %D) DataPropertyAssertion(:p :a \"x\") DataPropertyAssertion(:p :b \"y\"@en) \
                ClassAssertion(:C :a)";
    let init = |datatype: &str| {
        vec![
            serde_json::json!({"op": "init", "lenient": true, "unknown_datatypes": "free",
                "functional_syntax": ofn(&body.replace("%D", datatype))}),
            serde_json::json!({"op": "classify"}),
        ]
    };
    let flags = ["--lenient", "--unknown-datatypes=free"];
    let top = session(&init("rdfs:Literal"), &flags);
    assert!(top.iter().all(|reply| reply["status"] == "ok"), "{top:?}");
    for datatype in ["rdf:langString", "xsd:date"] {
        let free = session(&init(datatype), &flags);
        assert_eq!(free.len(), top.len(), "{datatype}: {free:?}");
        for (reply, expected) in free.iter().zip(&top) {
            assert_eq!(reply["status"], "ok", "{datatype}: {reply}");
            assert!(expected["result"]["consistent"].is_boolean(), "{expected}");
            assert_eq!(
                without_notes(reply["result"].clone()),
                without_notes(expected["result"].clone()),
                "{datatype}: {reply} against {expected}"
            );
        }
    }
}

/// Seven cases of the review with a disjointness whose operands differ only
/// in an unknown datatype, so that reading the datatype as `rdfs:Literal`
/// makes two operands the same expression (`j_dj_some`:
/// `DisjointClasses(B, not (some p rdf:langString), not (some p rdfs:Literal))`
/// with an individual without a `p` value is inconsistent under every
/// reading). A file is written apart into binary axioms before any rewrite;
/// a session hands over its document as written, and the first version of
/// the rewrite for sessions read the widened axiom as a set of two operands:
/// consistent, a wrong answer. The session must give what `classify` gives,
/// and that is what the reviewer worked out by hand.
#[test]
fn the_lenient_session_agrees_with_classify_on_a_disjointness_over_free_datatypes() {
    let expected: [(&str, bool, &[&str]); 7] = [
        ("j_dj_all", true, &["A"]),
        ("j_dj_min", false, &[]),
        ("j_dj_some", false, &[]),
        ("j_dj_some_cls", true, &["A"]),
        ("j_dj_two_free", true, &["A"]),
        ("j_dj_union", true, &["A"]),
        ("j_du", true, &["A", "C"]),
    ];
    let flags = ["--lenient", "--unknown-datatypes=free"];
    for (name, consistent, unsatisfiable) in expected {
        let path = fixture(&format!("{name}.ofn"));
        let (code, value, stderr) = classify(&path, &flags);
        let value = value.unwrap_or_else(|| panic!("{name}: classify gave no answer ({code:?}): {stderr}"));
        let answer = core(&value);
        assert_eq!(answer.0, consistent, "{name}: classify {value}");
        if consistent {
            let names: BTreeSet<String> =
                answer.1.iter().map(|iri| iri.rsplit(['#', ':']).next().unwrap().to_string()).collect();
            let wanted: BTreeSet<String> = unsatisfiable.iter().map(|s| s.to_string()).collect();
            assert_eq!(names, wanted, "{name}: classify {value}");
        }
        for extra in [&["--realize"][..], &["--values"], &["--different"], &["--data-properties"], &["--properties"]] {
            let mut args = flags.to_vec();
            args.extend_from_slice(extra);
            // A mode may decline (exit 3) or not finish (`--different` has no
            // limit of its own and runs long on two of these, as in 2.1.5);
            // an answer must be the one of `classify`.
            let Some(value) = classify_within(&path, &args, std::time::Duration::from_secs(20)) else {
                continue;
            };
            assert_eq!(core(&value), answer, "{name} {extra:?}: {value}");
        }
        let text = std::fs::read_to_string(&path).unwrap();
        let replies = session(
            &[
                serde_json::json!({"op": "init", "lenient": true, "unknown_datatypes": "free", "functional_syntax": text}),
                serde_json::json!({"op": "classify"}),
            ],
            &flags,
        );
        assert_eq!(replies.len(), 2, "{name}: {replies:?}");
        for reply in &replies {
            // A session may decline; an answer must be the one of `classify`.
            if reply["status"] != "ok" {
                continue;
            }
            let result = &reply["result"];
            assert_eq!(result["consistent"], consistent, "{name}: session {reply}");
            if consistent {
                let names: BTreeSet<String> = result["unsatisfiable"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|iri| iri.as_str().unwrap().rsplit(['#', ':']).next().unwrap().to_string())
                    .collect();
                let wanted: BTreeSet<String> = unsatisfiable.iter().map(|s| s.to_string()).collect();
                assert_eq!(names, wanted, "{name}: session {reply}");
            }
        }
        // And the session does answer the two cases it got wrong.
        if matches!(name, "j_dj_min" | "j_dj_some") {
            assert!(replies.iter().all(|reply| reply["status"] == "ok"), "{name}: {replies:?}");
        }
    }
}

/// `km --version` prints one line, `km <version>`, and exits 0.
#[test]
fn the_version_is_one_line() {
    for flag in ["--version", "-V", "version"] {
        let output = km().arg(flag).stdin(Stdio::null()).output().unwrap();
        assert!(output.status.success(), "{flag}");
        assert_eq!(String::from_utf8_lossy(&output.stdout), format!("km {}\n", env!("CARGO_PKG_VERSION")), "{flag}");
        assert!(output.stderr.is_empty(), "{flag}");
    }
    // With anything after it, it is not the version request.
    let output = km().args(["--version", "x"]).stdin(Stdio::null()).output().unwrap();
    assert_eq!(output.status.code(), Some(2));
}
