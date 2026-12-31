//! Regression test for GitHub issue 16: the order of the axioms in the file
//! must not decide whether `km classify` answers.
//!
//! The Intelligence Task Ontology (37,269 class assertions over a TBox
//! without nominals) is answered in seconds through the ABox quotient. The
//! gate in front of the quotient looked at three windows of the source text
//! (start, middle, end) and wanted 1,000 assertion keywords in them. With the
//! assertions written where no window falls, the quotient was not tried and
//! every class test of the nominal route set up all individuals again: no
//! answer within the hour.
//!
//! The test writes one ontology of that shape (a class tree, a data property
//! tree that the front end rewrites and appends to the text, 11,000 typed
//! individuals, a few data values, two classes described by an individual)
//! in six orders and asks for the same bytes from every order, the quotient
//! in every order, and an answer in time. A second test writes the same
//! axioms with short names: 2.1.5 did not try the quotient below 4 MB of
//! text, whatever the number of assertions.
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

const CLASSES: usize = 3_000;
const PROPERTIES: usize = 1_500;
const INDIVIDUALS: usize = 11_000;
const TYPES: usize = 20;

struct Parts {
    head: String,
    tbox: Vec<String>,
    abox: Vec<String>,
}

/// `pad`: length of the filler in class and property names. 2.1.5 tried the
/// quotient only on sources of 4 MB and more, so the long spelling reaches
/// that size and the short one stays far below it.
fn parts(pad: usize) -> Parts {
    let pad = "x".repeat(pad);
    let class = |i: usize| format!(":Class_{i}_{pad}");
    let prop = |i: usize| format!(":prop_{i}_{pad}");
    let head = "Prefix(:=<http://ex.org/i16#>)\n\
                Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n\
                Ontology(<http://ex.org/i16>\n"
        .to_string();
    let mut tbox = Vec::new();
    for i in 0..CLASSES {
        tbox.push(format!("Declaration(Class({}))", class(i)));
        if i > 0 {
            tbox.push(format!("SubClassOf({} {})", class(i), class((i - 1) / 2)));
        }
    }
    for i in 0..PROPERTIES {
        tbox.push(format!("Declaration(DataProperty({}))", prop(i)));
        if i > 0 {
            tbox.push(format!("SubDataPropertyOf({} {})", prop(i), prop((i - 1) / 2)));
        }
    }
    for j in 0..TYPES {
        tbox.push(format!("Declaration(Class(:Type_{j}))"));
        tbox.push(format!("SubClassOf(:Type_{j} {})", class(100 + j)));
    }
    tbox.push("Declaration(ObjectProperty(:r))".to_string());
    tbox.push("Declaration(Class(:Defined))".to_string());
    tbox.push("Declaration(Class(:Below))".to_string());
    tbox.push("Declaration(Class(:Empty))".to_string());
    tbox.push(format!(
        "EquivalentClasses(:Defined ObjectIntersectionOf({} ObjectSomeValuesFrom(:r {})))",
        class(5),
        class(7)
    ));
    tbox.push(format!(
        "SubClassOf(:Below ObjectIntersectionOf({} ObjectSomeValuesFrom(:r {})))",
        class(11),
        class(15)
    ));
    // As in ITO, a few classes are described by a named individual. Such a
    // nominal in the TBox is what keeps the tableau from leaving the ABox
    // out of its class tests when the quotient is not tried.
    tbox.push(format!("SubClassOf({} ObjectHasValue(:r :i0))", class(21)));
    tbox.push(format!("SubClassOf({} ObjectHasValue(:r :i1))", class(22)));
    tbox.push(format!("DisjointClasses({} {})", class(1), class(2)));
    tbox.push(format!("SubClassOf(:Empty ObjectIntersectionOf({} {}))", class(3), class(6)));
    let mut abox = Vec::new();
    for i in 0..INDIVIDUALS {
        abox.push(format!("Declaration(NamedIndividual(:i{i}))"));
        abox.push(format!("ClassAssertion(:Type_{} :i{i})", i % TYPES));
    }
    for i in 0..15 {
        abox.push(format!("DataPropertyAssertion({} :i{i} \"note {i}\")", prop(i)));
    }
    Parts { head, tbox, abox }
}

fn document(head: &str, lines: &[&String]) -> String {
    let mut text = String::with_capacity(5 << 20);
    text.push_str(head);
    for line in lines {
        text.push_str(line);
        text.push('\n');
    }
    text.push_str(")\n");
    text
}

fn shuffled<'a>(lines: &[&'a String], seed: u64) -> Vec<&'a String> {
    let mut out = lines.to_vec();
    let mut state = seed;
    for i in (1..out.len()).rev() {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let j = ((state >> 33) as usize) % (i + 1);
        out.swap(i, j);
    }
    out
}

struct Run {
    ok: bool,
    stdout: Vec<u8>,
    stderr: String,
    elapsed: Duration,
}

fn run_km(name: &str, text: &str, cap: Duration) -> Run {
    let tmp = PathBuf::from(env!("CARGO_TARGET_TMPDIR"));
    let stem = format!("issue16_{}_{name}", std::process::id());
    let input = tmp.join(format!("{stem}.ofn"));
    let out = tmp.join(format!("{stem}.json"));
    let err = tmp.join(format!("{stem}.err"));
    std::fs::write(&input, text).unwrap();
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_km"));
    for (key, _) in std::env::vars() {
        if key.starts_with("KM_") {
            cmd.env_remove(key);
        }
    }
    // The command of the issue, with the timing lines on.
    cmd.env("KM_TIMING", "1")
        .args(["classify", "--json-edges", "--format", "functional", "--iris", "full"])
        .arg(&input)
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
        std::thread::sleep(Duration::from_millis(20));
    };
    let elapsed = start.elapsed();
    let run = Run {
        ok: status.is_some_and(|s| s.success()),
        stdout: std::fs::read(&out).unwrap_or_default(),
        stderr: std::fs::read_to_string(&err).unwrap_or_default(),
        elapsed,
    };
    // `KM_ISSUE16_KEEP=DIR` keeps the generated ontologies for a look by hand.
    if let Some(dir) = std::env::var_os("KM_ISSUE16_KEEP") {
        let _ = std::fs::copy(&input, PathBuf::from(dir).join(format!("issue16_{name}.ofn")));
    }
    for path in [&input, &out, &err] {
        let _ = std::fs::remove_file(path);
    }
    run
}

/// Every order must answer, build the quotient and give the same bytes.
fn same_answer_for_every_order(tag: &str, parts: &Parts, orders: &[(&str, Vec<&String>)], long: bool) {
    let cap = Duration::from_secs(120);
    let mut first: Option<(&str, Vec<u8>)> = None;
    for (name, lines) in orders {
        let text = document(&parts.head, lines);
        if long {
            assert!(text.len() > 4_000_000, "{tag} {name}: {} bytes", text.len());
        } else {
            assert!(text.len() < 2_000_000, "{tag} {name}: {} bytes", text.len());
        }
        let run = run_km(&format!("{tag}_{name}"), &text, cap);
        let tail: String = run.stderr.lines().rev().take(12).collect::<Vec<_>>().join("\n");
        assert!(
            run.ok,
            "{tag} {name}: no answer after {:.1} s; last lines of stderr (newest first):\n{tail}",
            run.elapsed.as_secs_f64()
        );
        assert!(
            run.stderr.contains("ABox quotient built"),
            "{tag} {name}: the ABox quotient was not built (answer after {:.1} s):\n{}",
            run.elapsed.as_secs_f64(),
            run.stderr
                .lines()
                .filter(|l| l.contains("quotient") || l.contains("route=") || l.contains("rewritten"))
                .collect::<Vec<_>>()
                .join("\n")
        );
        let value: serde_json::Value = serde_json::from_slice(&run.stdout).expect("JSON answer");
        assert_ne!(value["consistent"].as_bool(), Some(false), "{tag} {name}");
        let text_out = String::from_utf8_lossy(&run.stdout);
        assert!(text_out.contains("i16#Empty"), "{tag} {name}: the unsatisfiable class is missing");
        assert!(text_out.contains("i16#Below"), "{tag} {name}");
        match &first {
            None => first = Some((name, run.stdout)),
            Some((first_name, bytes)) => assert!(
                *bytes == run.stdout,
                "{tag}: {name} and {first_name} give different output ({} and {} bytes)",
                run.stdout.len(),
                bytes.len()
            ),
        }
    }
}

#[test]
fn the_same_axioms_in_any_order_give_the_same_answer_in_time() {
    let parts = parts(300);
    let tbox: Vec<&String> = parts.tbox.iter().collect();
    let abox: Vec<&String> = parts.abox.iter().collect();
    let all: Vec<&String> = tbox.iter().chain(&abox).copied().collect();
    // Assertions where none of the three windows of the earlier gate falls:
    // after the first eighth of the TBox text, well before the middle.
    let eighth = tbox.len() / 8;
    let hidden: Vec<&String> =
        tbox[..eighth].iter().chain(&abox).chain(&tbox[eighth..]).copied().collect();
    let orders: Vec<(&str, Vec<&String>)> = vec![
        ("assertions_last", all.clone()),
        ("assertions_first", abox.iter().chain(&tbox).copied().collect()),
        ("assertions_between", hidden),
        ("shuffle_1", shuffled(&all, 1)),
        ("shuffle_2", shuffled(&all, 2)),
        ("shuffle_3", shuffled(&all, 3)),
    ];
    same_answer_for_every_order("long", &parts, &orders, true);
}

/// The same ontology with short names is a text of about 1 MB. The size of
/// the text, like the order of its axioms, is not a property of the ontology.
#[test]
fn a_short_spelling_of_the_same_axioms_is_answered_the_same_way() {
    let parts = parts(0);
    let tbox: Vec<&String> = parts.tbox.iter().collect();
    let abox: Vec<&String> = parts.abox.iter().collect();
    let all: Vec<&String> = tbox.iter().chain(&abox).copied().collect();
    let orders: Vec<(&str, Vec<&String>)> = vec![
        ("assertions_last", all.clone()),
        ("assertions_first", abox.iter().chain(&tbox).copied().collect()),
        ("shuffle_1", shuffled(&all, 1)),
    ];
    same_answer_for_every_order("short", &parts, &orders, false);
}
