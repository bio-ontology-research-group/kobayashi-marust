//! GitHub issue #7: the automatic route must not depend on the input syntax.
//! Each ontology here is written four ways (functional syntax, OWL/XML and
//! RDF/XML from py-horned-owl, Turtle from rdflib). Before the fix, the
//! automatic data-source attempt read the raw file with the functional-syntax
//! reader, found nothing in XML or Turtle, and sent those inputs to another
//! route (`ht_rules` for the rule ontology, which took about 1,300 s on IAO).
//! Both fixtures have a DL-safe rule or none, a nominal, a data property and
//! an ABox.
use std::path::{Path, PathBuf};
use std::process::Command;

const SYNTAXES: [(&str, &str); 4] =
    [("ofn", "functional"), ("owx", "owlxml"), ("owl", "rdfxml"), ("ttl", "turtle")];

fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/issue7_routing").join(name)
}

/// Standard output and the route decisions `KM_TIMING` prints.
fn km(file: &str, format: &str, options: &[&str]) -> (String, Vec<String>) {
    let mut command = Command::new(env!("CARGO_BIN_EXE_km"));
    for (key, _) in std::env::vars_os() {
        if key.to_string_lossy().starts_with("KM_") {
            command.env_remove(key);
        }
    }
    command.env("KM_THREADS", "1").env("KM_TIMING", "1");
    let output = command
        .args(["classify", "--route", "auto", "--format", format])
        .args(options)
        .arg(fixture(file))
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{file} {options:?}: {stderr}");
    let decisions = stderr
        .lines()
        .filter(|line| {
            line.contains("automatic data source")
                || line.contains("ground-rule source:")
                || line.contains("symbolic source")
                || line.contains("ABox quotient")
                || line.contains("mirror-route")
        })
        .map(str::to_owned)
        .chain(stderr.lines().filter_map(|line| {
            line.find(" route=").map(|at| line[at + 1..].to_owned())
        }))
        .collect();
    (String::from_utf8(output.stdout).unwrap(), decisions)
}

fn same_across_syntaxes(stem: &str, options: &[&str]) -> (String, Vec<String>) {
    let reference = km(&format!("{stem}.ofn"), "functional", options);
    for (extension, format) in &SYNTAXES[1..] {
        let (output, decisions) = km(&format!("{stem}.{extension}"), format, options);
        assert_eq!(decisions, reference.1, "{stem}.{extension} {options:?}: route decisions differ");
        assert_eq!(output, reference.0, "{stem}.{extension} {options:?}: output differs");
    }
    reference
}

#[test]
fn rule_ontology_takes_the_ground_rule_source_in_every_syntax() {
    let (output, decisions) = same_across_syntaxes("rules", &["--iris", "full", "--lines"]);
    assert!(
        decisions.iter().any(|line| line.ends_with("automatic data source attempt: KM_GROUND_RULE_SOURCE")),
        "{decisions:?}"
    );
    assert!(decisions.iter().any(|line| line == "route=manual"), "{decisions:?}");
    assert!(!decisions.iter().any(|line| line == "route=ht_rules"), "{decisions:?}");
    assert!(output.contains("SUB\thttp://example.org/A\thttp://example.org/B"), "{output}");
    assert!(output.contains("SUB\thttp://example.org/D\thttp://example.org/E"), "{output}");
}

#[test]
fn rule_ontology_realizes_identically_in_every_syntax() {
    let (output, _) = same_across_syntaxes(
        "rules",
        &["--iris", "full", "--lines", "--realize", "--values", "--different", "--properties"],
    );
    // The rule derives C(b); the nominal derives D(c) and E(c).
    for row in [
        "TYPE\thttp://example.org/b\thttp://example.org/C",
        "TYPE\thttp://example.org/c\thttp://example.org/E",
        "TYPE\thttp://example.org/a\thttp://example.org/D",
    ] {
        assert!(output.lines().any(|line| line == row), "missing {row:?} in\n{output}");
    }
}

#[test]
fn rule_free_ontology_takes_the_same_route_in_every_syntax() {
    let (_, decisions) = same_across_syntaxes("plain", &["--iris", "full", "--lines"]);
    assert!(!decisions.iter().any(|line| line == "route=ht_bridge"), "{decisions:?}");
    same_across_syntaxes("plain", &["--iris", "full", "--lines", "--data-properties", "--top"]);
    same_across_syntaxes("plain", &["--iris", "full", "--json-edges"]);
}
