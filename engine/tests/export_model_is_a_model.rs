//! `km classify --export-model` publishes only models of the ontology
//! (docs/MODEL-EXPORT.md, "Checked before publication").
//!
//! KM 1.9.0 wrote structures that are not models on 53 inputs of the
//! wrong-answer proofs (results/benchmarks/2026-12-01-wrong-answer-proofs on
//! branch goal/wrong-answer-proofs, `km-issues/model-export-not-a-model/`):
//! `export-inverse.ofn` and `export-self-inverse-functional.ofn` are its two
//! minimal tests; the other fixtures are variants of three witnesses (w1147,
//! w0729, w0736) and one ontology without finite models.
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/export_model_is_a_model").join(name)
}

fn km() -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_km"));
    for (key, _) in std::env::vars() {
        if key.starts_with("KM_") {
            command.env_remove(key);
        }
    }
    command
}

/// Export `name`; the classification output, the exit status and the export.
fn export(name: &str) -> (Output, String, PathBuf) {
    let out = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("export_is_model_{}_{name}.jsonl", std::process::id()));
    let result = km()
        .args(["classify", "--lines", "--export-model"])
        .arg(&out)
        .args(["--export-model-budget", "3"])
        .arg(fixture(name))
        .output()
        .expect("run km");
    let text = std::fs::read_to_string(&out).expect("export file written");
    (result, text, out)
}

fn header(text: &str) -> serde_json::Value {
    serde_json::from_str(text.lines().next().unwrap()).unwrap()
}

fn lines<'a>(text: &'a str, kind: &'a str) -> impl Iterator<Item = serde_json::Value> + 'a {
    text.lines()
        .map(|l| serde_json::from_str::<serde_json::Value>(l).unwrap())
        .filter(move |v| v["kind"] == kind)
}

/// `km check-model` on the written export: exit 0 (a model).
fn assert_checked_model(name: &str, path: &Path) {
    let result = km().arg("check-model").arg(fixture(name)).arg(path).output().unwrap();
    assert!(
        result.status.success(),
        "{name}: km check-model: {}",
        String::from_utf8_lossy(&result.stdout)
    );
}

/// The structure of an export: element ids, classes, edges per role.
struct Structure {
    classes: std::collections::HashMap<String, Vec<String>>,
    edges: Vec<(String, String, String)>,
}

fn structure(text: &str) -> Structure {
    let classes = lines(text, "element")
        .map(|e| {
            let cs = e["classes"].as_array().unwrap().iter().map(|c| c.as_str().unwrap().to_string()).collect();
            (e["id"].as_str().unwrap().to_string(), cs)
        })
        .collect();
    let edges = lines(text, "edge")
        .map(|e| {
            (
                e["from"].as_str().unwrap().to_string(),
                e["role"].as_str().unwrap().to_string(),
                e["to"].as_str().unwrap().to_string(),
            )
        })
        .collect();
    Structure { classes, edges }
}

impl Structure {
    fn has(&self, e: &str, c: &str) -> bool {
        self.classes[e].iter().any(|x| x == c)
    }
    fn succ<'a>(&'a self, e: &'a str, r: &'a str) -> impl Iterator<Item = &'a str> + 'a {
        self.edges.iter().filter(move |(f, rr, _)| f == e && rr == r).map(|(_, _, t)| t.as_str())
    }
    fn pred<'a>(&'a self, e: &'a str, r: &'a str) -> impl Iterator<Item = &'a str> + 'a {
        self.edges.iter().filter(move |(_, rr, t)| t == e && rr == r).map(|(f, _, _)| f.as_str())
    }
}

#[test]
fn minimal_inverse_existential_export_is_a_model() {
    let name = "export-inverse.ofn";
    let (result, text, path) = export(name);
    assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
    assert!(String::from_utf8_lossy(&result.stdout).contains("SUB\thttp://example.org/D\thttp://example.org/V"));
    let h = header(&text);
    assert_eq!(h["status"], "ok", "{h}");
    assert_eq!(h["checked"], true, "{h}");
    // Independent of the checker: every D element has a dev-successor with a
    // src-successor in F that has a tgt-predecessor in P.
    let ex = |s: &str| format!("http://example.org/{s}");
    let m = structure(&text);
    let ds: Vec<&String> = m.classes.keys().filter(|e| m.has(e, &ex("D"))).collect();
    assert!(!ds.is_empty());
    for d in ds {
        let ok = m.succ(d, &ex("dev")).any(|y| {
            m.succ(y, &ex("src")).any(|z| m.has(z, &ex("F")) && m.pred(z, &ex("tgt")).any(|p| m.has(p, &ex("P"))))
        });
        assert!(ok, "{d} is in D without its dev.src.(F and inverse tgt.P) chain:\n{text}");
    }
    assert_checked_model(name, &path);
}

#[test]
fn minimal_self_inverse_functional_export_is_a_model() {
    let name = "export-self-inverse-functional.ofn";
    let (result, text, path) = export(name);
    assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
    let h = header(&text);
    assert_eq!(h["status"], "ok", "{h}");
    assert_eq!(h["checked"], true, "{h}");
    // Every C element has exactly one r-predecessor, and it is in A and B.
    let ex = |s: &str| format!("http://ex.org/{s}");
    let m = structure(&text);
    let r = ex("r");
    for (e, _) in m.classes.iter().filter(|(e, _)| m.has(e, &ex("C"))) {
        let preds: Vec<&str> = m.pred(e, &r).collect();
        assert_eq!(preds.len(), 1, "{e}: r is inverse-functional and C needs an r-predecessor:\n{text}");
        assert!(m.has(preds[0], &ex("A")) && m.has(preds[0], &ex("B")), "{text}");
    }
    assert_checked_model(name, &path);
}

#[test]
fn reported_variants_export_models() {
    for name in ["cb-horn-reflexive-individual.ofn", "shared-saturation-node-functional.ofn"] {
        let (result, text, path) = export(name);
        assert!(result.status.success(), "{name}: {}", String::from_utf8_lossy(&result.stderr));
        let h = header(&text);
        assert_eq!(h["status"], "ok", "{name}: {h}");
        assert_eq!(h["checked"], true, "{name}: {h}");
        assert_checked_model(name, &path);
    }
}

/// Functional `r` with inverse existentials: every finite model puts the B
/// elements in C, while infinite models need not. The export is a finite
/// model with the separation it cannot have listed as unseparated.
#[test]
fn separation_only_infinite_models_have_is_reported() {
    let name = "finite-models-merge-two-classes.ofn";
    let (result, text, path) = export(name);
    assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
    let h = header(&text);
    assert_eq!(h["checked"], true, "{h}");
    assert_eq!(h["status"], "partial", "{h}");
    let rows = h["unseparated_rows"].as_array().expect("unseparated rows listed");
    assert!(rows.iter().any(|r| r[0] == "http://ex.org/B" && r[1] == "http://ex.org/C"), "{h}");
    assert_checked_model(name, &path);
}

/// No finite model exists (inverse-functional `r`, `A ⊑ ∃r.A`, `x` in A
/// without an r-predecessor): KM must refuse rather than print the folded
/// structure, keep the classification, and exit nonzero.
#[test]
fn no_finite_model_refuses_export() {
    let (result, text, _) = export("no-finite-model.ofn");
    assert!(!result.status.success(), "export of a non-model must fail");
    assert!(String::from_utf8_lossy(&result.stdout).contains("CONSISTENT 1"));
    assert!(String::from_utf8_lossy(&result.stderr).contains("model export refused"));
    let h = header(&text);
    assert_eq!(h["status"], "declined", "{h}");
    assert_eq!(lines(&text, "element").count(), 0, "a refused export has no elements");
}
