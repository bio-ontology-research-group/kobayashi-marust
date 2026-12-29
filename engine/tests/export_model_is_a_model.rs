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

/// The export outcome must not depend on which arm of the automatic race
/// answered. On this input the in-process CB engine (`KM_INPROC_HT_PROBE_S=-1`
/// turns the HT-first probe off) declines its structure, and the HT-first
/// probe (`KM_INPROC_HT_PROBE_S=0` starts it at once) gives a structure that
/// fails the check: both fall back to the same checked finite model, with the
/// separation that only infinite models have listed.
#[test]
fn the_export_does_not_depend_on_the_answering_arm() {
    let name = "finite-models-merge-two-classes.ofn";
    let mut answers = Vec::new();
    for probe in ["-1", "0"] {
        let out = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
            .join(format!("export_is_model_arm{probe}_{}_{name}.jsonl", std::process::id()));
        let result = km()
            .env("KM_INPROC_HT_PROBE_S", probe)
            .args(["classify", "--lines", "--export-model"])
            .arg(&out)
            .args(["--export-model-budget", "3"])
            .arg(fixture(name))
            .output()
            .expect("run km");
        assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
        let text = std::fs::read_to_string(&out).expect("export file written");
        let h = header(&text);
        assert_eq!(h["checked"], true, "probe {probe}: {h}");
        assert_eq!(h["status"], "partial", "probe {probe}: {h}");
        assert_eq!(h["route"], "finite-search", "probe {probe}: {h}");
        let rows = h["unseparated_rows"].as_array().expect("unseparated rows listed");
        assert!(rows.iter().any(|r| r[0] == "http://ex.org/B" && r[1] == "http://ex.org/C"), "probe {probe}: {h}");
        assert_checked_model(name, &out);
        answers.push(result.stdout);
    }
    // The classification itself is the same either way.
    assert_eq!(answers[0], answers[1]);
    // With prefixed names in the source, the CB arm's fallback reads the
    // answer's names as the full IRIs the check uses: only the one pair that
    // no finite model separates is listed.
    let source = std::fs::read_to_string(fixture(name)).unwrap();
    let mut prefixed = source.clone();
    for local in ["A", "B", "C", "E", "ri", "r"] {
        prefixed = prefixed.replace(&format!("<http://ex.org/{local}>"), &format!("e:{local}"));
    }
    let prefixed = prefixed.replace("Prefix(owl:", "Prefix(e:=<http://ex.org/>)\nPrefix(owl:");
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"));
    let src = dir.join(format!("export_is_model_prefixed_{}.ofn", std::process::id()));
    std::fs::write(&src, prefixed).unwrap();
    let out = dir.join(format!("export_is_model_prefixed_{}.jsonl", std::process::id()));
    let result = km()
        .env("KM_INPROC_HT_PROBE_S", "-1")
        .args(["classify", "--lines", "--export-model"])
        .arg(&out)
        .args(["--export-model-budget", "3"])
        .arg(&src)
        .output()
        .expect("run km");
    assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
    assert!(String::from_utf8_lossy(&result.stdout).contains("SUB\te:C\te:B"));
    let h = header(&std::fs::read_to_string(&out).unwrap());
    assert_eq!(h["status"], "partial", "{h}");
    assert_eq!(h["unseparated_rows"], serde_json::json!([["http://ex.org/B", "http://ex.org/C"]]), "{h}");
}

/// Everything one export run left, for a failure message.
fn report(result: &Output, text: &str) -> String {
    format!(
        "exit {:?}\nstdout:\n{}\nstderr:\n{}\nexport:\n{text}",
        result.status,
        String::from_utf8_lossy(&result.stdout),
        String::from_utf8_lossy(&result.stderr)
    )
}

/// One export of `name` with `env`, into a file of its own (`tag`). At most
/// `seconds`: an export that does not end is a failure, not a hung test.
fn export_with(name: &str, env: &[(&str, &str)], tag: &str, seconds: u64) -> (Output, String, PathBuf) {
    let out = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("export_is_model_{tag}_{}_{name}.jsonl", std::process::id()));
    let _ = std::fs::remove_file(&out);
    let mut command = km();
    for (key, value) in env {
        command.env(key, value);
    }
    let mut child = command
        .args(["classify", "--lines", "--export-model"])
        .arg(&out)
        .args(["--export-model-budget", "3"])
        .arg(fixture(name))
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .expect("run km");
    let deadline = std::time::Instant::now() + std::time::Duration::from_secs(seconds);
    while child.try_wait().expect("wait for km").is_none() {
        if std::time::Instant::now() >= deadline {
            let _ = child.kill();
            let result = child.wait_with_output().expect("km output");
            panic!("{name} {env:?}: no end within {seconds} s\n{}", report(&result, ""));
        }
        std::thread::sleep(std::time::Duration::from_millis(20));
    }
    let result = child.wait_with_output().expect("km output");
    let text = std::fs::read_to_string(&out).unwrap_or_default();
    (result, text, out)
}

/// What every export file must be: a model that KM has checked (finite, no
/// blocked element, `km check-model` agrees), or no structure at all. Returns
/// the header.
fn assert_checked_model_or_no_structure(name: &str, result: &Output, text: &str, path: &Path) -> serde_json::Value {
    assert!(!text.is_empty(), "{name}: no export file\n{}", report(result, text));
    let h = header(text);
    match h["status"].as_str() {
        Some("ok" | "partial") => {
            assert_eq!(h["checked"], true, "{name}: written without a check\n{}", report(result, text));
            assert_eq!(h["blocked"], 0, "{name}: blocked elements\n{}", report(result, text));
            assert_eq!(lines(text, "blocked").count(), 0, "{name}\n{}", report(result, text));
            assert!(lines(text, "element").count() > 0, "{name}: a model has elements\n{}", report(result, text));
            let check = km().arg("check-model").arg(fixture(name)).arg(path).output().unwrap();
            assert!(check.status.success(), "{name}: km check-model: {}\n{}", String::from_utf8_lossy(&check.stdout), report(result, text));
        }
        Some("declined" | "inconsistent") => {
            for kind in ["element", "edge", "value", "witness", "blocked"] {
                assert_eq!(lines(text, kind).count(), 0, "{name}: {kind} lines without a model\n{}", report(result, text));
            }
        }
        other => panic!("{name}: status {other:?}\n{}", report(result, text)),
    }
    h
}

/// No finite model exists (inverse-functional `r`, `A ⊑ ∃r.A`, `x` in A
/// without an r-predecessor): KM must not print the folded structure, and
/// must keep the classification. Two answers are right, and which one comes
/// depends on the route that answered:
///
/// * the hypertableau route has a structure, it fails the check, no finite
///   model is found: "model export refused", exit 1;
/// * another route answered and has no structure for this input, no finite
///   model is found: "model export declined", exit 0.
///
/// On the default route the hypertableau attempt has a wall-clock budget
/// (8 s). On a machine under load it can run out, and then the second answer
/// comes. This test asserted the first answer alone and failed once in a
/// parallel run of the test suite; a process stopped for 10 s in its first
/// 40 ms gives the second answer in 25 of 160 runs. Both arms are now tested
/// on their own, and the default route is held to what is common to them.
#[test]
fn no_finite_model_refuses_export() {
    let name = "no-finite-model.ofn";
    // Some(true): must refuse; Some(false): must decline; None: either.
    let no_model = |env: &[(&str, &str)], tag: &str, refused: Option<bool>| {
        let (result, text, path) = export_with(name, env, tag, 120);
        let all = report(&result, &text);
        assert!(String::from_utf8_lossy(&result.stdout).contains("CONSISTENT 1"), "{env:?}\n{all}");
        let h = assert_checked_model_or_no_structure(name, &result, &text, &path);
        assert_eq!(h["status"], "declined", "{env:?}\n{all}");
        let stderr = String::from_utf8_lossy(&result.stderr);
        let said_refused = stderr.contains("model export refused");
        assert!(said_refused || stderr.contains("model export declined"), "{env:?}\n{all}");
        assert_eq!(!result.status.success(), said_refused, "{env:?}: exit 1 exactly for a refusal\n{all}");
        if let Some(expected) = refused {
            assert_eq!(said_refused, expected, "{env:?}\n{all}");
        }
    };
    no_model(&[("KM_ROUTE", "ht_bridge")], "nofin_b", Some(true));
    // No hypertableau attempt at all: what a machine under load gives.
    no_model(&[("KM_BRIDGE_FIRST_BUDGET_S", "0")], "nofin_c", Some(false));
    no_model(&[], "nofin", None);
    std::thread::scope(|scope| {
        for i in 0..12 {
            let no_model = &no_model;
            scope.spawn(move || no_model(&[], &format!("nofin_par{i}"), None));
        }
    });
}

/// KM 2.1.3 wrote this structure with `"status": "ok"`: the individual `o1`
/// in C1 and C2 and in neither F4 nor F2, against `C2 ⊑ F4 ⊔ F2`. The
/// individual got its s0-edges, and with them C1 (the domain of s0) and C2,
/// when the witnesses of other classes were joined to the model, after the
/// search that had decided its disjunctions. The check before publication did
/// not look: a blocked element elsewhere in the structure made it decline,
/// and the structure was written with `"checked": false`.
#[test]
fn an_individual_that_gains_classes_after_the_search_is_not_exported() {
    for name in ["nominal-gains-classes-min.ofn", "nominal-gains-classes-seed3000202.ofn"] {
        for (tag, env) in [("gain_d", vec![]), ("gain_b", vec![("KM_ROUTE", "ht_bridge")])] {
            let (result, text, path) = export_with(name, &env, tag, 120);
            assert!(String::from_utf8_lossy(&result.stdout).contains("CONSISTENT 1"), "{name}\n{}", report(&result, &text));
            let h = assert_checked_model_or_no_structure(name, &result, &text, &path);
            // These inputs have small models, and KM finds one.
            assert!(result.status.success(), "{name}\n{}", report(&result, &text));
            assert!(h["status"] == "ok" || h["status"] == "partial", "{name}: {h}");
            // Independent of the checker: C2 ⊑ F4 ⊔ F2 on the written elements.
            let m = structure(&text);
            let [c2, f4, f2] = ["C2", "F4", "F2"].map(|c| format!("http://x.org/f#{c}"));
            for x in m.classes.keys().filter(|x| m.has(x, &c2)) {
                assert!(m.has(x, &f4) || m.has(x, &f2), "{name} {env:?}: {x} is in C2, not in F4 or F2\n{text}");
            }
        }
    }
}

/// A structure with a blocked element stands for an infinite unravelling,
/// which no check reads. KM 2.1.3 wrote it unchecked; now the finite
/// structure with each blocked element identified with its blocker is
/// checked and written when it is a model (`"folded"`), as here: `A ⊑ D ⊔ E`,
/// `A ⊑ ∃r.A`. (r1's input for the free-disjunct switch of a later branch,
/// whose open disjunction the same check finds.)
#[test]
fn a_blocked_structure_is_written_folded_and_checked() {
    let name = "blocked-cycle-with-union.ofn";
    for (tag, env) in [("fold_d", vec![]), ("fold_b", vec![("KM_ROUTE", "ht_bridge")]), ("fold_f", vec![("KM_HT_FREE_DISJUNCT", "1")])] {
        let (result, text, path) = export_with(name, &env, tag, 120);
        assert!(result.status.success(), "{}", report(&result, &text));
        let h = assert_checked_model_or_no_structure(name, &result, &text, &path);
        assert_eq!(h["status"], "ok", "{}", report(&result, &text));
        let m = structure(&text);
        let [a, d, e, r] = ["A", "D", "E", "r"].map(|c| format!("http://x.org/f#{c}"));
        let in_a: Vec<&String> = m.classes.keys().filter(|x| m.has(x, &a)).collect();
        assert!(!in_a.is_empty(), "{text}");
        for x in in_a {
            assert!(m.has(x, &d) || m.has(x, &e), "{env:?}: {x} is in A, not in D or E\n{text}");
            assert!(m.succ(x, &r).any(|y| m.has(y, &a)), "{env:?}: {x} is in A without an r-successor in A\n{text}");
        }
    }
}

/// The check reads no data values. A structure it cannot decide is not
/// written (KM 2.1.3 wrote it with `"status": "ok"` and `"checked": false`):
/// the file says `declined` and why, the classification stays, the exit
/// status is 0 as for every input KM has no model to offer for.
#[test]
fn a_structure_that_cannot_be_checked_is_not_written() {
    let name = "data-value-with-union.ofn";
    for (tag, env) in [("data_d", vec![]), ("data_b", vec![("KM_ROUTE", "ht_bridge")]), ("data_f", vec![("KM_HT_FREE_DISJUNCT", "1")])] {
        let (result, text, path) = export_with(name, &env, tag, 120);
        let all = report(&result, &text);
        assert!(result.status.success(), "{all}");
        assert!(String::from_utf8_lossy(&result.stdout).contains("CONSISTENT 1"), "{all}");
        assert!(String::from_utf8_lossy(&result.stderr).contains("model export declined"), "{all}");
        let h = assert_checked_model_or_no_structure(name, &result, &text, &path);
        assert_eq!(h["status"], "declined", "{all}");
        assert_eq!(h["checked"], false, "{all}");
        assert!(h["reason"].as_str().is_some_and(|r| r.contains("cannot be verified")), "{all}");
    }
}

/// KM 2.1.3 aborted here with `KM_ROUTE=ht_bridge` (index out of bounds in
/// `ht_nodes_affected_since_base`, no answer and no file), and on the default
/// route did not answer within 100 s: the export's witness searches ran on the
/// retained base graph with the blocking index of a retained leaf, a larger
/// graph, left from the last class job.
#[test]
fn export_after_a_class_job_on_a_retained_leaf() {
    let name = "export-after-leaf-job-seed3000550.ofn";
    let plain = km().args(["classify", "--lines"]).arg(fixture(name)).output().expect("run km");
    assert!(plain.status.success());
    for (tag, env) in [("leaf_b", vec![("KM_ROUTE", "ht_bridge")]), ("leaf_d", vec![])] {
        let (result, text, path) = export_with(name, &env, tag, 60);
        let all = report(&result, &text);
        assert!(result.status.code().is_some(), "{env:?}: killed by a signal\n{all}");
        assert!(!String::from_utf8_lossy(&result.stderr).contains("panicked"), "{env:?}\n{all}");
        assert_eq!(
            String::from_utf8_lossy(&result.stdout),
            String::from_utf8_lossy(&plain.stdout),
            "{env:?}: the classification with an export differs from the one without\n{all}"
        );
        assert_checked_model_or_no_structure(name, &result, &text, &path);
    }
}

/// `KM_HT_FREE_DISJUNCT=1` lets a class test leave `D or E` open where both
/// names are free. The class test is right, but the completion graph is then
/// not a model, and the check before publication cannot tell on these inputs
/// (a blocked node, a data value): every A element must be in D or in E.
#[test]
fn free_disjuncts_are_decided_in_an_exported_model() {
    for name in ["free-disjunct-cycle.ofn", "free-disjunct-data.ofn"] {
        for free in ["0", "1"] {
            let out = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
                .join(format!("export_free_{}_{free}_{name}.jsonl", std::process::id()));
            let result = km()
                .env("KM_HT_FREE_DISJUNCT", free)
                .args(["classify", "--lines", "--export-model"])
                .arg(&out)
                .args(["--export-model-budget", "3"])
                .arg(fixture(name))
                .output()
                .expect("run km");
            assert!(result.status.success(), "{name}: {}", String::from_utf8_lossy(&result.stderr));
            let text = std::fs::read_to_string(&out).expect("export file written");
            // Since 2.1.4 a structure with data values cannot pass the check
            // before publication and is declined: then nothing is written,
            // with the switch as without it.
            if name == "free-disjunct-data.ofn" && header(&text)["status"] == "declined" {
                assert_eq!(lines(&text, "element").count(), 0, "{name}, free={free}: {text}");
                continue;
            }
            assert_eq!(header(&text)["status"], "ok", "{name}: {text}");
            let m = structure(&text);
            let [a, d, e] = ["A", "D", "E"].map(|c| format!("http://x.org/f#{c}"));
            let elements: Vec<&String> = m.classes.keys().filter(|x| m.has(x, &a)).collect();
            assert!(!elements.is_empty(), "{name}: {text}");
            for x in elements {
                assert!(m.has(x, &d) || m.has(x, &e), "{name}, free={free}: {x} is in A, not in D or E:\n{text}");
            }
        }
    }
}
