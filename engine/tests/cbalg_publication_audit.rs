//! Certified classification publishes exactly the rows the checker read
//! (docs/CB-RUST-REFINEMENT.md, section 3 and 5.0j).  A stand-in checker
//! accepts every answer and keeps a copy of what it was given; the test maps
//! those checked rows as the output mapping does and requires the published
//! answer to be that set, pair for pair, including the rows of equivalent
//! classes (which once reached stdout without a root context).  A second
//! stand-in leaves an extra checked row that the answer does not have: the
//! publication audit must refuse, with nothing on stdout.
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;

fn input() -> &'static str {
    concat!(env!("CARGO_MANIFEST_DIR"), "/tests/data/cbalg_audit.ofn")
}

fn scratch(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

/// A checker that accepts, copies the answer it read into `keep`, and runs
/// `extra` (shell) before answering.
fn fake_checker(dir: &Path, keep: &Path, extra: &str) -> PathBuf {
    let path = dir.join("checker.sh");
    std::fs::write(
        &path,
        format!(
            "#!/bin/sh\ncp \"$2\" \"{}/answer-$$.json\"\n{extra}\necho \"ACCEPT stand-in; positive half checked true; front checked true\"\n",
            keep.display()
        ),
    )
    .unwrap();
    use std::os::unix::fs::PermissionsExt;
    std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o755)).unwrap();
    path
}

fn classify(checker: &Path, tmp: &Path) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_km"))
        .arg("classify")
        .arg("--cbalg-checker")
        .arg(checker)
        .arg(input())
        .env("TMPDIR", tmp)
        .output()
        .expect("km runs")
}

fn internal(n: &str) -> bool {
    n.starts_with("Q_") || n.starts_with("__") || n.starts_with("aux_") || n.starts_with("def_")
        || (n.contains(':') && n != "owl:Nothing")
}

#[test]
fn every_published_row_is_a_checked_row() {
    let dir = scratch("cbalg_audit_ok");
    let keep = dir.join("checked");
    std::fs::create_dir_all(&keep).unwrap();
    let checker = fake_checker(&dir, &keep, "");
    let out = classify(&checker, &dir);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "km failed: {stderr}");
    assert!(stderr.contains("publication audit passed"), "{stderr}");
    let published: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    let pairs: BTreeSet<(String, String)> = published["subsumptions"]
        .as_array()
        .unwrap()
        .iter()
        .map(|p| (p[0].as_str().unwrap().to_string(), p[1].as_str().unwrap().to_string()))
        .collect();
    let unsat: BTreeSet<String> = published["unsatisfiable"]
        .as_array()
        .unwrap()
        .iter()
        .map(|u| u.as_str().unwrap().to_string())
        .collect();
    // the checked rows, mapped (`:` + local name, internal names dropped)
    let mut checked_pairs = BTreeSet::new();
    let mut checked_unsat = BTreeSet::new();
    let mut answers = 0;
    for entry in std::fs::read_dir(&keep).unwrap() {
        answers += 1;
        let answer: serde_json::Value =
            serde_json::from_slice(&std::fs::read(entry.unwrap().path()).unwrap()).unwrap();
        assert_eq!(answer["inconsistent"], serde_json::json!(false));
        for (a, sups) in answer["subsumptions"].as_object().unwrap() {
            if internal(a) {
                continue;
            }
            let sups: Vec<&str> = sups.as_array().unwrap().iter().map(|s| s.as_str().unwrap()).collect();
            if sups.contains(&"owl:Nothing") {
                checked_unsat.insert(format!(":{a}"));
            }
            for s in sups {
                if s != "owl:Nothing" && !internal(s) && s != a {
                    checked_pairs.insert((format!(":{a}"), format!(":{s}")));
                }
            }
        }
    }
    assert!(answers >= 1, "the checker read no answer");
    // an unsatisfiable class is published without its row, on every route
    checked_pairs.retain(|(a, _)| !checked_unsat.contains(a));
    assert_eq!(pairs, checked_pairs, "published pairs differ from the checked rows");
    assert_eq!(unsat, checked_unsat, "published unsatisfiable classes differ from the checked rows");
    // the rows of both equivalent classes are published, and checked
    for p in [(":A", ":B"), (":B", ":A"), (":A", ":E"), (":B", ":E")] {
        assert!(pairs.contains(&(p.0.to_string(), p.1.to_string())), "missing {p:?}");
    }
    assert!(unsat.contains(":U"));
}

#[test]
fn a_row_the_answer_lacks_refuses_publication() {
    let dir = scratch("cbalg_audit_extra");
    let keep = dir.join("checked");
    std::fs::create_dir_all(&keep).unwrap();
    // an extra checked answer with a row the published answer does not have
    let extra = "mkdir -p \"$KM_CB_CBALG_LOG.rows\"\nprintf '{\"subsumptions\":{\"C\":[\"A\"]},\"inconsistent\":false}' > \"$KM_CB_CBALG_LOG.rows/extra.json\"";
    let checker = fake_checker(&dir, &keep, extra);
    let out = classify(&checker, &dir);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success(), "published despite an unpublished checked row: {stderr}");
    assert!(stderr.contains("publication audit"), "{stderr}");
    assert!(out.stdout.is_empty());
}

#[test]
fn certified_classify_refuses_unchecked_outputs() {
    let dir = scratch("cbalg_audit_flags");
    let keep = dir.join("checked");
    std::fs::create_dir_all(&keep).unwrap();
    let checker = fake_checker(&dir, &keep, "");
    for flag in ["--realize", "--properties", "--top"] {
        let out = Command::new(env!("CARGO_BIN_EXE_km"))
            .arg("classify")
            .arg(flag)
            .arg("--cbalg-checker")
            .arg(&checker)
            .arg(input())
            .env("TMPDIR", &dir)
            .output()
            .expect("km runs");
        assert!(!out.status.success(), "{flag} published under --cbalg-checker");
        assert!(out.stdout.is_empty());
    }
}

/// q9 (`A ⊑ ∃r.Self ⊓ ≥2 r.C ⊓ ≤2 r ⊓ ¬C ⊓ ∃r.D`): the CB root of the
/// unsatisfiable `A` holds the unit `C` beside the empty clause.  Every route
/// publishes `A` as unsatisfiable without a row, so the certified route
/// publishes the same answer as plain `classify` (it refused this answer
/// while plain printed the row on some routes only).
#[test]
fn an_unsatisfiable_class_is_published_without_its_row() {
    let dir = scratch("cbalg_audit_unsat_row");
    let keep = dir.join("checked");
    std::fs::create_dir_all(&keep).unwrap();
    let checker = fake_checker(&dir, &keep, "");
    let q9 = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/data/unsat_row_q9.ofn");
    let out = Command::new(env!("CARGO_BIN_EXE_km"))
        .arg("classify")
        .arg("--cbalg-checker")
        .arg(&checker)
        .arg(q9)
        .env("TMPDIR", &dir)
        .output()
        .expect("km runs");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{stderr}");
    assert!(stderr.contains("publication audit passed"), "{stderr}");
    let certified: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(certified["unsatisfiable"], serde_json::json!([":A"]));
    assert_eq!(certified["subsumptions"], serde_json::json!([]));
    let plain = Command::new(env!("CARGO_BIN_EXE_km")).arg("classify").arg(q9).env("TMPDIR", &dir).output().unwrap();
    assert!(plain.status.success());
    assert_eq!(out.stdout, plain.stdout, "certified and plain answers differ");
}
