//! `km classify --values` / `--different` read the structure of the answering
//! route as a model only when the model check has accepted it
//! (`model_export::verified_bound`, docs/MODEL-EXPORT.md).
//!
//! KM 2.1.3 read every structure that the check could not decide (blocked
//! elements, any data value). On the three `data-edge-into-individual-*`
//! inputs the hypertableau structure has a data property edge that ends in
//! the element of a named individual; the consumer took that individual for a
//! data value and reported it `DIFFERENT` from every object. None of these
//! rows is entailed (each input has a model with a single element).
use std::path::{Path, PathBuf};
use std::process::Command;

fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/values_bound").join(name)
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

/// The routes a user can reach: the default one and the forced hypertableau.
const ROUTES: &[&[(&str, &str)]] = &[&[], &[("KM_MECHANISM", "ht"), ("KM_HT_ONLY", "bridge")]];

/// The `VALUE` and `DIFFERENT` lines and the `KM_TIMING` text of one run.
fn rows(name: &str, flags: &[&str], env: &[(&str, &str)]) -> (Vec<String>, String) {
    let mut command = km();
    command.args(["classify", "--lines"]).args(flags).arg(fixture(name)).env("KM_TIMING", "1");
    for (k, v) in env {
        command.env(k, v);
    }
    let out = command.output().expect("run km");
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    assert!(out.status.success(), "{name} {flags:?} {env:?}: {stderr}");
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.lines().any(|l| l == "CONSISTENT\t1" || l == "CONSISTENT 1"), "{name}: {stdout}");
    let mut rows: Vec<String> = stdout
        .lines()
        .filter(|l| l.starts_with("VALUE") || l.starts_with("DIFFERENT"))
        .map(|l| l.split_whitespace().collect::<Vec<_>>().join(" "))
        .collect();
    rows.sort();
    (rows, stderr)
}

/// Every structure that was read had passed the model check.
fn assert_only_verified_structures(name: &str, stderr: &str) {
    for line in stderr.lines().filter(|l| l.contains("realize: structure check=")) {
        if line.contains("used=true") {
            assert!(
                ["check=model ", "check=folded_model ", "check=elided "].iter().any(|ok| line.contains(ok)),
                "{name}: a structure was read without a verdict: {line}"
            );
        }
    }
}

#[test]
fn an_individual_is_not_a_data_value() {
    for name in [
        "data-edge-into-individual-1.ofn",
        "data-edge-into-individual-2.ofn",
        "data-edge-into-individual-3.ofn",
    ] {
        for env in ROUTES {
            for flags in [&["--different"][..], &["--values", "--different"], &["--realize", "--values", "--different"]] {
                let (rows, stderr) = rows(name, flags, env);
                let different: Vec<&String> = rows.iter().filter(|r| r.starts_with("DIFFERENT")).collect();
                assert!(
                    different.is_empty(),
                    "{name} {flags:?} {env:?}: no two individuals are entailed to differ, got {different:?}"
                );
                assert_only_verified_structures(name, &stderr);
            }
        }
    }
}

/// `C5(o2)` and `C5 ⊑ ∃s0⁻.{o1}` give `s0(o1, o2)`; the domain of `s0` puts
/// `o1` in `C1 ⊑ C2 ⊑ F4 ⊔ F2`, and both disjuncts have `u`-value `o3`:
/// `u(o1, o3)`. `C3(o1)` gives an `s0`-predecessor `y` of `o1`, in `C1` by the
/// domain, so `u(y, o3)` as before, and `s0⁻ ∘ u ⊑ w` gives `w(o1, o3)`,
/// through an anonymous element and a disjunction. The rows must be there
/// whether the structure is read (verified) or the probes answer.
#[test]
fn entailed_rows_through_anonymous_elements_are_kept() {
    for name in [
        "chain-through-anonymous.ofn",
        "chain-through-anonymous-data-assertion.ofn",
        "chain-through-anonymous-blocked.ofn",
    ] {
        for env in ROUTES {
            let (rows, stderr) = rows(name, &["--values", "--different"], env);
            for want in ["VALUE :s0 :o1 :o2", "VALUE :u :o1 :o3", "VALUE :w :o1 :o3"] {
                assert!(rows.iter().any(|r| r == want), "{name} {env:?}: {want} is entailed, got {rows:?}");
            }
            assert_only_verified_structures(name, &stderr);
            let mut probes_env = env.to_vec();
            probes_env.push(("KM_ABOX_PROBES_ONLY", "1"));
            let (exact, _) = rows_of(name, &probes_env);
            assert_eq!(rows, exact, "{name} {env:?}: the structure path and the exact probes disagree");
        }
    }
}

fn rows_of(name: &str, env: &[(&str, &str)]) -> (Vec<String>, String) {
    rows(name, &["--values", "--different"], env)
}

/// A source whose only data axioms are assertions: the object part of the
/// structure is checked against the source without them, so the structure is
/// still read (no probe run for every row) and it is a verified one.
#[test]
fn data_assertions_alone_do_not_send_everything_to_the_probes() {
    let (_, stderr) = rows(
        "chain-through-anonymous-data-assertion.ofn",
        &["--values", "--different"],
        &[("KM_MECHANISM", "ht"), ("KM_HT_ONLY", "bridge")],
    );
    let line = stderr
        .lines()
        .find(|l| l.contains("realize: structure check="))
        .unwrap_or_else(|| panic!("no structure was offered: {stderr}"));
    assert!(
        line.contains("used=true") && (line.contains("check=model ") || line.contains("check=folded_model ")),
        "{line}"
    );
}
