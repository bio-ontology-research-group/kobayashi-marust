//! Termination and exactness on the KPortW inputs
//! (docs/KONCLUDE-RUST-REFINEMENT.md section 7g; `KPortW.lean`,
//! `kportNW_not_acc`): `C ⊑ ∃R.C`, `C ⊑ ∃R⁻.G`, `C ⊑ ≤1 R⁻(.F)`, with and
//! without the ABox `a : C` and `C ⊑ F`, `G ⊑ F`.
//!
//! Before the fix the bridge never finished (no chain node was ever blocked:
//! the optimized blocking test counted the blocker's link to its own
//! `∃R⁻.G` witness, which had merged into the blocker's parent, as a second
//! `R⁻`-neighbour). With that fixed, `w2` published `C ⋢ G`: the satisfiable
//! expander cache treated a full `≤1 R⁻.F` as harmless (Konclude's
//! `cardinality > 1`; the C++ Konclude gives the same wrong answer). HermiT
//! answers all four at once; the tests require the exact HermiT answer within
//! 20 s, with and without the saturation pre-pass.
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

type Answer = (bool, BTreeSet<(String, String)>, BTreeSet<String>);

fn names(value: &serde_json::Value) -> Vec<String> {
    value
        .as_array()
        .unwrap()
        .iter()
        .map(|name| {
            let s = name.as_str().unwrap();
            s.rsplit(['#', ':']).next().unwrap().trim_end_matches('>').to_string()
        })
        .collect()
}

fn normalise(value: &serde_json::Value) -> Answer {
    let consistent = value["consistent"].as_bool().unwrap();
    if !consistent {
        return (false, BTreeSet::new(), BTreeSet::new());
    }
    let unsat: BTreeSet<String> = names(&value["unsatisfiable"])
        .into_iter()
        .filter(|n| n != "Nothing")
        .collect();
    let subs = value["subsumptions"]
        .as_array()
        .unwrap()
        .iter()
        .map(|pair| {
            let pair = names(pair);
            (pair[0].clone(), pair[1].clone())
        })
        .filter(|(sub, sup)| {
            sub != sup && !unsat.contains(sub) && !unsat.contains(sup) && sup != "Thing"
        })
        .collect();
    (true, subs, unsat)
}

/// `Some(answer)` when km answered within `cap`, `None` when it deferred
/// (exit 3) or ran out of time (killed).
fn classify(path: &Path, route: &str, no_saturation: bool, cap: Duration) -> Option<serde_json::Value> {
    let mut command = Command::new(env!("CARGO_BIN_EXE_km"));
    for (key, _) in std::env::vars() {
        if key.starts_with("KM_") {
            command.env_remove(key);
        }
    }
    command.env("KM_THREADS", "1").env("KM_ROUTE", route);
    if no_saturation {
        command.env("KM_HT_NO_SATURATION", "1");
    }
    let out = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!(
        "bridge_kportw_{}_{}_{}_{}.json",
        std::process::id(),
        route,
        no_saturation,
        path.file_stem().unwrap().to_string_lossy()
    ));
    let mut child = command
        .arg("classify")
        .arg(path)
        .stdout(std::fs::File::create(&out).unwrap())
        .stderr(Stdio::null())
        .spawn()
        .expect("run km classification");
    let start = Instant::now();
    let status = loop {
        if let Some(status) = child.try_wait().unwrap() {
            break Some(status);
        }
        if start.elapsed() > cap {
            let _ = child.kill();
            let _ = child.wait();
            break None;
        }
        std::thread::sleep(Duration::from_millis(50));
    };
    let text = std::fs::read_to_string(&out).unwrap_or_default();
    let _ = std::fs::remove_file(&out);
    match status {
        Some(s) if s.success() => Some(serde_json::from_str(&text).unwrap()),
        Some(s) => {
            assert_eq!(s.code(), Some(3), "{}: km failed with {s}", path.display());
            None
        }
        None => None,
    }
}

fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/bridge_kportw_termination")
        .join(name)
}

fn expected(path: &Path) -> Answer {
    let gold = path.with_extension("hermit.json");
    normalise(&serde_json::from_str(&std::fs::read_to_string(gold).unwrap()).unwrap())
}


fn exact(name: &str, no_saturation: bool) {
    let path = fixture(name);
    let answer = classify(&path, "ht_bridge", no_saturation, Duration::from_secs(20))
        .unwrap_or_else(|| panic!("{name}: no answer within 20 s"));
    assert_eq!(normalise(&answer), expected(&path), "{name} no_saturation={no_saturation}");
}

#[test]
fn w1_abox_qualified_exact() {
    exact("w1.ofn", false);
    exact("w1.ofn", true);
}

#[test]
fn w2_qualified_class_test_exact() {
    exact("w2.ofn", false);
    exact("w2.ofn", true);
}

#[test]
fn w4_exact() {
    exact("w4.ofn", false);
    exact("w4.ofn", true);
}

#[test]
fn w6_unqualified_class_test_exact() {
    exact("w6.ofn", false);
    exact("w6.ofn", true);
}
