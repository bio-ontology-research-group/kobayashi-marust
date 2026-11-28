//! Regressions for disjoint data properties with a finite range
//! (docs/KONCLUDE-HT-ALGORITHM-PROOF.md section 7, `tests/konclude-ht-datatypes/d16`–`d18`).
//!
//! Ten pairwise disjoint data properties `p0 … p9`, `A ⊑ ∀pᵢ.integer[1,9]`
//! and one forced value on each (`d16`: `A ⊑ ∃pᵢ.integer[1,9]`; `d17`:
//! `Bᵢ ≡ ∀pᵢ.xsd:string`, `A ⊑ ¬Bᵢ`). `A` needs ten different values in a
//! nine-value range, so `A` and `Z ⊑ A` are unsatisfiable. `d18` has nine
//! roles and is satisfiable.
//!
//! Before the fix the bridge answered `d17` and the default route answered
//! `d16`, `d17` with `A` satisfiable (`DROPPED 0`): the bridge's value
//! requirement counted `∀`/`¬∀` as 0, and the frontend's `data_count_bound`
//! ignored single forced witnesses across disjoint data roles, so
//! `integer[1,9]` (nine values, above the cover cap 8) got no exact cover.
//!
//! The exact cover makes the unsatisfiable inputs a pigeonhole search that
//! neither route finishes quickly. The tests therefore require, for `d16` and
//! `d17`, that km gives no wrong answer within a time cap (the right answer,
//! a deferral, or no answer), and the exact HermiT answer for `d18`.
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
fn classify(path: &Path, route: &str, cap: Duration) -> Option<serde_json::Value> {
    let mut command = Command::new(env!("CARGO_BIN_EXE_km"));
    for (key, _) in std::env::vars() {
        if key.starts_with("KM_") {
            command.env_remove(key);
        }
    }
    command.env("KM_THREADS", "1").env("KM_ROUTE", route);
    let out = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!(
        "bridge_disjoint_data_{}_{}_{}.json",
        std::process::id(),
        route,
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
        .join("tests/fixtures/bridge_disjoint_data_values")
        .join(name)
}

fn expected(path: &Path) -> Answer {
    let gold = path.with_extension("hermit.json");
    normalise(&serde_json::from_str(&std::fs::read_to_string(gold).unwrap()).unwrap())
}

fn no_wrong_answer(name: &str, route: &str) {
    let path = fixture(name);
    if let Some(answer) = classify(&path, route, Duration::from_secs(15)) {
        assert_eq!(normalise(&answer), expected(&path), "{name} [{route}]");
    }
}

fn exact(name: &str, route: &str) {
    let path = fixture(name);
    let answer = classify(&path, route, Duration::from_secs(60))
        .unwrap_or_else(|| panic!("{name} [{route}]: no answer"));
    assert_eq!(normalise(&answer), expected(&path), "{name} [{route}]");
}

#[test]
fn d16_no_wrong_answer_on_either_route() {
    no_wrong_answer("d16.ofn", "ht_bridge");
    no_wrong_answer("d16.ofn", "auto");
}

#[test]
fn d17_no_wrong_answer_on_either_route() {
    no_wrong_answer("d17.ofn", "ht_bridge");
    no_wrong_answer("d17.ofn", "auto");
}

#[test]
fn d18_exact_on_both_routes() {
    exact("d18.ofn", "ht_bridge");
    exact("d18.ofn", "auto");
}
