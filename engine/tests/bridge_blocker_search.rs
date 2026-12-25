//! The blocker candidate search of the HT tableau must offer every earlier
//! node that can block (completion/u20.rs,
//! `get_anywhere_blocking_individual_node_canidate_hashed`).
//!
//! Both inputs have only infinite tree models, so the bridge terminates only
//! through blocking. Release 2.1.2 built an unbounded tree and gave up after
//! its 30 s budget:
//!
//! - `replayed_label.ofn` (with reduced role automata): a successor whose
//!   label is complete at its first blocking test was never entered into the
//!   lazy candidate map, so no later node could be blocked by it;
//! - `predecessor_retest.ofn`: a node that failed condition B2 against the
//!   right blocker (its predecessor did not yet carry what the blocker's
//!   backward universals send) was never compared with it again, because the
//!   blocker's label had not changed.
//!
//! The gold answers are HermiT's; the tests require them within 20 s on the
//! forced bridge route, with and without the saturation pre-pass, and with
//! Konclude's unreduced automata.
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
fn classify(
    path: &Path,
    route: &str,
    no_saturation: bool,
    extra: &[(&str, &str)],
    cap: Duration,
) -> Option<serde_json::Value> {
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
    for (key, value) in extra {
        command.env(key, value);
    }
    let out = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!(
        "bridge_blocker_search_{}_{}_{}_{}_{}.json",
        std::process::id(),
        route,
        no_saturation,
        extra.len(),
        path.file_stem().unwrap().to_string_lossy()
    ));
    let mut child = command
        .arg("classify")
        .arg("--lenient")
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
        .join("tests/fixtures/bridge_blocker_search")
        .join(name)
}

fn expected(path: &Path) -> Answer {
    let gold = path.with_extension("hermit.json");
    normalise(&serde_json::from_str(&std::fs::read_to_string(gold).unwrap()).unwrap())
}

fn exact(name: &str, no_saturation: bool, extra: &[(&str, &str)]) {
    let path = fixture(name);
    let answer = classify(&path, "ht_bridge", no_saturation, extra, Duration::from_secs(20))
        .unwrap_or_else(|| panic!("{name}: no answer within 20 s ({extra:?})"));
    assert_eq!(
        normalise(&answer),
        expected(&path),
        "{name} no_saturation={no_saturation} {extra:?}"
    );
}

#[test]
fn replayed_label_node_is_offered_as_blocker() {
    exact("replayed_label.ofn", false, &[]);
    exact("replayed_label.ofn", true, &[]);
    exact("replayed_label.ofn", false, &[("KM_HT_AUTOMATON_REDUCE", "0")]);
}

#[test]
fn node_rejected_by_b2_is_retested_after_predecessor_changed() {
    exact("predecessor_retest.ofn", false, &[]);
    exact("predecessor_retest.ofn", true, &[]);
    exact("predecessor_retest.ofn", false, &[("KM_HT_AUTOMATON_REDUCE", "0")]);
}

/// The repaired search must agree with an exhaustive scan: the diagnostic
/// cross-check reports no missed blocker on either input.
#[test]
fn exhaustive_cross_check_reports_no_missed_blocker() {
    for name in ["replayed_label.ofn", "predecessor_retest.ofn"] {
        let mut command = Command::new(env!("CARGO_BIN_EXE_km"));
        for (key, _) in std::env::vars() {
            if key.starts_with("KM_") {
                command.env_remove(key);
            }
        }
        let output = command
            .env("KM_THREADS", "1")
            .env("KM_ROUTE", "ht_bridge")
            .env("KM_HT_BLOCK_SEARCH_VERIFY", "1")
            .arg("classify")
            .arg("--lenient")
            .arg(fixture(name))
            .output()
            .expect("run km classification");
        assert!(output.status.success(), "{name}: {}", output.status);
        let err = String::from_utf8_lossy(&output.stderr);
        assert!(!err.contains("BLOCK-MISS"), "{name}: {err}");
    }
}
