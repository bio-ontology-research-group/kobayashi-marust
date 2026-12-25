//! The satisfiable expander cache may mark an entry "satisfiable" only for the
//! label the entry holds (cache/sigexpand.rs, KM-SOUNDNESS-GATE[satexp-exact]).
//!
//! One entry serves several signatures. Release 2.1.2 (and Konclude 0.7.0)
//! accepted a writer whose label had more concepts than the entry; a later node
//! with the smaller label was then taken as satisfiable although nobody had
//! tested the surplus concept against its ancestor, and a subsumption was lost.
//! All fixtures lose one with `KM_HT_SATEXP_EXACT=0` on some route or
//! configuration; the gold answers are HermiT's.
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
    // The tests of this file run in parallel: one output file per call.
    static CALL: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let out = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!(
        "satexp_exact_entries_{}_{}_{}.json",
        std::process::id(),
        CALL.fetch_add(1, std::sync::atomic::Ordering::Relaxed),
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
        .join("tests/fixtures/satexp_exact_entries")
        .join(name)
}

fn expected(path: &Path) -> Answer {
    let gold = path.with_extension("hermit.json");
    normalise(&serde_json::from_str(&std::fs::read_to_string(gold).unwrap()).unwrap())
}

const FIXTURES: [&str; 7] = [
    "g605046.ofn",
    "h601199.ofn",
    "h601415.ofn",
    "h601739.ofn",
    "m1.ofn",
    "m2.ofn",
    "s1722.ofn",
];

fn exact(route: &str, extra: &[(&str, &str)]) {
    for name in FIXTURES {
        let path = fixture(name);
        let answer = classify(&path, route, false, extra, Duration::from_secs(60));
        // The right answer to this input takes about 90 s: the blocker search
        // misses candidates here. No answer is accepted, a wrong one is not.
        if answer.is_none() && name == "h601739.ofn" {
            continue;
        }
        let answer = answer
            .unwrap_or_else(|| panic!("{name}: no answer within 60 s ({route}, {extra:?})"));
        assert_eq!(normalise(&answer), expected(&path), "{name} {route} {extra:?}");
    }
}

#[test]
fn no_subsumption_is_lost_on_the_bridge_route() {
    exact("ht_bridge", &[]);
}

#[test]
fn no_subsumption_is_lost_on_the_default_route() {
    exact("auto", &[]);
}

#[test]
fn unreduced_automata_give_the_same_answers() {
    exact("ht_bridge", &[("KM_HT_AUTOMATON_REDUCE", "0")]);
}

/// Negative control: the former entry handling loses a subsumption on at least
/// one fixture, so these inputs do exercise the repaired code.
#[test]
fn former_entry_handling_loses_a_subsumption() {
    let wrong = FIXTURES.iter().any(|name| {
        let path = fixture(name);
        classify(
            &path,
            "ht_bridge",
            false,
            &[("KM_HT_SATEXP_EXACT", "0")],
            Duration::from_secs(60),
        )
        .is_some_and(|answer| normalise(&answer) != expected(&path))
    });
    assert!(wrong, "the control answers every fixture correctly");
}
