//! KM's own hypertableau is switched off (docs/OWN-HT-OFF.md).
//!
//! Before 1.8.1 the route `ht_full` answered `CONSISTENT 1` on twelve
//! inconsistent probes (negative role assertions or `SameIndividual` with
//! role chains or transitivity, `Trans(t)` with `∀t.C`; recorded in
//! docs/CB-ALGORITHM-PROOF.md, sections 4.23-4.25 and 4.55). The fixtures in
//! `fixtures/own_ht_off/` are those probes plus `nn21`, a consistent control.
//! The expected verdicts are HermiT 1.4's (OWL API 5.1.9).
//!
//! Contract: on every probe, every route of `km routes` either declines
//! (non-zero exit, nothing on stdout) or publishes HermiT's verdict; `auto`
//! always publishes it; and a route that only KM's own hypertableau could
//! answer is refused up front (exit 2, naming docs/OWN-HT-OFF.md).
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

const BOUND: Duration = Duration::from_secs(120);

/// (fixture, HermiT 1.4 consistency).
const PROBES: &[(&str, bool)] = &[
    ("nn10", false),
    ("nn13", false),
    ("nn19", false),
    ("nn20", false),
    ("nn21", true),
    ("nn22", false),
    ("nn23", false),
    ("nn24", false),
    ("si1", false),
    ("si2", false),
    ("dr2", false),
    ("k2", false),
    ("k10", false),
];

/// Routes whose only answer producer was KM's own hypertableau.
const SWITCHED_OFF: &[&str] = &[
    "ht_general",
    "ht_qo",
    "ht_shoq",
    "ht_card",
    "ht_features",
    "ht_full",
    "card_fn",
    "nominal_ni_tbox",
];

fn fixture(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/own_ht_off")
        .join(format!("{name}.ofn"))
}

struct Run {
    code: Option<i32>,
    stdout: String,
    stderr: String,
}

/// `km <args> <path>` with every ambient `KM_*` variable removed and `env`
/// added; a run past `BOUND` is killed and counts as a decline.
fn km(args: &[&str], path: &Path, env: &[(&str, &str)]) -> Run {
    let mut command = Command::new(env!("CARGO_BIN_EXE_km"));
    for (key, _) in std::env::vars_os() {
        if key.to_string_lossy().starts_with("KM_") {
            command.env_remove(key);
        }
    }
    command.envs(env.iter().copied());
    command.args(args).arg(path).stdout(Stdio::piped()).stderr(Stdio::piped());
    let started = Instant::now();
    let mut child = command.spawn().unwrap();
    let mut stdout_pipe = child.stdout.take().unwrap();
    let mut stderr_pipe = child.stderr.take().unwrap();
    let out = std::thread::spawn(move || {
        let mut s = String::new();
        stdout_pipe.read_to_string(&mut s).unwrap();
        s
    });
    let err = std::thread::spawn(move || {
        let mut s = String::new();
        stderr_pipe.read_to_string(&mut s).unwrap();
        s
    });
    let code = loop {
        if let Some(status) = child.try_wait().unwrap() {
            break status.code();
        }
        if started.elapsed() > BOUND {
            let _ = child.kill();
            let _ = child.wait();
            break None;
        }
        std::thread::sleep(Duration::from_millis(20));
    };
    Run { code, stdout: out.join().unwrap(), stderr: err.join().unwrap() }
}

fn consistency(stdout: &str) -> Option<bool> {
    match stdout.lines().next()? {
        "CONSISTENT 1" => Some(true),
        "CONSISTENT 0" => Some(false),
        _ => None,
    }
}

fn routes() -> Vec<(String, bool)> {
    let output = Command::new(env!("CARGO_BIN_EXE_km")).arg("routes").output().unwrap();
    assert!(output.status.success());
    let rows: Vec<(String, bool)> = String::from_utf8(output.stdout)
        .unwrap()
        .lines()
        .map(|line| {
            let mut fields = line.split('\t');
            let name = fields.next().unwrap().to_string();
            let off = fields.next().is_some_and(|text| text.starts_with("switched off"));
            (name, off)
        })
        .collect();
    assert!(rows.len() >= 40, "{rows:?}");
    rows
}

#[test]
fn km_routes_marks_exactly_the_own_hypertableau_routes() {
    let marked: Vec<String> =
        routes().into_iter().filter(|(_, off)| *off).map(|(name, _)| name).collect();
    assert_eq!(marked, SWITCHED_OFF.iter().map(|s| s.to_string()).collect::<Vec<_>>());
}

#[test]
fn explicit_own_hypertableau_routes_are_refused() {
    let path = fixture("k10");
    for route in SWITCHED_OFF {
        for run in [
            km(&["classify", "--lines", "--route", route], &path, &[]),
            km(&["classify", "--lines"], &path, &[("KM_ROUTE", route)]),
            km(&["classify"], &path, &[("KM_ROUTE", route)]),
        ] {
            assert_eq!(run.code, Some(2), "{route}: {}", run.stderr);
            assert!(run.stdout.is_empty(), "{route} published {:?}", run.stdout);
            assert!(
                run.stderr.contains("switched off") && run.stderr.contains("docs/OWN-HT-OFF.md"),
                "{route}: {}",
                run.stderr
            );
        }
    }
}

#[test]
fn auto_answers_every_probe_like_hermit() {
    for (name, expected) in PROBES {
        let run = km(&["classify", "--lines"], &fixture(name), &[]);
        assert_eq!(run.code, Some(0), "{name}: {}", run.stderr);
        assert_eq!(consistency(&run.stdout), Some(*expected), "{name}: {}", run.stdout);
    }
}

/// The former wrong answers: no route may publish `CONSISTENT 1` on an
/// inconsistent probe, nor any verdict other than HermiT's.
#[test]
fn no_route_publishes_a_wrong_verdict_on_the_probes() {
    let routes = routes();
    let jobs: Vec<(usize, usize)> = (0..PROBES.len())
        .flat_map(|p| (0..routes.len()).map(move |r| (p, r)))
        .collect();
    let next = AtomicUsize::new(0);
    let answered = AtomicUsize::new(0);
    let declined = AtomicUsize::new(0);
    let failures = std::sync::Mutex::new(Vec::new());
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| loop {
                let index = next.fetch_add(1, Ordering::Relaxed);
                let Some(&(probe, route)) = jobs.get(index) else { break };
                let (name, expected) = PROBES[probe];
                let (route, off) = &routes[route];
                let run = km(&["classify", "--lines"], &fixture(name), &[("KM_ROUTE", route)]);
                let mut fail = |why: String| {
                    failures.lock().unwrap().push(format!("{name} on {route}: {why}"))
                };
                if run.code != Some(0) {
                    if route == "auto" {
                        fail(format!("auto declined: {}", run.stderr));
                    } else if *off && run.code != Some(2) {
                        fail(format!("switched-off route exited {:?}", run.code));
                    }
                    if !run.stdout.is_empty() {
                        fail(format!("a decline published {:?}", run.stdout));
                    }
                    declined.fetch_add(1, Ordering::Relaxed);
                    continue;
                }
                answered.fetch_add(1, Ordering::Relaxed);
                if *off {
                    fail("a switched-off route answered".into());
                }
                if consistency(&run.stdout) != Some(expected) {
                    fail(format!("published {:?}, HermiT: CONSISTENT {}", run.stdout.lines().next(), expected as u8));
                }
            });
        }
    });
    let failures = failures.into_inner().unwrap();
    assert!(failures.is_empty(), "{} failure(s):\n{}", failures.len(), failures.join("\n"));
    let (answered, declined) = (answered.into_inner(), declined.into_inner());
    eprintln!("answered {answered}, declined {declined} of {}", jobs.len());
    // At least auto answers every probe; the switched-off routes decline it.
    assert!(answered >= PROBES.len() && declined >= PROBES.len() * SWITCHED_OFF.len());
}
