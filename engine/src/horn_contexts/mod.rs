//! Classification by Horn contexts (opt-in: `KM_HORN_CONTEXTS=1`).
//!
//! The Horn part of the clauses is saturated in contexts that tell elements
//! apart only by the existential they were made for and by what their
//! predecessor sent. That gives a sound lower bound. Model runs then decide the
//! disjunctions and number restrictions and check the finished model, which
//! gives an upper bound; case distinctions prove what is still missing. An
//! answer is published only if the bounds meet for every class. In all other
//! cases the worker fails and KM takes its ordinary route.
//! Proofs: `docs/HORN-CONTEXTS.md`.

mod base;
mod choose;
mod clauses;
mod export;
mod nodes;
mod replay;
pub use replay::finite_check_command;
mod search;
mod simplify;
mod snapshot;
mod store;
mod tables;
mod witness;

use crate::json_io::JClause;
use clauses::Refusal;
use std::collections::BTreeMap;
use std::time::{Duration, Instant};

/// Row of an unsatisfiable class, as the other workers write it.
pub const NOTHING: &str = "owl:Nothing";

#[derive(Clone)]
pub struct Limits {
    pub until: Instant,
    pub bytes: u64,
    /// `None`: a model run is made in a forked copy of the process. Else it is
    /// made in place, and this file holds the proved state meanwhile
    /// (`snapshot`): the only way on a system without `fork`.
    pub state: Option<std::path::PathBuf>,
}
impl Limits {
    fn exceeded(&self) -> Option<Refusal> {
        if Instant::now() >= self.until {
            return Some("time limit".into());
        }
        (resident_bytes() > self.bytes).then(|| "memory limit".into())
    }
}
fn resident_bytes() -> u64 {
    crate::mem::current_rss_kib().unwrap_or(0) * 1024
}

/// Environment variable: `file` makes the model runs in place on a system
/// that could fork (tests, and to measure what a system without `fork` gets).
pub const TRIAL_ENV: &str = "KM_HC_TRIAL";
/// Environment variable: the file for the proved state during such a run.
pub const STATE_ENV: &str = "KM_HC_STATE";

/// Where the proved state is kept during a model run, or `None` if model runs
/// are made in forked copies.
fn state_file() -> Option<std::path::PathBuf> {
    if cfg!(unix) && !std::env::var(TRIAL_ENV).is_ok_and(|v| v == "file") {
        return None;
    }
    let named = std::env::var_os(STATE_ENV).map(std::path::PathBuf::from);
    Some(named.unwrap_or_else(|| std::env::temp_dir().join(format!("km-horn-contexts-{}.state", std::process::id()))))
}
/// What the code that runs inside a model run reads from the environment,
/// read once. A model run in a forked copy of the process must not read the
/// environment itself: the standard library guards it with a lock, and if
/// another thread held that lock at the moment of the fork, nobody releases
/// it in the copy, which then waits for ever (seen in the unit tests, where
/// other test threads set variables: 5 of 24 runs of the whole set).
pub(crate) struct Settings {
    timing: bool,
    pub check_both: bool,
    pub dump: Option<std::ffi::OsString>,
    pub dump_min: u32,
}
pub(crate) fn settings() -> &'static Settings {
    static SETTINGS: std::sync::OnceLock<Settings> = std::sync::OnceLock::new();
    SETTINGS.get_or_init(|| Settings {
        timing: std::env::var_os("KM_TIMING").is_some(),
        check_both: std::env::var("KM_HC_CHECK").is_ok_and(|v| v == "both"),
        dump: std::env::var_os("KM_HC_DUMP"),
        dump_min: std::env::var("KM_HC_DUMP_MIN").ok().and_then(|v| v.parse().ok()).unwrap_or(100_000),
    })
}
fn timing(message: impl Fn() -> String) {
    if settings().timing {
        crate::orchestrate::timing_mark(&format!("horn contexts: {} ({} MiB)", message(), resident_bytes() >> 20));
    }
}

/// Is `name` one the clausifier makes up? A class with such a name is refused.
pub fn is_internal(name: &str) -> bool {
    clauses::internal(name)
}

/// Superclasses of every class in `clauses` and `classes`; an unsatisfiable
/// class has the single row entry [`NOTHING`]. `Err` says why there is no answer.
#[cfg(test)]
fn classify(
    clauses: &[JClause],
    classes: &[String],
    limits: Limits,
) -> Result<BTreeMap<String, Vec<String>>, Refusal> {
    classify_with(clauses, classes, limits, None)
}

/// The source the answer is checked against: every structure from which a
/// class is reported as satisfiable, or as not below another, is verified to be
/// a model of its axioms (`export`). `None` only in the unit tests of the engine.
pub(crate) struct Checked<'a> {
    pub source: &'a crate::orchestrate::model_check::Source,
    /// Names of the clauses to full IRIs.
    pub iri: &'a BTreeMap<String, String>,
    pub individuals: &'a export::IndividualSpec,
}

/// Superclasses of every class.
fn classify_with(
    clauses: &[JClause],
    classes: &[String],
    limits: Limits,
    checked: Option<Checked>,
) -> Result<BTreeMap<String, Vec<String>>, Refusal> {
    let program = clauses::prepare(clauses, classes)?;
    timing(|| format!("{} clauses prepared, {} atoms", clauses.len(), program.atoms));
    let check = match &checked {
        None => None,
        Some(c) => Some(export::Check::new(c.source, &program, c.iri, c.individuals).map_err(|why| format!("no check of models: {why}"))?),
    };
    let name = |a: u32| program.names[a as usize].clone();
    let answer = search::classify(&program, limits, check.as_ref())?;
    if answer.iter().all(|(_, supers)| supers.is_none()) {
        return Err("no satisfiable class: consistency is not shown".into());
    }
    let row = |s: Option<Vec<u32>>| s.map_or_else(|| vec![NOTHING.to_string()], |v| v.into_iter().map(name).collect());
    Ok(answer.into_iter().map(|(c, supers)| (name(c), row(supers))).collect())
}

#[derive(serde::Deserialize)]
struct Input {
    clauses: Vec<JClause>,
}

/// What the caller says about the source besides its clauses.
#[derive(serde::Deserialize)]
struct About {
    /// Names of the clauses to full IRIs.
    iri: BTreeMap<String, String>,
    individuals: export::IndividualSpec,
}

/// `km horn-contexts CLAUSES CLASSES SECONDS BYTES SOURCE ABOUT`: the answer as
/// JSON on standard output, or exit code 3 and the reason on standard error.
/// `SOURCE` is the ontology as the caller got it (with its assertions); every
/// model is checked against it. A process of its own because the model runs are
/// forked copies where the system can fork (this thread is the only one that
/// runs while they are made), and because a model run made in place
/// ([`Limits::state`]) that runs out of memory then takes only this process.
pub fn worker(args: &[String]) -> Result<(), Refusal> {
    let [clauses, classes, seconds, bytes, source, about] = args else { return Err("arguments".into()) };
    let text = |e: &dyn std::fmt::Display| e.to_string();
    // 0 seconds: no time limit.
    let seconds: u64 = seconds.parse().map_err(|e| text(&e))?;
    let never = Duration::from_secs(100 * 365 * 86400);
    let limits = Limits {
        until: Instant::now() + if seconds == 0 { never } else { Duration::from_secs(seconds).min(never) },
        bytes: bytes.parse().map_err(|e| text(&e))?,
        state: state_file(),
    };
    let input: Input =
        serde_json::from_slice(&std::fs::read(clauses).map_err(|e| text(&e))?).map_err(|e| text(&e))?;
    let classes: Vec<String> =
        serde_json::from_slice(&std::fs::read(classes).map_err(|e| text(&e))?).map_err(|e| text(&e))?;
    let source = std::fs::read_to_string(source).map_err(|e| text(&e))?;
    // For `km finite-check` on the structures written with `KM_HC_DUMP` (`export::dump`).
    if let Some(dir) = std::env::var_os("KM_HC_DUMP") {
        let _ = std::fs::write(std::path::Path::new(&dir).join("source.ofn"), &source);
    }
    let about: About = serde_json::from_slice(&std::fs::read(about).map_err(|e| text(&e))?).map_err(|e| text(&e))?;
    let rows = crate::bigstack::run("horn-contexts", 1 << 30, move || {
        let source = crate::orchestrate::model_check::parse_source(&source)
            .map_err(|why| format!("no check of models: {why}"))?;
        timing(|| format!("source read for the check: {} axioms", source.axioms.len()));
        let checked = Checked { source: &source, iri: &about.iri, individuals: &about.individuals };
        classify_with(&input.clauses, &classes, limits, Some(checked))
    })??;
    let out = std::io::BufWriter::new(std::io::stdout().lock());
    serde_json::to_writer(out, &rows).map_err(|e| text(&e))
}

#[cfg(test)]
mod tests;
