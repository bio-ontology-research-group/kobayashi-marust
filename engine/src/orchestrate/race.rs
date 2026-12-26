//! Reasoner races (Phase 3a — the deployed production config). Port of
//! `owl_classify._race_absorbed_plain`, `_spawn_tableau`, `_race_cb_vs_tableau`.
//!
//! `race_absorbed_plain` is SEQUENTIAL (an 8 s plain probe, then the absorbed set
//! with the full budget) — only one engine is ever resident, respecting the job
//! memcap. `race_cb_vs_tableau` is the one concurrent race: the engine work runs
//! in a scoped thread while the label-caching tableau is spawned lazily after a
//! grace delay; the first sound+complete finisher wins and the loser is killed
//! (`cancel_and_kill_engines` SIGKILLs the engine children and blocks any retry).

use std::borrow::Cow;
use std::collections::BTreeMap;
use std::fs::File;
use std::io::{BufRead, BufReader, Write};
use std::path::Path;
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};

use crate::json_io::{JClause, JInput};

use super::{cb_to_ht, engine_run, frontend_run, parse_out, Config, EngineOut, OrchestrateError};

// Returns pages from the supervisor's transient conversion arena before a
// worker grows its own completion state. See `crate::mem` for the contract:
// no live allocation or reasoner state changes, only resident-set accounting.
use crate::mem::release_transient_heap;

// ---------------------------------------------------------------------------
// deferred engine thread count
// ---------------------------------------------------------------------------
/// Engine thread count for a CB stack that may start before the count is
/// known. `race_cb_vs_ht` starts the CB stack first and only then reads,
/// converts, and serialises the HT worker's input; the stack's engine thread
/// count depends on that converted input (a large synchronous bridge limits its
/// concurrent CB fallback to one thread), but the stack needs the count only
/// when it spawns its first engine, after its own plain-frontend probe. The
/// cell resolves once; `get` blocks until it has. Fixed callers use `ready`.
#[derive(Clone)]
pub struct ThreadBudget {
    inner: Arc<(Mutex<Option<Option<usize>>>, std::sync::Condvar)>,
}

impl ThreadBudget {
    pub fn ready(threads: Option<usize>) -> Self {
        ThreadBudget {
            inner: Arc::new((Mutex::new(Some(threads)), std::sync::Condvar::new())),
        }
    }

    pub fn pending() -> Self {
        ThreadBudget {
            inner: Arc::new((Mutex::new(None), std::sync::Condvar::new())),
        }
    }

    /// Resolve the count. The first resolution wins; later ones are ignored.
    pub fn resolve(&self, threads: Option<usize>) {
        let (slot, ready) = &*self.inner;
        let mut guard = slot.lock().unwrap();
        if guard.is_none() {
            *guard = Some(threads);
        }
        ready.notify_all();
    }

    /// The resolved count, blocking until `resolve` has run.
    pub fn get(&self) -> Option<usize> {
        let (slot, ready) = &*self.inner;
        let mut guard = slot.lock().unwrap();
        while guard.is_none() {
            guard = ready.wait(guard).unwrap();
        }
        guard.unwrap()
    }

    pub fn is_resolved(&self) -> bool {
        self.inner.0.lock().unwrap().is_some()
    }

    /// A guard that resolves the cell to `fallback` when dropped unless it
    /// was resolved explicitly first, so a racer blocked in `get` can never
    /// outlive the thread that owed it a count (including on unwinding).
    pub fn resolve_on_drop(&self, fallback: Option<usize>) -> ThreadBudgetGuard {
        ThreadBudgetGuard {
            budget: self.clone(),
            fallback,
        }
    }
}

pub struct ThreadBudgetGuard {
    budget: ThreadBudget,
    fallback: Option<usize>,
}

impl Drop for ThreadBudgetGuard {
    fn drop(&mut self) {
        self.budget.resolve(self.fallback);
    }
}

// ---------------------------------------------------------------------------
// tableau output -> engine `out` shape
// ---------------------------------------------------------------------------
/// All three fields are REQUIRED: every tableau/HT worker serialises the full
/// `Classification` shape, so a structurally-valid-but-empty object (`{}`, a
/// truncated write, a version skew) must fail to parse — the race then treats
/// the arm as having no answer and CB stays authoritative — rather than decode
/// into a fail-open "consistent, nothing subsumes" verdict that would win the
/// race and kill the CB engine.
#[derive(Clone, serde::Deserialize)]
struct TOutput {
    consistent: bool,
    subsumptions: Vec<[String; 2]>,
    unsatisfiable: Vec<String>,
}

/// An HT worker answer decoded from the compact dictionary transport. Like
/// the pair list it lists only subjects that have a superclass, so the
/// publication coverage guard treats it as pair-form (docs/ROUTING.md).
fn ht_pair_form(mut out: EngineOut) -> EngineOut {
    out.pair_form = true;
    out
}

fn tableau_to_out(t: TOutput) -> EngineOut {
    let mut subs: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for [subject, superclass] in t.subsumptions {
        subs.entry(subject).or_default().push(superclass);
    }
    for unsatisfiable in t.unsatisfiable {
        subs.entry(unsatisfiable)
            .or_default()
            .push("owl:Nothing".to_string());
    }
    EngineOut {
        subsumptions: subs,
        compact_subsumptions: None,
        inconsistent: !t.consistent,
        dropped: 0,
        unresolved: Vec::new(),
        pair_form: true,
        worker_model_path: None,
        worker_model_payload: None,
    }
}

// ---------------------------------------------------------------------------
// lazily-spawned label-caching tableau racer
// ---------------------------------------------------------------------------
fn spawn_tableau(
    cfg: &Config,
    clauses_path: &Path,
    named: &std::collections::HashSet<String>,
) -> Option<(Child, super::tmpfile::TempPath)> {
    if !cfg.tab_race || engine_run::is_cancelled() {
        return None;
    }
    let (tab_prog, tab_pre) = cfg.tab_cmd();
    let (cl, rbox, cards, definers, source_axioms, nominal_abox, data_roles): (
        Vec<JClause>,
        Vec<Vec<String>>,
        Vec<crate::json_io::CardMeta>,
        Vec<crate::json_io::DefinerMeta>,
        Vec<crate::json_io::SourceAxiomMeta>,
        crate::json_io::NominalAboxMeta,
        Vec<String>,
    ) = {
        // from_slice on a read buffer, not from_reader — the clause file is
        // multi-MB on large onts and the reader path is markedly slower.
        let buf = std::fs::read(clauses_path).ok()?;
        let mut v: JInput = serde_json::from_slice(&buf).ok()?;
        if std::env::var_os("KM_DISJOINT_UNION_ABOX_CONSISTENT").is_some() {
            v.nominal_abox = crate::json_io::NominalAboxMeta::default();
        }
        (
            v.clauses,
            v.rbox,
            v.cardinalities,
            v.definers,
            v.source_axioms,
            v.nominal_abox,
            v.data_roles,
        )
    };
    // giants: the engine path owns them
    if cl.len() > cfg.tab_max_clauses {
        return None;
    }
    // no disjunctive head => deterministic => the engine handles it
    if !cl.iter().any(|c| c.head.len() >= 2) {
        return None;
    }
    let mut tin = cb_to_ht::convert(
        &cl,
        Some(&rbox),
        named,
        &cards,
        &definers,
        &source_axioms,
        false,
        &[],
        false,
    );
    cb_to_ht::attach_data_roles(&mut tin, &data_roles);
    cb_to_ht::install_nominal_abox(&mut tin, &nominal_abox);
    // Diagnostic parity with the HT racer: preserve the exact converted input
    // before any legacy-tableau fragment fence is applied.  This is inert unless
    // explicitly requested and makes a declined race distinguishable from a
    // worker failure without weakening a single soundness gate.
    if let Some(path) = std::env::var_os("KM_TAB_DUMP_TIN") {
        if let Ok(bytes) = serde_json::to_vec(&tin) {
            let _ = std::fs::write(path, bytes);
        }
    }
    if std::env::var_os("KM_TAB_TRACE").is_some() {
        eprintln!(
            "KM_TAB_ROUTE clauses={} converted={} dropped={} fenced={} nominals={} inverse={} number={}",
            cl.len(),
            tin.clauses.len(),
            tin.dropped,
            tin.fenced.len(),
            tin.nominals.len(),
            tin.inverse,
            tin.number,
        );
        for fence in &tin.fenced {
            eprintln!(
                "KM_TAB_ROUTE fence={} detail={}",
                fence.reason, fence.detail
            );
        }
    }
    // only race when the TInput faithfully represents the ontology
    if !tin.fenced.is_empty() || tin.dropped != 0 {
        return None;
    }
    if !tin.nominals.is_empty() {
        return None;
    }
    if !cfg.tab_feat && (tin.inverse || tin.number) {
        return None;
    }
    let out_path = super::tmpfile::TempPath::new(".tabrace.json");
    let mut cmd = engine_run::worker_command(&tab_prog, &tab_pre, cfg.tab_race_nice.then_some("19"), true);
    cfg.prepare_classification_worker(&mut cmd);
    cmd.stdin(Stdio::piped())
        .stdout(File::create(out_path.path()).ok()?)
        .stderr(Stdio::null())
        .env("KM_TAB_CACHE", "1")
        .env("KM_TAB_ORD", &cfg.tab_ord);
    if std::env::var_os("KM_EXPORT_MODEL_ACTIVE").is_some() {
        let mut model_out = out_path.path().as_os_str().to_os_string();
        model_out.push(".model");
        cmd.env("KM_WORKER_MODEL_OUT", model_out);
    }
    crate::mem::release_code_pages();
    let mut child = cmd.spawn().ok()?;
    // feed the TInput on a background thread (ignore broken pipe if the tableau
    // exits before draining — the small TInput never deadlocks)
    let stdin = child.stdin.take()?;
    let bytes = serde_json::to_vec(&tin).ok()?;
    thread::spawn(move || {
        let mut w = stdin;
        let _ = w.write_all(&bytes);
        drop(w);
        drop(bytes);
        release_transient_heap();
    });
    Some((child, out_path))
}

// ---------------------------------------------------------------------------
// CB-engine procedure vs the lazily-spawned tableau; first valid finisher wins
// ---------------------------------------------------------------------------
pub fn race_cb_vs_tableau<F>(
    cfg: &Config,
    clauses_path: &Path,
    named: &std::collections::HashSet<String>,
    engine_run: F,
) -> Result<EngineOut, OrchestrateError>
where
    F: FnOnce() -> Result<EngineOut, OrchestrateError> + Send,
{
    let eng_done = Arc::new(AtomicBool::new(false));
    let parent_synth = crate::frontend::synthetic::current();
    // Every arm bumps this event when it finishes, so the scheduler below
    // wakes immediately instead of at the end of its current sleep quantum.
    let event = engine_run::ArmEvent::new();
    thread::scope(|s| -> Result<EngineOut, OrchestrateError> {
        let ed = eng_done.clone();
        let engine_event = event.clone();
        let thread_synth = parent_synth.clone();
        let handle = s.spawn(move || {
            let _synth = crate::frontend::synthetic::enter_exact(thread_synth);
            let r = engine_run();
            ed.store(true, Ordering::SeqCst);
            engine_event.notify();
            r
        });

        // grace delay: an ontology the engine finishes within it pays zero
        // tableau cost (no clause read, no conversion, no extra process).
        // Adaptive wait (1 ms doubling to 200 ms), cut short by the engine's
        // completion event: a fast engine exit is noticed when it happens
        // instead of after the current quantum.
        let t0 = Instant::now();
        let mut interval = Duration::from_millis(1);
        while t0.elapsed().as_secs_f64() < cfg.tab_race_delay {
            let seen = event.epoch();
            if eng_done.load(Ordering::SeqCst) || engine_run::is_cancelled() {
                break;
            }
            event.wait_past(seen, interval);
            interval = (interval * 2).min(Duration::from_millis(200));
        }
        let mut tab = if eng_done.load(Ordering::SeqCst) || engine_run::is_cancelled() {
            None
        } else {
            spawn_tableau(cfg, clauses_path, named)
        };
        if let Some((child, _)) = tab.as_ref() {
            engine_run::notify_on_exit(child.id(), event.clone());
        }

        let mut winner: Option<EngineOut> = None;
        let mut interval = Duration::from_millis(1);
        loop {
            let seen = event.epoch();
            let mut tab_failed = false;
            if let Some((child, outp)) = tab.as_mut() {
                if let Ok(Some(st)) = child.try_wait() {
                    let mut won = None;
                    if st.success() {
                        if let Ok(bytes) = std::fs::read(outp.path()) {
                            if let Ok(t) = serde_json::from_slice::<TOutput>(&bytes)
                            {
                                let mut w = tableau_to_out(t);
                                w.worker_model_path =
                                    super::model_export::worker_model_sidecar_if_exists(outp.path());
                                won = Some(w);
                            }
                        }
                    }
                    match won {
                        Some(w) => {
                            engine_run::cancel_and_kill_engines();
                            winner = Some(w);
                        }
                        None => tab_failed = true, // tableau failed/fenced: engine answers
                    }
                }
            }
            if winner.is_some() {
                break;
            }
            if tab_failed {
                tab = None;
            }
            if eng_done.load(Ordering::SeqCst) || engine_run::is_cancelled() {
                break;
            }
            event.wait_past(seen, interval);
            interval = (interval * 2).min(Duration::from_millis(50));
        }

        // reap any tableau child still around
        if let Some((mut child, _)) = tab.take() {
            let _ = child.kill();
            let _ = child.wait();
        }
        match winner {
            Some(w) => {
                let _ = handle.join(); // engine children were killed; reap the thread
                Ok(w)
            }
            None => handle.join().expect("engine thread panicked"),
        }
    })
}

// ---------------------------------------------------------------------------
// absorption portfolio (sequential): plain probe, then absorbed
// ---------------------------------------------------------------------------
/// `engine_threads` is the effective `KM_THREADS` for the engine runs (the
/// ambient `cfg.threads`, or a reduced count when a racer reserved a core); the
/// plain probe and the absorbed adaptive run both honour it, matching Python
/// where both inherit the (possibly reduced) global `os.environ["KM_THREADS"]`.
pub fn race_absorbed_plain(
    cfg: &Config,
    ont: &Path,
    absorbed_path: &Path,
    engine_threads: &ThreadBudget,
) -> Result<EngineOut, OrchestrateError> {
    race_absorbed_plain_with_ieee(cfg, ont, absorbed_path, engine_threads, false)
}

pub fn race_absorbed_plain_with_ieee(
    cfg: &Config,
    ont: &Path,
    absorbed_path: &Path,
    engine_threads: &ThreadBudget,
    suppress_ieee_thresholds: bool,
) -> Result<EngineOut, OrchestrateError> {
    let skip_plain_probe = std::fs::metadata(absorbed_path).is_ok_and(|m| m.len() > 50_000_000);
    if !skip_plain_probe {
        if let Some(plain) =
            frontend_run::run_ofn_plain_with_ieee(cfg, ont, false, suppress_ieee_thresholds)
        {
            let threads = engine_threads.get().map(|t| t.to_string());
            let (engine_prog, engine_pre) = cfg.engine_cmd();
            let res = engine_run::run_engine_supervised(
                cfg,
                &engine_prog,
                &engine_pre,
                plain.path(),
                threads.as_deref(),
                Some(cfg.par_mem_gb),
                Some(cfg.absorb_probe_s),
                &[],
                false,
            )?;
            if res.code == 0 {
                return parse_out(&res);
            }
        }
    }
    // plain absent or did not finish fast: run the absorbed set with full budget
    let res = engine_run::run_engine_adaptive(cfg, absorbed_path, None, engine_threads.get())?;
    if res.code == 4 {
        return Err(OrchestrateError::OutOfFragment(
            "selected CB mechanism did not reach its complete fixpoint (an internal resource limit \
             was reached and the tableau did not answer either; `--time-limit` gives the rows \
             established so far)".into(),
        ));
    }
    if res.code != 0 {
        return Err(res.worker_error("engine"));
    }
    parse_out(&res)
}

// ---------------------------------------------------------------------------
// certified-elc portfolio (KM_ELC_PORTFOLIO): race adaptive CB vs certified elc
// ---------------------------------------------------------------------------
/// Available logical CPUs (the cpuset on Linux). Used only when `KM_THREADS` is
/// unset; the benchmark harness always sets it, so the racer reservations below
/// resolve to `cfg.threads` in practice.
fn avail_cpus() -> usize {
    std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(2)
}

/// Bound ordinary HT fan-out when every worker owns a very large normalized
/// clause set. On ORE10621 (283,229 clauses), eight workers are both faster
/// and substantially smaller than sixteen: 9.22 s / 1452 MiB versus
/// 9.50 s / 2471 MiB on the same Gold 6248 node. Smaller HT inputs retain all
/// available CPUs; an explicit `KM_HT_PAR` remains authoritative.
fn ordinary_ht_workers(clause_count: usize, available: usize) -> usize {
    const LARGE_HT_CLAUSE_SET: usize = 200_000;
    const LARGE_HT_WORKER_CAP: usize = 8;
    if clause_count >= LARGE_HT_CLAUSE_SET {
        available.min(LARGE_HT_WORKER_CAP).max(1)
    } else {
        available.max(1)
    }
}

/// Spawn the certified-elc racer (`KM_ELC_CERT`, default 2). Its (possibly
/// hundreds-of-MB) output goes straight to a temp file, never an undrained pipe.
/// Not registered in the LIVE engine set — it is killed directly, mirroring
/// `owl_classify` where `elc_race` is never added to `_LIVE_ENGINES`.
fn spawn_elc_cert(
    cfg: &Config,
    clauses_path: &Path,
    nice: bool,
) -> Option<(Child, super::tmpfile::TempPath)> {
    if engine_run::is_cancelled() {
        return None;
    }
    let out_path = super::tmpfile::TempPath::new(".elcrace.json");
    let cert = std::env::var("KM_ELC_CERT").unwrap_or_else(|_| "2".to_string());
    let (elc_prog, elc_pre) = cfg.elc_cmd();
    let mut cmd = engine_run::worker_command(&elc_prog, &elc_pre, (nice && cfg.tab_race_nice).then_some("19"), false);
    cfg.prepare_classification_worker(&mut cmd);
    cmd.env("KM_ELC_OUTPUT_BINARY", "1");
    cmd.stdin(File::open(clauses_path).ok()?)
        .stdout(File::create(out_path.path()).ok()?)
        .stderr(Stdio::null())
        .env("KM_ELC_CERT", &cert);
    if std::env::var_os("KM_EXPORT_MODEL_ACTIVE").is_some() {
        let mut model_out = out_path.path().as_os_str().to_os_string();
        model_out.push(".model");
        cmd.env("KM_WORKER_MODEL_OUT", model_out);
    }
    crate::mem::release_code_pages();
    let child = cmd.spawn().ok()?;
    Some((child, out_path))
}

/// Race `run_engine_adaptive` (a scoped thread) against an already-started
/// certified-elc process. Both sides only ever produce sound AND complete
/// answers (a failing certificate exits 3), so the first finisher wins and the
/// loser is killed. A PARTIAL certificate (elc exit 4) spawns a THIRD racer — a
/// query-restricted engine run under the elc RSS cap — so the partial progress
/// is not forfeited. Port of `_race_adaptive_vs_elc`.
fn run_elc_portfolio_cb(
    cfg: &Config,
    ont: &Path,
    clauses_path: &Path,
    engine_threads: &ThreadBudget,
    suppress_ieee_thresholds: bool,
) -> Result<EngineOut, OrchestrateError> {
    // The CB arm must run through the SAME absorbed-plain path `cb_stack` uses
    // (an 8s plain probe, then the absorbed set), NOT `run_engine_adaptive` on
    // the absorbed clauses directly. Measured: on onts where absorption makes the
    // clause set harder for CB (e.g. ore_ont_1082), the absorbed-only run is
    // 44s/8.7GB where the plain probe finishes in 2.9s/130MB — that mismatch, not
    // the elc process, is why the portfolio path lost speed/memory vs cb_stack.
    // Both paths are the same sound+complete engine on output-preserving clause
    // encodings, so the CB answer is unchanged.
    if cfg.absorb_portfolio && cfg.absorb_on {
        race_absorbed_plain_with_ieee(
            cfg,
            ont,
            clauses_path,
            engine_threads,
            suppress_ieee_thresholds,
        )
    } else {
        let res = engine_run::run_engine_adaptive(cfg, clauses_path, None, engine_threads.get())?;
        if res.code == 4 {
            return Err(OrchestrateError::OutOfFragment(
                "selected CB mechanism did not reach its complete fixpoint (an internal resource limit \
             was reached and the tableau did not answer either; `--time-limit` gives the rows \
             established so far)".into(),
            ));
        }
        if res.code != 0 {
            return Err(res.worker_error("engine"));
        }
        parse_out(&res)
    }
}

/// Memory-first certified-ELC portfolio. This is useful for large near-EL
/// inputs where starting unrestricted CB during certificate construction can
/// consume the process-tree budget before a small exact residue is known.
///
/// Every return path remains complete: an exit-0 ELC certificate is complete;
/// an exit-4 certificate is merged with exact CB answers for every unresolved
/// subject; and any refusal or worker failure starts the ordinary complete CB
/// stack. Unlike the racing schedule, this path needs no cancellation state.
fn sequential_elc_then_residue(
    cfg: &Config,
    ont: &Path,
    clauses_path: &Path,
    engine_threads: &ThreadBudget,
    suppress_ieee_thresholds: bool,
) -> Result<EngineOut, OrchestrateError> {
    let Some((mut elc, elc_out)) = spawn_elc_cert(cfg, clauses_path, false) else {
        return run_elc_portfolio_cb(
            cfg,
            ont,
            clauses_path,
            engine_threads,
            suppress_ieee_thresholds,
        );
    };
    let cap_bytes = (cfg.elc_port_mem_gb * (1u64 << 30) as f64) as u64;
    let status = loop {
        if let Some(status) = elc.try_wait()? {
            break status;
        }
        if engine_run::is_cancelled() {
            let _ = elc.kill();
            let _ = elc.wait();
            return Err(OrchestrateError::Worker {
                bin: "elc".into(),
                code: -9,
                stderr: "race won: cancelled".into(),
            });
        }
        if engine_run::read_rss(elc.id()).is_some_and(|rss| rss > cap_bytes) {
            let _ = elc.kill();
            break elc.wait()?;
        }
        std::thread::sleep(Duration::from_millis(50));
    };
    let rc = crate::orchestrate::engine_run::exit_status_code(&status);
    let trace = std::env::var_os("KM_ROUTE_TRACE").is_some();
    if trace {
        eprintln!(
            "KM_ROUTE_TRACE sequential_elc rc={rc} bytes={}",
            std::fs::metadata(elc_out.path()).map_or(0, |m| m.len())
        );
    }
    if rc == 0 {
        match super::parse_out_path(elc_out.path()) {
            Ok(answer) => return Ok(answer),
            Err(err) if trace => eprintln!("KM_ROUTE_TRACE sequential_elc parse_error={err}"),
            Err(_) => {}
        }
    } else if rc == 4 {
        match super::parse_out_path(elc_out.path()) {
            Ok(mut partial) => {
                let names = std::mem::take(&mut partial.unresolved);
                if trace {
                    eprintln!("KM_ROUTE_TRACE sequential_elc unresolved={}", names.len());
                }
                if names.is_empty() {
                    return Ok(partial);
                }
                let queries = names.join(",");
                let threads = engine_threads.get().map(|t| t.to_string());
                let (engine_prog, engine_pre) = cfg.engine_cmd();
                let residue = engine_run::run_engine_supervised(
                    cfg,
                    &engine_prog,
                    &engine_pre,
                    clauses_path,
                    threads.as_deref(),
                    Some(cfg.elc_port_mem_gb),
                    None,
                    &[("KM_QUERIES", queries.as_str())],
                    false,
                )?;
                if trace {
                    eprintln!(
                        "KM_ROUTE_TRACE sequential_elc residue_rc={} residue_bytes={}",
                        residue.code,
                        std::fs::metadata(residue.stdout.path()).map_or(0, |m| m.len())
                    );
                }
                if residue.code == 0 {
                    let exact = parse_out(&residue)?;
                    for (subject, supers) in exact.subsumptions {
                        partial.subsumptions.insert(subject, supers);
                    }
                    partial.inconsistent = partial.inconsistent || exact.inconsistent;
                    partial.dropped = partial.dropped.max(exact.dropped);
                    partial.worker_model_path = None;
                    partial.worker_model_payload = Some(Arc::new(
                        super::model_export::WorkerModelPayload::Declined(
                            "answered via hybrid partial-EL + query-restricted CB residue".into(),
                        ),
                    ));
                    return Ok(partial);
                }
            }
            Err(err) if trace => {
                eprintln!("KM_ROUTE_TRACE sequential_elc partial_parse_error={err}");
            }
            Err(_) => {}
        }
    }
    if trace {
        eprintln!("KM_ROUTE_TRACE sequential_elc falling_back=cb");
    }
    run_elc_portfolio_cb(
        cfg,
        ont,
        clauses_path,
        engine_threads,
        suppress_ieee_thresholds,
    )
}

#[allow(dead_code)]
pub fn race_adaptive_vs_elc(
    cfg: &Config,
    ont: &Path,
    clauses_path: &Path,
    engine_threads: ThreadBudget,
) -> Result<EngineOut, OrchestrateError> {
    race_adaptive_vs_elc_with_ieee(cfg, ont, clauses_path, engine_threads, false)
}

pub fn race_adaptive_vs_elc_with_ieee(
    cfg: &Config,
    ont: &Path,
    clauses_path: &Path,
    engine_threads: ThreadBudget,
    suppress_ieee_thresholds: bool,
) -> Result<EngineOut, OrchestrateError> {
    if std::env::var_os("KM_ELC_SEQUENTIAL").is_some() {
        return sequential_elc_then_residue(
            cfg,
            ont,
            clauses_path,
            &engine_threads,
            suppress_ieee_thresholds,
        );
    }
    let nice_elc = std::fs::metadata(ont).is_ok_and(|m| m.len() < 1_000_000);
    let (mut elc, elc_out) = match spawn_elc_cert(cfg, clauses_path, nice_elc) {
        Some(x) => x,
        // elc could not start: the engine answers alone.
        None => {
            return run_elc_portfolio_cb(
                cfg,
                ont,
                clauses_path,
                &engine_threads,
                suppress_ieee_thresholds,
            )
        }
    };
    let cap_bytes = (cfg.elc_port_mem_gb * (1u64 << 30) as f64) as u64;

    let read_tout = |p: &Path| super::parse_out_path(p).ok();

    // Completion event shared by the CB thread, the certified-elc process,
    // and the residue racer: the scheduler wakes when any of them finishes.
    let event = engine_run::ArmEvent::new();
    engine_run::notify_on_exit(elc.id(), event.clone());
    let cb_done = Arc::new(AtomicBool::new(false));
    let parent_synth = crate::frontend::synthetic::current();
    let result: Result<EngineOut, OrchestrateError> = thread::scope(|s| {
        let cd = cb_done.clone();
        let cb_event = event.clone();
        let cb_budget = engine_threads.clone();
        let cb_synth = parent_synth.clone();
        let cb = s.spawn(move || {
            let _synth = crate::frontend::synthetic::enter_exact(cb_synth);
            let r = run_elc_portfolio_cb(
                cfg,
                ont,
                clauses_path,
                &cb_budget,
                suppress_ieee_thresholds,
            );
            cd.store(true, Ordering::SeqCst);
            cb_event.notify();
            r
        });

        // the lazily-spawned residue racer (elc exit 4): run_engine with KM_QUERIES
        let mut tgt: Option<
            thread::ScopedJoinHandle<Result<engine_run::EngineResult, OrchestrateError>>,
        > = None;
        let mut partial: Option<EngineOut> = None;
        let mut elc_lost = false;
        let mut winner: Option<EngineOut> = None;

        let mut interval = Duration::from_millis(1);
        loop {
            let seen = event.epoch();
            // --- poll the certified-elc process ---
            if !elc_lost {
                if let Ok(Some(st)) = elc.try_wait() {
                    let rc = crate::orchestrate::engine_run::exit_status_code(&st);
                    if rc == 0 {
                        winner = read_tout(elc_out.path());
                        elc_lost = true;
                        if winner.is_some() {
                            // certified full answer wins: kill the CB engine.
                            engine_run::cancel_and_kill_engines();
                            break;
                        }
                        // unparseable (never happens on a real exit-0): let CB answer.
                    } else if rc == 4 && partial.is_none() {
                        if let Some(mut p) = read_tout(elc_out.path()) {
                            let names = std::mem::take(&mut p.unresolved);
                            partial = Some(p);
                            if names.is_empty() {
                                engine_run::cancel_and_kill_engines();
                                winner = partial.take();
                                break;
                            }
                            let q = names.join(",");
                            let residue_event = event.clone();
                            let residue_budget = engine_threads.clone();
                            let residue_synth = parent_synth.clone();
                            tgt = Some(s.spawn(move || {
                                let _synth = crate::frontend::synthetic::enter_exact(residue_synth);
                                // Python inherits the (possibly reserved) global
                                // KM_THREADS; we pass it explicitly for the same effect.
                                let ts = residue_budget.get().map(|t| t.to_string());
                                let (engine_prog, engine_pre) = cfg.engine_cmd();
                                let r = engine_run::run_engine_supervised(
                                    cfg,
                                    &engine_prog,
                                    &engine_pre,
                                    clauses_path,
                                    ts.as_deref(),
                                    Some(cfg.elc_port_mem_gb),
                                    None,
                                    &[("KM_QUERIES", q.as_str())],
                                    false,
                                );
                                residue_event.notify();
                                r
                            }));
                        }
                        elc_lost = true; // elc itself is done; the racers continue
                    } else if rc != 4 {
                        elc_lost = true; // exit 3 / crash: the engine must answer
                    }
                }
            }

            // --- the residue racer finished? ---
            if let Some(h) = tgt.as_ref() {
                if h.is_finished() {
                    // take() drops the handle from `tgt`; on any failure the loop
                    // simply continues and the full CB engine remains (Python sets
                    // `tgt_thread = None`).
                    let handle = tgt.take().unwrap();
                    if let Ok(res) = handle.join().expect("residue racer panicked") {
                        if res.code == 0 {
                            engine_run::cancel_and_kill_engines();
                            let eng = parse_out(&res)?;
                            let mut p = partial.take().unwrap_or_default();
                            for (k, v) in eng.subsumptions {
                                p.subsumptions.insert(k, v); // dict.update: eng overwrites
                            }
                            p.inconsistent = p.inconsistent || eng.inconsistent;
                            // The residue engine read the whole clause set; a
                            // clause it dropped is dropped from the merged
                            // answer too (s29_probes/v4 published DROPPED 0).
                            p.dropped = p.dropped.max(eng.dropped);
                            p.worker_model_path = None;
                            p.worker_model_payload = Some(Arc::new(
                                super::model_export::WorkerModelPayload::Declined(
                                    "answered via hybrid partial-EL + query-restricted CB residue"
                                        .into(),
                                ),
                            ));
                            winner = Some(p);
                            break;
                        }
                    }
                }
            }

            // --- the full CB engine finished (or an outer race cancelled CB)? ---
            if cb_done.load(Ordering::SeqCst) || engine_run::is_cancelled() {
                break;
            }

            // --- watchdog the still-running certified-elc RSS ---
            if !elc_lost {
                if let Some(rss) = engine_run::read_rss(elc.id()) {
                    if rss > cap_bytes {
                        let _ = elc.kill();
                    }
                }
            }
            event.wait_past(seen, interval);
            interval = (interval * 2).min(Duration::from_millis(100));
        }

        // a racer (elc/residue) won: kill the elc process + reap; engines already
        // cancelled. The scope auto-joins the CB (and any residue) thread, whose
        // children were SIGKILLed by `cancel_and_kill_engines`.
        if let Some(w) = winner {
            let _ = elc.kill();
            let _ = elc.wait();
            let _ = cb.join();
            return Ok(w);
        }

        // the full engine answered: stop the certified elc + any residue racer.
        let _ = elc.kill();
        let _ = elc.wait();
        engine_run::cancel_and_kill_engines();
        cb.join().expect("engine thread panicked")
    });
    result
}

/// Effective engine thread count for the elc portfolio: reserve a core ONLY when
/// `KM_THREADS` is unset (the harness always sets it, so in practice the engine
/// keeps `cfg.threads`). Mirrors `classify`'s `if "KM_THREADS" not in os.environ`.
pub fn elc_portfolio_threads(cfg: &Config) -> Option<usize> {
    cfg.threads
        .or_else(|| Some(avail_cpus().saturating_sub(1).max(1)))
}

// ---------------------------------------------------------------------------
// KM_HT hypertableau race (KM_HT_RACE)
// ---------------------------------------------------------------------------
/// HT is SOUND on this fragment; route iff the cb_to_ht encoding is faithful
/// (nothing fenced/dropped) and there are no inverse roles and no nominals.
/// Number restrictions (ALCQ) ARE allowed. Port of `_ht_routable`.
/// Clauses and fenced constructs the HT conversion could not represent
/// exactly, when `KM_HT_FORCE` (the `ht_general` measurement bundle) ran the
/// worker on an input outside every HT publication gate. The worker's answer
/// then omits them, so they are published as dropped, which a forced route
/// turns into a refusal (`orchestrate::classify_with_evidence_mode`). Zero
/// whenever a gate admitted the input, so no other HT path changes.
fn forced_ht_bypass_drops(tin: &cb_to_ht::TInput) -> usize {
    if std::env::var_os("KM_HT_FORCE").is_some() && !ht_routable(tin) {
        tin.dropped + tin.fenced.len()
    } else {
        0
    }
}

fn ht_routable(tin: &cb_to_ht::TInput) -> bool {
    if !tin.fenced.is_empty() || tin.dropped != 0 {
        return false;
    }
    if !tin.nominals.is_empty() || tin.inverse {
        return false;
    }
    true
}

/// Whether the clause and role input alone decides this revision. The retained
/// bridge, HT and quasi-order inputs do not carry the individuals, so a clash
/// that needs an assertion (`owl:Nothing(a)`) would be lost and the session
/// would answer "consistent". With assertions the session classifies anew.
fn retained_input_is_complete(frontend: &crate::frontend::FrontendResult) -> bool {
    frontend.nominal_abox.is_empty() && frontend.profile.source.abox_axioms == 0
}

/// Build the exact typed input used by the ordinary production HT fragment for
/// a retained source-level session.  This deliberately exposes only the
/// fragment for which [`ht_routable`] itself is the complete publication gate;
/// nominal, inverse, rules, and specialist-certificate routes must use their
/// dedicated adapters rather than silently bypassing those certificates.
pub(crate) fn prepare_incremental_ht(
    frontend: &crate::frontend::FrontendResult,
) -> Option<cb_to_ht::TInput> {
    if !frontend.rules.is_empty() {
        return None;
    }
    let named = frontend.named.iter().cloned().collect();
    let mut tin = cb_to_ht::convert(
        &frontend.clauses,
        Some(frontend.rbox.as_slice()),
        &named,
        &frontend.cardinalities,
        &frontend.definers,
        &frontend.source_axioms,
        std::env::var_os("KM_NO_HT_CARD").is_none(),
        &[],
        false,
    );
    cb_to_ht::attach_data_roles(&mut tin, &frontend.data_roles);
    // `ht_general` deliberately consumes the legacy clause-only view. Its
    // compact-nominal automatic leaf keeps singleton and ground ABox meaning
    // in those clauses and does not install the typed ABox a second time. The
    // ordinary `ht_routable` predicate rejects every nominal, so without this
    // route-specific gate the source session silently degraded every such
    // revision to ExactBatch. Retained HT can carry those nominal ids, but we
    // still require complete conversion and reject every other forced-route
    // escape hatch that is not represented by its typed state.
    let general_clause_only = frontend.route == "ht_general"
        && std::env::var("KM_HT_ONLY").ok().as_deref() == Some("general")
        && tin.dropped == 0
        && tin.fenced.is_empty()
        && !tin.inverse
        && tin.native_abox.is_empty()
        && tin.card_defs.is_empty();
    (general_clause_only || (retained_input_is_complete(frontend) && ht_routable(&tin)))
        .then_some(tin)
}

/// Build the typed input used by the production first-class-cardinality arm.
///
/// This is deliberately separate from [`prepare_incremental_ht`]: inverse
/// roles and native individuals are admissible here only after the same
/// normalized number-role and ABox certificates used by the batch worker have
/// succeeded.  The retained classifier repeats its input-level checks before
/// constructing any probe state.
pub(crate) fn prepare_incremental_card(
    frontend: &crate::frontend::FrontendResult,
) -> Option<cb_to_ht::TInput> {
    if !frontend.rules.is_empty() {
        return None;
    }
    let view = native_nominal_bridge_clauses(
        &frontend.clauses,
        &frontend.nominal_abox,
        &frontend.definers,
        std::env::var_os("KM_NOMINALS").is_some(),
        false,
    );
    let named = frontend.named.iter().cloned().collect();
    let mut tin = cb_to_ht::convert(
        &view,
        Some(frontend.rbox.as_slice()),
        &named,
        &frontend.cardinalities,
        &frontend.definers,
        &frontend.source_axioms,
        std::env::var_os("KM_NO_HT_CARD").is_none(),
        &[],
        false,
    );
    cb_to_ht::attach_data_roles(&mut tin, &frontend.data_roles);
    let allow_same = std::env::var_os("KM_HT_CERT_NO_BLOCKING").is_some()
        || std::env::var_os("KM_HT_GLOBAL_NATIVE_ABOX").is_some();
    if !cb_to_ht::install_nominal_abox_with_same(&mut tin, &frontend.nominal_abox, allow_same) {
        return None;
    }
    let card_recog = std::env::var_os("KM_NO_HT_CARD_RECOG").is_none();
    card_candidate_from(
        &tin,
        std::env::var_os("KM_NO_HT_CARD").is_none(),
        card_recog,
        has_datatype(&frontend.clauses),
    )
    .then_some(tin)
}

/// Build the typed input used by the complete-answer-or-defer SHOIQ
/// no-nominal-introduction specialist. The candidate predicate is shared with
/// the batch worker; retained models are additionally rechecked after every
/// resume by the HT core.
pub(crate) fn prepare_incremental_nominal_ni(
    frontend: &crate::frontend::FrontendResult,
) -> Option<cb_to_ht::TInput> {
    if !frontend.rules.is_empty() || std::env::var_os("KM_HT_CERT_NO_BLOCKING").is_none() {
        return None;
    }
    let certified_tbox_only = std::env::var_os("KM_HT_CERT_TBOX_ONLY").is_some();
    let view = native_nominal_bridge_clauses(
        &frontend.clauses,
        &frontend.nominal_abox,
        &frontend.definers,
        true,
        false,
    );
    let named = frontend.named.iter().cloned().collect();
    let mut tin = cb_to_ht::convert(
        &view,
        (!certified_tbox_only).then_some(frontend.rbox.as_slice()),
        &named,
        &frontend.cardinalities,
        &frontend.definers,
        &frontend.source_axioms,
        std::env::var_os("KM_NO_HT_CARD").is_none(),
        &[],
        false,
    );
    cb_to_ht::attach_data_roles(&mut tin, &frontend.data_roles);
    if !certified_tbox_only
        && !cb_to_ht::install_nominal_abox_with_same(&mut tin, &frontend.nominal_abox, true)
    {
        return None;
    }
    no_blocking_shoiq_candidate_from(
        &tin,
        certified_tbox_only,
        &frontend.clauses,
        std::env::var_os("KM_NO_HT_SHOQ").is_none(),
    )
    .then_some(tin)
}

/// Exact typed source for the production quasi-order certify-or-defer arm.
/// The retained adapter invokes the same QO implementation and treats `None`
/// as a transactional defer. Specialist cardinality and nominal publication
/// remain outside this gate because they require additional certificates.
pub(crate) fn prepare_incremental_qo(
    frontend: &crate::frontend::FrontendResult,
) -> Option<cb_to_ht::TInput> {
    if !frontend.rules.is_empty() || !retained_input_is_complete(frontend) {
        return None;
    }
    let named = frontend.named.iter().cloned().collect();
    let mut tin = cb_to_ht::convert(
        &frontend.clauses,
        Some(frontend.rbox.as_slice()),
        &named,
        &frontend.cardinalities,
        &frontend.definers,
        &frontend.source_axioms,
        std::env::var_os("KM_NO_HT_CARD").is_none(),
        &[],
        false,
    );
    cb_to_ht::attach_data_roles(&mut tin, &frontend.data_roles);
    (tin.dropped == 0
        && tin.fenced.is_empty()
        && tin.nominals.is_empty()
        && tin.native_abox.is_empty()
        && tin.card_defs.is_empty()
        && has_inverse_bridge(&frontend.clauses))
    .then_some(tin)
}

/// Build the exact typed input for a retained Konclude-derived bridge session.
/// The bridge itself repeats its stronger complete-answer-or-defer checks when
/// the adapter is initialized and after every transaction.
pub(crate) fn prepare_incremental_bridge(
    frontend: &crate::frontend::FrontendResult,
) -> Option<cb_to_ht::TInput> {
    if !frontend.rules.is_empty() || !retained_input_is_complete(frontend) {
        return None;
    }
    let named = frontend.named.iter().cloned().collect();
    let mut tin = cb_to_ht::convert(
        &frontend.clauses,
        Some(frontend.rbox.as_slice()),
        &named,
        &frontend.cardinalities,
        &frontend.definers,
        &frontend.source_axioms,
        std::env::var_os("KM_NO_HT_CARD").is_none(),
        &[],
        false,
    );
    cb_to_ht::attach_data_roles(&mut tin, &frontend.data_roles);
    tin.source_axioms_complete =
        frontend.source_axioms_complete || !tin.source_axioms.is_empty();
    let trigger_bridge = std::env::var_os("KM_TRIGGER_ABSORB").is_some();
    let source_tbox = trigger_bridge
        && tin.has_complete_source_axioms()
        && std::env::var_os("KM_NO_SOURCE_TBOX").is_none();
    bridge_candidate_from(
        &tin,
        std::env::var_os("KM_HT_BRIDGE").is_some() || trigger_bridge,
        source_tbox,
    )
    .then_some(tin)
}

/// Fences that belong to the legacy fast tableau rather than the Konclude
/// completion bridge. The bridge has native inverse-role and cardinality
/// processing, so their combination is not a coverage loss there. Complex
/// domains/ranges are also exact when the bridge builds Konclude's native
/// terminology from `source_axioms`; they remain fenced on the reconstructed
/// clause path, where the complex source expression is no longer available.
fn bridge_fences_supported(tin: &cb_to_ht::TInput, source_tbox: bool) -> bool {
    tin.fenced.iter().all(|fence| {
        matches!(
            fence.reason.as_str(),
            "inverse+number(SHIQ)" | "inverse-functional" | "irreflexivity"
        ) || (fence.reason == "role-constraint"
            && fence.detail == "AsymmetricObjectProperty"
            && tin.clauses.iter().any(|clause| matches!(
                (clause.body.as_slice(), clause.head.as_slice()),
                ([cb_to_ht::HAtom::Role { r, s, t }, cb_to_ht::HAtom::Role { r: r2, s: s2, t: t2 }], [])
                    if r == r2 && s != t && s == t2 && t == s2
            ))) || (!crate::routing::ground_rule_zero_rules_mode()
            && fence.reason == "role-constraint"
            && fence.detail == "DisjointObjectProperties"
            && tin.clauses.iter().any(|clause| matches!(
                (clause.body.as_slice(), clause.head.as_slice()),
                ([cb_to_ht::HAtom::Role { r, s, t }, cb_to_ht::HAtom::Role { r: r2, s: s2, t: t2 }], [])
                    if r != r2 && s != t && s == s2 && t == t2
            ))) || (fence.reason == "reflexivity" && tin.roles.iter().position(|r| r == &fence.detail).is_some_and(|role| {
            tin.clauses.iter().any(|clause| match (clause.body.as_slice(), clause.head.as_slice()) {
                ([], [cb_to_ht::HAtom::Role { r, s, t }]) => *r == role && s == t,
                (
                    [],
                    [
                        cb_to_ht::HAtom::Concept {
                            neg: false,
                            c,
                            t: s2,
                        },
                        cb_to_ht::HAtom::Role { r, s, t },
                    ],
                )
                | (
                    [],
                    [
                        cb_to_ht::HAtom::Role { r, s, t },
                        cb_to_ht::HAtom::Concept {
                            neg: false,
                            c,
                            t: s2,
                        },
                    ],
                ) => {
                    !crate::routing::ground_rule_zero_rules_mode()
                        && (tin.fenced.iter().filter(|f| f.reason == "reflexivity").count() <= 4
                            || !tin.transitive.contains(&role))
                        && *r == role
                        && s == t
                        && s == s2
                        && tin
                            .concepts
                            .get(*c)
                            .is_some_and(|name| name == crate::frontend::sorts::DATA_SORT)
                }
                _ => false,
            })
        })) || (source_tbox && matches!(fence.reason.as_str(), "complex-domain" | "complex-range"))
            || (source_tbox
                && tin.nominal_abox.complete
                && fence.reason == "nominal+inverse(SHOI/SHOIQ)")
    })
}

/// A named specialist route must never degrade into the unrestricted legacy
/// HT racer when its structural/certificate candidate is absent. The general,
/// QO, SHOQ, and first-class-cardinality racers are useful as explicit
/// measurement arms, but corpus counterexamples show that each can return an
/// incomplete taxonomy. They therefore cannot masquerade as policy-safe
/// procedures. The Konclude completion bridge is different: its read-off path
/// either returns a complete answer or explicitly defers to CB.
///
/// `certified` is the production portfolio's mode (`PRODUCTION_ALL`,
/// `KM_MECHANISM=portfolio`). There the HT arm runs INSIDE `race_cb_vs_ht` in
/// fallback mode, where CB is authoritative: an HT arm's answer is taken ONLY
/// when the certified CB engine errors or runs past its budget. Under that
/// CB-preference the first-class cardinality arm is monotone-safe — it can only
/// ever replace a CB timeout, and the number rules are sound (they never assert
/// a subsumption CB would not), so admitting it recovers the SHQ/SHOQ number
/// onts (ore_ont_7499 / 9540, both previously 240 s timeouts) without a
/// MATCH-to-DIFF risk. This is the additive production cardinality behaviour the
/// pre-fence default already validated (job 48067625: 573 gold-MATCH). It is a
/// distinct question from policy-LEAF eligibility (`sriq_policy_eligible`, which
/// still excludes `HtCard`): the fence keeps the ISOLATED `ht_card` specialist —
/// where CB never runs — out of the learned tree, and this admittance only adds
/// the CB-guarded fallback arm. An inverse+nominal ontology becomes a card
/// candidate only when BOTH the source profile and the normalized HT input
/// certify that every number-role component is disjoint from inverse and
/// non-simple roles. Inputs such as ore_ont_10702 fail closed; recognition alone
/// does not expose their incomplete isolated-card result. SHOQ and QO stay
/// bridge-only under certified (their incomplete onts, e.g. 10702/15098, could
/// otherwise surface a wrong taxonomy on a CB timeout).
fn specialist_route_allows(
    requested: Option<&str>,
    qo_candidate: bool,
    shoq_candidate: bool,
    card_candidate: bool,
    bridge_candidate: bool,
) -> bool {
    match requested {
        None => true,
        Some("general") => true,
        Some("certified") => bridge_candidate || card_candidate,
        Some("qo") => qo_candidate,
        Some("shoq") => shoq_candidate,
        Some("no_blocking_shoiq") => shoq_candidate,
        Some("card") => card_candidate,
        Some("bridge") => bridge_candidate,
        // Composite single-worker mechanisms. The common structural gate below
        // still requires at least one faithful candidate before spawning.
        Some("features") | Some("full") => true,
        Some(_) => false,
    }
}

/// An explicit `general` worker must preserve the legacy clause-only input.
/// Specialist candidates may otherwise inject native ABox state and worker
/// flags merely because the ontology happens to satisfy their feature gate.
fn general_only_route(requested: Option<&str>) -> bool {
    requested == Some("general")
}

fn should_install_native_abox(
    certified_tbox_only: bool,
    general_only: bool,
    global_native_abox: bool,
) -> bool {
    !certified_tbox_only && (!general_only || global_native_abox)
}

/// Gate for `KM_HT_BRIDGE_ONLY`: the worker must produce NO answer when the
/// bridge arm declines (the legacy tableau is not a validated fallback) — but
/// ONLY when the bridge is genuinely the sole arm this worker carries. Under the
/// certified production portfolio a worker may carry BOTH a bridge and a card
/// arm; forcing bridge-only there would suppress the card fallback the bridge
/// defer should hand off to, so require the other candidates absent.
fn bridge_only_worker(
    requested: Option<&str>,
    bridge_candidate: bool,
    ht_routable: bool,
    qo_candidate: bool,
    shoq_candidate: bool,
    card_candidate: bool,
) -> bool {
    if !bridge_candidate {
        return false;
    }
    let no_other_arm = !qo_candidate && !shoq_candidate && !card_candidate;
    requested == Some("bridge")
        || (requested == Some("certified") && no_other_arm)
        || (!ht_routable && no_other_arm)
}

/// Whether this worker is the exact native-nominal bridge and has no legacy
/// HT arm that can answer after the bridge defers. The metadata still faces
/// the bridge's independent name/id/coverage validation before any result can
/// be published; this predicate controls scheduling only.
fn typed_nominal_bridge_exclusive(tin: &cb_to_ht::TInput, bridge_exclusive: bool) -> bool {
    bridge_exclusive
        && tin.nominal_abox.complete
        && tin.nominal_abox.unsupported.is_empty()
        && !tin.nominal_abox.individuals.is_empty()
}

/// Fences the first-class cardinality arm can carry without losing an axiom.
/// An empty fence list is the ideal, but `rbox.rs` also records a row for role
/// constraints the FIRST-CLASS RBox channel cannot express while the frontend
/// still clausifies them exactly (irreflexivity, reflexivity, a complex
/// domain/range on a named role — see `cb_to_ht::is_clause_retained_fence`).
/// Those markers mean "not in the RBox side channel", not "dropped", so the Ht
/// still consumes the full semantics from the clause set and the arm stays
/// complete. Every other fence reason still keeps the ont off this route.
fn card_fences_supported(tin: &cb_to_ht::TInput) -> bool {
    tin.fenced
        .iter()
        .all(|fence| cb_to_ht::is_clause_retained_fence(&fence.reason))
}

/// The first-class number route (`KM_HT_CARD`): a faithful,
/// datatype/inverse/nominal-safe TInput carrying first-class `≥n`/`≤n`
/// restrictions (`card_defs`). Extracted so the exact gate the production
/// portfolio uses can be exercised on a reduced cardinality probe. `card_recog`
/// (propagation-based `≤n` recognition, default on) admits inverse only together
/// with the normalized role-separation certificate; datatype onts are always
/// excluded (no concrete-domain oracle in the fast Ht). Thus an arbitrary
/// inverse+nominal input cannot become a candidate merely by carrying card data.
fn card_candidate_from(
    tin: &cb_to_ht::TInput,
    ht_card: bool,
    card_recog: bool,
    has_datatype: bool,
) -> bool {
    ht_card
        && !tin.card_defs.is_empty()
        && tin.dropped == 0
        && card_fences_supported(tin)
        && (!tin.inverse || (card_recog && tin.inverse_cardinality_role_separable))
        && (tin.nominals.is_empty() || tin.native_abox.complete)
        && native_abox_role_automata_separable(tin)
        && !has_datatype
}

/// Exact outer gate for the native completion bridge.  The bridge repeats a
/// stronger, input-level certificate check before it may return an answer.
fn bridge_candidate_from(tin: &cb_to_ht::TInput, bridge_enabled: bool, source_tbox: bool) -> bool {
    bridge_enabled
        && tin.dropped == 0
        && bridge_fences_supported(tin, source_tbox)
        && (tin.nominals.is_empty() || tin.nominal_abox.complete)
}

/// Independent normalized-side fence for native role assertions.
/// The Ht consumes ordinary subrole/inverse role clauses exactly, but raw
/// chain/transitivity axioms are represented as side data whose default use is
/// universal propagation, not materializing every named-individual edge. A
/// negative assertion is therefore admitted only when its entire role-clause
/// component is disjoint from all chain/transitive roles; a positive assertion
/// must be disjoint from every proper chain component. This repeats the source
/// proof after name resolution and cb_to_ht conversion.
fn native_abox_role_automata_separable(tin: &cb_to_ht::TInput) -> bool {
    use std::collections::HashSet;

    if tin.native_abox.negative_role_assertions.is_empty()
        && tin.native_abox.role_assertions.is_empty()
    {
        return true;
    }
    let mut adjacency: Vec<HashSet<usize>> = vec![HashSet::new(); tin.roles.len()];
    let mut connect = |roles: &[usize]| {
        for &left in roles {
            for &right in roles {
                if left < adjacency.len() && right < adjacency.len() && left != right {
                    adjacency[left].insert(right);
                }
            }
        }
    };
    for clause in &tin.clauses {
        let mut roles: Vec<usize> = clause
            .body
            .iter()
            .chain(clause.head.iter())
            .filter_map(|atom| match atom {
                cb_to_ht::HAtom::Role { r, .. } => Some(*r),
                _ => None,
            })
            .collect();
        roles.sort_unstable();
        roles.dedup();
        connect(&roles);
    }
    let mut non_simple = HashSet::new();
    let mut proper_chain_roles = HashSet::new();
    for &(left, right, target) in &tin.chains {
        connect(&[left, right, target]);
        non_simple.extend([left, right, target]);
        if !(left == right && right == target && tin.transitive.contains(&left)) {
            proper_chain_roles.extend([left, right, target]);
        }
    }
    non_simple.extend(tin.transitive.iter().copied());

    let mut seen = HashSet::new();
    let mut pending: Vec<usize> = tin
        .native_abox
        .negative_role_assertions
        .iter()
        .map(|&(role, _, _)| role)
        .collect();
    while let Some(role) = pending.pop() {
        if role >= adjacency.len() {
            return false;
        }
        if !seen.insert(role) {
            continue;
        }
        if non_simple.contains(&role) {
            return false;
        }
        pending.extend(adjacency[role].iter().copied());
    }

    let mut seen_positive = HashSet::new();
    let mut pending_positive: Vec<usize> = tin
        .native_abox
        .role_assertions
        .iter()
        .map(|&(role, _, _)| role)
        .collect();
    while let Some(role) = pending_positive.pop() {
        if role >= adjacency.len() {
            return false;
        }
        if !seen_positive.insert(role) {
            continue;
        }
        if proper_chain_roles.contains(&role) {
            return false;
        }
        pending_positive.extend(adjacency[role].iter().copied());
    }
    true
}

/// Does the clause set contain an inverse/symmetric BRIDGE clause
/// (`R(a,b) → R'(b,a)`: a single role head whose args are swapped relative to a
/// body role atom)? This is the structural signal the QO hybrid targets; it is
/// independent of cb_to_ht's `inverse` flag (which only fires for the
/// pairwise-inverse encoding, not bridge clauses).
fn has_inverse_bridge(cl: &[crate::json_io::JClause]) -> bool {
    use crate::json_io::{JAtom, JTerm};
    let var = |t: &JTerm| -> Option<String> {
        if let JTerm::Var { name } = t {
            Some(name.clone())
        } else {
            None
        }
    };
    cl.iter().any(|c| {
        if c.head.len() != 1 {
            return false;
        }
        if let JAtom::Role {
            source: hs,
            target: ht,
            ..
        } = &c.head[0]
        {
            let (hs, ht) = match (var(hs), var(ht)) {
                (Some(a), Some(b)) => (a, b),
                _ => return false,
            };
            c.body.iter().any(|a| match a {
                JAtom::Role { source, target, .. } => {
                    var(source).as_deref() == Some(ht.as_str())
                        && var(target).as_deref() == Some(hs.as_str())
                }
                _ => false,
            })
        } else {
            false
        }
    })
}

/// Does the clause set encode datatype values? The frontend represents a literal
/// value as an opaque `__dt__val__<lit>` concept (pairwise-disjoint), with no
/// concrete-domain oracle in the fast Ht — forcing such an ontology to the Ht
/// yields spurious unsat (cf ore_ont_10621). Datatype onts must stay on the CB
/// engine, which owns the oracle.
fn has_datatype(cl: &[crate::json_io::JClause]) -> bool {
    use crate::json_io::JAtom;
    cl.iter().any(|c| {
        c.body
            .iter()
            .chain(c.head.iter())
            .any(|a| matches!(a, JAtom::Concept { concept, .. } if concept.contains("__dt__val__")))
    })
}

/// Verify that an `inverse-functional` RBox fence is duplicated exactly by the
/// converted equality clause `R(x,z) ∧ R(y,z) -> x = y`.
fn inverse_functional_clause_retained(tin: &cb_to_ht::TInput, role_name: &str) -> bool {
    let Some(role) = tin.roles.iter().position(|name| name == role_name) else {
        return false;
    };
    tin.clauses.iter().any(|clause| {
        clause.head.iter().any(|head| {
            let cb_to_ht::HAtom::Eq { s: left, t: right } = head else {
                return false;
            };
            clause.body.iter().any(|first| {
                let cb_to_ht::HAtom::Role {
                    r: first_role,
                    s: first_source,
                    t: first_target,
                } = first
                else {
                    return false;
                };
                *first_role == role
                    && *first_source == *left
                    && clause.body.iter().any(|second| {
                        matches!(
                            second,
                            cb_to_ht::HAtom::Role { r, s, t }
                                if *r == role && *s == *right && *t == *first_target
                        )
                    })
            })
        })
    })
}

fn no_blocking_shoiq_candidate_from(
    tin: &cb_to_ht::TInput,
    certified_tbox_only: bool,
    clauses: &[JClause],
    ht_shoq: bool,
) -> bool {
    ht_shoq
        && tin.dropped == 0
        && !tin.nominals.is_empty()
        && (tin.native_abox.complete || certified_tbox_only)
        && (tin.inverse || has_inverse_bridge(clauses))
        && tin.number
        && !has_datatype(clauses)
        && tin.fenced.iter().all(|fence| {
            matches!(
                fence.reason.as_str(),
                "inverse+number(SHIQ)" | "nominal+inverse(SHOI/SHOIQ)"
            ) || (fence.reason == "inverse-functional"
                && inverse_functional_clause_retained(tin, &fence.detail))
        })
}

/// True only for a ground/singleton clause represented independently by the
/// complete typed ABox. This is an exact pattern filter, not a generic
/// individual-term projection: unknown shapes remain for conversion to reject.
/// Exact lookup tables over one native ABox payload and its definers, built
/// once per projection. Each lookup answers precisely what the original
/// linear scan answered (`find` returns the first entry with a name, so the
/// index keeps the first one), but in O(1) per clause instead of
/// O(individuals + assertions + definers): on assertion-heavy inputs such as
/// ORE 1886 the per-clause scans dominated the whole supervisor.
struct NativeNominalIndex<'a> {
    individuals: crate::fxhash::FxHashMap<&'a str, &'a crate::json_io::NominalIndividualMeta>,
    /// marker -> (number of definers with that marker, first such definer)
    definers: crate::fxhash::FxHashMap<&'a str, (usize, &'a crate::json_io::DefinerMeta)>,
    roles: crate::fxhash::FxHashSet<(&'a str, &'a str, &'a str)>,
    negative_roles: crate::fxhash::FxHashSet<(&'a str, &'a str, &'a str)>,
    /// Both orientations of every pair.
    same: crate::fxhash::FxHashSet<(&'a str, &'a str)>,
    different: crate::fxhash::FxHashSet<(&'a str, &'a str)>,
}

impl<'a> NativeNominalIndex<'a> {
    fn new(
        nominal_abox: &'a crate::json_io::NominalAboxMeta,
        definers: &'a [crate::json_io::DefinerMeta],
    ) -> Self {
        let mut individuals = crate::fxhash::FxHashMap::default();
        for entry in &nominal_abox.individuals {
            individuals.entry(entry.individual.as_str()).or_insert(entry);
        }
        let mut by_marker: crate::fxhash::FxHashMap<&str, (usize, &crate::json_io::DefinerMeta)> =
            crate::fxhash::FxHashMap::default();
        for definer in definers {
            by_marker.entry(definer.marker.as_str()).or_insert((0, definer)).0 += 1;
        }
        let roles = |assertions: &'a [crate::json_io::NominalRoleAssertionMeta]| {
            assertions
                .iter()
                .map(|a| (a.role.as_str(), a.source.as_str(), a.target.as_str()))
                .collect()
        };
        let pairs = |pairs: &'a [(String, String)]| {
            pairs
                .iter()
                .flat_map(|(a, b)| [(a.as_str(), b.as_str()), (b.as_str(), a.as_str())])
                .collect()
        };
        Self {
            individuals,
            definers: by_marker,
            roles: roles(&nominal_abox.role_assertions),
            negative_roles: roles(&nominal_abox.negative_role_assertions),
            same: pairs(&nominal_abox.same),
            different: pairs(&nominal_abox.different),
        }
    }
}

fn native_nominal_clause_represented(clause: &JClause, index: &NativeNominalIndex<'_>) -> bool {
    use crate::frontend::syntax::Concept;
    use crate::json_io::DefinerKind;
    use crate::json_io::{JAtom, JTerm};

    let entry = |individual: &str| index.individuals.get(individual).copied();
    let proxy_maps_to = |proxy: &str, individual: &str| {
        entry(individual).is_some_and(|entry| entry.proxies.iter().any(|name| name == proxy))
    };
    let exact_top_definer = |marker: &str| {
        index.definers.get(marker).is_some_and(|&(count, definer)| {
            count == 1
                && definer.kind == DefinerKind::Top
                && definer.operands.is_empty()
                && definer.role.is_none()
                && definer.n.is_none()
        })
    };
    let role_matches = |assertions: &crate::fxhash::FxHashSet<(&str, &str, &str)>,
                        role: &str,
                        source: &str,
                        target: &str| { assertions.contains(&(role, source, target)) };
    let assertion_marker_maps_to = |marker: &str, individual: &str| {
        entry(individual).is_some_and(|entry| {
            entry
                .assertion_markers
                .iter()
                .enumerate()
                .any(|(index, name)| {
                    name == marker
                        && entry
                            .assertions
                            .get(index)
                            .is_some_and(|assertion| match assertion {
                                Concept::Top => exact_top_definer(marker),
                                Concept::Name(name) => name == marker,
                                _ => true,
                            })
                })
        })
    };

    match (clause.body.as_slice(), clause.head.as_slice()) {
        // Source ClassAssertion marker, or DL7 `top -> proxy(individual)`.
        (
            [],
            [JAtom::Concept {
                concept,
                term: JTerm::Ind { name },
            }],
        ) => {
            proxy_maps_to(concept, name)
                || (matches!(concept.as_str(), "owl:Thing" | "Thing") && entry(name).is_some())
                || entry(name).is_some_and(|entry| {
                    entry
                        .assertions
                        .iter()
                        .any(|assertion| assertion == &Concept::Name(concept.clone()))
                        // The normalizer reifies ClassAssertion(owl:Thing, i)
                        // as `[] -> Q_top(i)`. The typed payload retains the
                        // source `Top`, and trigger provenance independently
                        // proves that this exact marker denotes Top. Both
                        // sides are required; an arbitrary Q_* ground fact is
                        // never projected merely because it looks internal.
                        || (exact_top_definer(concept)
                            && entry
                                .assertions
                                .iter()
                                .any(|assertion| matches!(assertion, Concept::Top)))
                })
                || assertion_marker_maps_to(concept, name)
        }
        // Source ObjectPropertyAssertion.
        (
            [],
            [JAtom::Role {
                role,
                source: JTerm::Ind { name: source },
                target: JTerm::Ind { name: target },
            }],
        ) => role_matches(&index.roles, role, source, target),
        // Source NegativeObjectPropertyAssertion.
        (
            [JAtom::Role {
                role,
                source: JTerm::Ind { name: source },
                target: JTerm::Ind { name: target },
            }],
            [],
        ) => role_matches(&index.negative_roles, role, source, target),
        // Source SameIndividual. The native installer collapses the complete
        // equality component before creating named roots.
        (
            [],
            [JAtom::Eq {
                left: JTerm::Ind { name: left },
                right: JTerm::Ind { name: right },
            }],
        ) => index.same.contains(&(left.as_str(), right.as_str())),
        // Pairwise parser expansion of DifferentIndividuals.
        (
            [JAtom::Eq {
                left: JTerm::Ind { name: left },
                right: JTerm::Ind { name: right },
            }],
            [],
        ) => index.different.contains(&(left.as_str(), right.as_str())),
        // DL8: proxy(x) -> x = individual. DL7 (top -> proxy(ind)) is
        // recognized by the first arm through the same exact proxy mapping.
        (
            [JAtom::Concept {
                concept: proxy,
                term: JTerm::Var { name: body_var },
            }],
            [JAtom::Eq { left, right }],
        ) => {
            let mapped = match (left, right) {
                (JTerm::Var { name: eq_var }, JTerm::Ind { name: individual })
                | (JTerm::Ind { name: individual }, JTerm::Var { name: eq_var })
                    if eq_var == body_var =>
                {
                    Some(individual.as_str())
                }
                _ => None,
            };
            mapped.is_some_and(|individual| proxy_maps_to(proxy, individual))
        }
        // Any other individual-bearing clause stays in the HT conversion. The
        // converter will count unsupported ground/mixed terms and the bridge
        // candidate will defer instead of trusting an unproved projection.
        _ => false,
    }
}

/// Clause view for the certified bridge arm of `certified_nominals`.
///
/// `KM_NOMINALS` deliberately adds ground ABox and singleton-defining clauses
/// for the exact CB fallback. `cb_to_ht` cannot translate ground terms and
/// would count those clauses as dropped before the native bridge sees the
/// typed `nominal_abox` channel. When that channel carries the frontend's
/// complete certificate, remove only exact clause shapes independently
/// represented by that payload. Any other individual-bearing clause remains,
/// making `cb_to_ht` count the unsupported construct and forcing a bridge
/// defer. The original clause file is untouched and remains the input of the
/// nominal-aware CB arm.
pub(crate) fn native_nominal_bridge_clauses<'a>(
    clauses: &'a [JClause],
    nominal_abox: &crate::json_io::NominalAboxMeta,
    definers: &[crate::json_io::DefinerMeta],
    enabled: bool,
    has_rules: bool,
) -> Cow<'a, [JClause]> {
    if !enabled
        || has_rules
        || !nominal_abox.complete
        || !nominal_abox.unsupported.is_empty()
        || nominal_abox.individuals.is_empty()
    {
        return Cow::Borrowed(clauses);
    }
    // A universal fact `⊤(x) -> C(x)` independently entails every ground
    // `C(a)` fact. Normalization uses this shape for reified owl:Thing
    // assertions (for example the shared Q_67 marker in ORE 10702). Removing
    // only those exact redundant ground facts avoids asking the native ABox
    // payload to prove the internal marker's Top provenance.
    let universal_facts: std::collections::HashSet<&str> = clauses
        .iter()
        .filter_map(
            |clause| match (clause.body.as_slice(), clause.head.as_slice()) {
                (
                    [],
                    [crate::json_io::JAtom::Concept {
                        concept,
                        term: crate::json_io::JTerm::Var { .. },
                    }],
                ) => Some(concept.as_str()),
                _ => None,
            },
        )
        .collect();
    let index = NativeNominalIndex::new(nominal_abox, definers);
    let free_dt = std::env::var("KM_UNKNOWN_DATATYPES").ok().as_deref() == Some("free");
    if !free_dt {
        let mut projected: Vec<JClause> = clauses
            .iter()
            .filter(|clause| {
                let redundant_universal_ground = matches!(
                    (clause.body.as_slice(), clause.head.as_slice()),
                    (
                        [],
                        [crate::json_io::JAtom::Concept {
                            concept,
                            term: crate::json_io::JTerm::Ind { .. },
                        }]
                    ) if universal_facts.contains(concept.as_str())
                );
                !redundant_universal_ground && !native_nominal_clause_represented(clause, &index)
            })
            .cloned()
            .collect();
        let concepts = |input: &[JClause]| -> std::collections::BTreeSet<String> {
            input
                .iter()
                .flat_map(|clause| clause.body.iter().chain(&clause.head))
                .filter_map(|atom| match atom {
                    crate::json_io::JAtom::Concept { concept, .. } => Some(concept.clone()),
                    _ => None,
                })
                .collect()
        };
        let source_concepts = concepts(clauses);
        let retained_concepts = concepts(&projected);
        for concept in source_concepts.difference(&retained_concepts) {
            let atom = crate::json_io::JAtom::Concept {
                concept: concept.clone(),
                term: crate::json_io::JTerm::Var { name: "x".into() },
            };
            projected.push(JClause {
                body: vec![atom.clone()],
                head: vec![atom],
            });
        }
        return Cow::Owned(projected);
    }
    let is_data_sort = |atom: &crate::json_io::JAtom| {
        matches!(
            atom,
            crate::json_io::JAtom::Concept { concept, .. }
                if concept == crate::frontend::sorts::DATA_SORT
        )
    };
    let is_object_sort = |atom: &crate::json_io::JAtom| {
        matches!(
            atom,
            crate::json_io::JAtom::Concept { concept, .. }
                if concept == crate::frontend::sorts::OBJECT_SORT
        )
    };
    let mut projected: Vec<JClause> = clauses
        .iter()
        .filter_map(|clause| {
            if matches!(
                clause.body.as_slice(),
                [crate::json_io::JAtom::Concept {
                    concept,
                    term: crate::json_io::JTerm::Var { name: vx },
                }] if concept == crate::frontend::sorts::DATA_SORT
                    && !clause.head.is_empty()
                    && clause.head.iter().all(|atom| matches!(
                        atom,
                        crate::json_io::JAtom::Concept {
                            concept: hc,
                            term: crate::json_io::JTerm::Var { name: hv },
                        } if hc.starts_with("__dt__") && hv == vx
                    ))
            ) {
                return Some(clause.clone());
            }
            if clause.body.iter().chain(&clause.head).any(is_object_sort) {
                return None;
            }
            if clause.head.is_empty() && clause.body.iter().any(is_data_sort) {
                return None;
            }
            if !clause.head.is_empty() && clause.head.iter().all(is_data_sort) {
                return None;
            }
            let mut c = if clause.body.iter().chain(&clause.head).any(is_data_sort) {
                JClause {
                    body: clause
                        .body
                        .iter()
                        .filter(|a| !is_data_sort(a))
                        .cloned()
                        .collect(),
                    head: clause
                        .head
                        .iter()
                        .filter(|a| !is_data_sort(a))
                        .cloned()
                        .collect(),
                }
            } else {
                clause.clone()
            };
            let redundant_universal_ground = matches!(
                (c.body.as_slice(), c.head.as_slice()),
                (
                    [],
                    [crate::json_io::JAtom::Concept {
                        concept,
                        term: crate::json_io::JTerm::Ind { .. },
                    }]
                ) if universal_facts.contains(concept.as_str())
            );
            if redundant_universal_ground || native_nominal_clause_represented(&c, &index) {
                return None;
            }
            let _ = &mut c;
            Some(c)
        })
        .collect();
    // Moving assertions to the typed ABox must preserve the source concept
    // signature used by cb_to_ht to enumerate taxonomy queries. A class that
    // occurs only in C(a) still inherits every universal superclass. Register
    // vanished symbols through C(x) -> C(x): a tautology changes no models,
    // and internal names remain subject to the converter's query filter.
    let concepts = |input: &[JClause]| -> std::collections::BTreeSet<String> {
        input
            .iter()
            .flat_map(|clause| clause.body.iter().chain(&clause.head))
            .filter_map(|atom| match atom {
                crate::json_io::JAtom::Concept { concept, .. }
                    if concept != crate::frontend::sorts::DATA_SORT
                        && concept != crate::frontend::sorts::OBJECT_SORT
                        && !concept.starts_with("__nom__") =>
                {
                    Some(concept.clone())
                }
                _ => None,
            })
            .collect()
    };
    let source_concepts = concepts(clauses);
    let retained_concepts = concepts(&projected);
    for concept in source_concepts.difference(&retained_concepts) {
        let atom = crate::json_io::JAtom::Concept {
            concept: concept.clone(),
            term: crate::json_io::JTerm::Var { name: "x".into() },
        };
        projected.push(JClause { body: vec![atom.clone()], head: vec![atom] });
    }
    Cow::Owned(projected)
}

/// Exact clause view for the native nominal fast-Ht tests and callers that do
/// not have definer provenance. In particular, a reified Top assertion remains
/// unprojected here and therefore forces an honest defer.
fn native_nominal_ht_view<'a>(
    clauses: &'a [JClause],
    nominal_abox: &crate::json_io::NominalAboxMeta,
    enabled: bool,
    has_rules: bool,
) -> Cow<'a, [JClause]> {
    native_nominal_bridge_clauses(clauses, nominal_abox, &[], enabled, has_rules)
}

#[derive(Clone, Debug)]
pub(crate) struct ProxyAboxCertificate {
    concepts: Vec<String>,
    assertion_ids: Vec<usize>,
    role_assertions: Vec<(usize, usize, usize)>,
    relevant_clauses: Vec<cb_to_ht::HtClause>,
    chains: Vec<(usize, usize, usize)>,
    public_queries: std::collections::HashSet<String>,
    extra_queries: Vec<usize>,
}

/// Project a large role-free ABox with one positive atomic assertion per
/// individual out of the HT input. OWL TBoxes are closed under disjoint unions,
/// so the ABox is consistent exactly when each asserted class is satisfiable;
/// it cannot add a named TBox subsumption. Keeping this certificate before
/// `install_nominal_abox` avoids allocating one proxy concept per individual.
fn atomic_component_abox_certificate(
    tin: &cb_to_ht::TInput,
    meta: &crate::json_io::NominalAboxMeta,
) -> Option<ProxyAboxCertificate> {
    use crate::frontend::syntax::Concept;
    use std::collections::{HashMap, HashSet};

    if !meta.complete
        || !meta.unsupported.is_empty()
        || meta.individuals.len() < 10_000
        || !meta.same.is_empty()
        || !meta.different.is_empty()
        || !meta.role_assertions.is_empty()
        || !meta.negative_role_assertions.is_empty()
    {
        return None;
    }
    let concept_ids: HashMap<&str, usize> = tin
        .concepts
        .iter()
        .enumerate()
        .map(|(id, name)| (name.as_str(), id))
        .collect();
    let public_queries: HashSet<String> = tin
        .queries
        .iter()
        .filter_map(|&query| tin.concepts.get(query).cloned())
        .collect();
    let mut individuals = HashSet::new();
    let mut proxies = HashSet::new();
    let mut assertion_ids = Vec::with_capacity(meta.individuals.len());
    for individual in &meta.individuals {
        let ([Concept::Name(asserted)], [marker], [proxy]) = (
            individual.assertions.as_slice(),
            individual.assertion_markers.as_slice(),
            individual.proxies.as_slice(),
        ) else {
            return None;
        };
        if asserted != marker
            || !individuals.insert(individual.individual.as_str())
            || !proxies.insert(proxy.as_str())
        {
            return None;
        }
        let id = *concept_ids.get(marker.as_str())?;
        if !public_queries.contains(marker) {
            return None;
        }
        assertion_ids.push(id);
    }

    Some(ProxyAboxCertificate {
        concepts: tin.concepts.clone(),
        assertion_ids,
        role_assertions: Vec::new(),
        relevant_clauses: Vec::new(),
        chains: Vec::new(),
        public_queries,
        extra_queries: Vec::new(),
    })
}

fn positive_role_proxy_abox_certificate(tin: &cb_to_ht::TInput) -> Option<ProxyAboxCertificate> {
    use cb_to_ht::HAtom;
    use std::collections::HashSet;

    let native = &tin.native_abox;
    if !native.complete
        || native.individuals.is_empty()
        || native.role_assertions.is_empty()
        || !native.different.is_empty()
        || !native.negative_role_assertions.is_empty()
    {
        return None;
    }
    let assertion_ids: Vec<usize> = native
        .individuals
        .iter()
        .map(|individual| {
            let mut assertions = individual.assertions.clone();
            assertions.sort_unstable();
            assertions.dedup();
            (assertions.len() == 1).then(|| assertions[0])
        })
        .collect::<Option<_>>()?;
    if assertion_ids
        .iter()
        .any(|&concept| concept >= tin.concepts.len())
    {
        return None;
    }

    let mut role_component = HashSet::new();
    for &(role, source, target) in &native.role_assertions {
        if role >= tin.roles.len()
            || source >= native.individuals.len()
            || target >= native.individuals.len()
        {
            return None;
        }
        role_component.insert(role);
    }
    loop {
        let before = role_component.len();
        for clause in &tin.clauses {
            let role_implication = !clause.body.is_empty()
                && !clause.head.is_empty()
                && clause
                    .body
                    .iter()
                    .chain(clause.head.iter())
                    .all(|atom| matches!(atom, HAtom::Role { r, .. } if *r < tin.roles.len()));
            if !role_implication
                || !clause
                    .body
                    .iter()
                    .any(|atom| matches!(atom, HAtom::Role { r, .. } if role_component.contains(r)))
            {
                continue;
            }
            for atom in &clause.head {
                if let HAtom::Role { r, .. } = atom {
                    role_component.insert(*r);
                }
            }
        }
        for &(left, right, target) in &tin.chains {
            if left >= tin.roles.len() || right >= tin.roles.len() || target >= tin.roles.len() {
                return None;
            }
            if role_component.contains(&left) || role_component.contains(&right) {
                role_component.insert(target);
            }
        }
        if role_component.len() == before {
            break;
        }
    }
    if tin
        .card_defs
        .iter()
        .any(|card| role_component.contains(&card.role))
    {
        return None;
    }

    let public_queries: HashSet<String> = tin
        .queries
        .iter()
        .filter_map(|&query| tin.concepts.get(query).cloned())
        .collect();
    let mut extra_queries = HashSet::new();
    let mut relevant_clauses = Vec::new();
    for clause in &tin.clauses {
        let touches_component = clause
            .body
            .iter()
            .any(|atom| matches!(atom, HAtom::Role { r, .. } if role_component.contains(r)));
        if !touches_component {
            continue;
        }
        // Only positive, range-restricted Horn consequences are admissible.
        // A multi-head clause is a disjunction, while Eq and negative concepts
        // can make adding an edge inconsistent.  Terms above 1 are not emitted
        // by the normalized OWL role constraints covered by this certificate;
        // declining them keeps the small grounding checker deliberately exact.
        if clause.head.len() != 1
            || clause.body.is_empty()
            || clause
                .body
                .iter()
                .chain(clause.head.iter())
                .any(|atom| match atom {
                    HAtom::Concept { neg, c, t } => *neg || *c >= tin.concepts.len() || *t > 1,
                    HAtom::Role { r, s, t } => *r >= tin.roles.len() || *s > 1 || *t > 1,
                    HAtom::Eq { .. } | HAtom::Exist { .. } => true,
                })
        {
            return None;
        }
        let body_terms: HashSet<usize> = clause
            .body
            .iter()
            .flat_map(|atom| match atom {
                HAtom::Concept { t, .. } => vec![*t],
                HAtom::Role { s, t, .. } | HAtom::Eq { s, t } => vec![*s, *t],
                HAtom::Exist { .. } => Vec::new(),
            })
            .collect();
        let head_terms: Vec<usize> = match &clause.head[0] {
            HAtom::Concept { t, .. } => vec![*t],
            HAtom::Role { s, t, .. } | HAtom::Eq { s, t } => vec![*s, *t],
            HAtom::Exist { .. } => Vec::new(),
        };
        if head_terms.iter().any(|term| !body_terms.contains(term)) {
            return None;
        }
        for atom in clause.body.iter().chain(clause.head.iter()) {
            if let HAtom::Concept { c, .. } = atom {
                extra_queries.insert(*c);
            }
        }
        relevant_clauses.push(clause.clone());
    }

    Some(ProxyAboxCertificate {
        concepts: tin.concepts.clone(),
        assertion_ids,
        role_assertions: native.role_assertions.clone(),
        relevant_clauses,
        chains: tin.chains.clone(),
        public_queries,
        extra_queries: extra_queries.into_iter().collect(),
    })
}

fn proxy_abox_certificate_accepts(certificate: &ProxyAboxCertificate, output: &TOutput) -> bool {
    use cb_to_ht::HAtom;
    use std::collections::HashSet;
    if !output.consistent {
        return false;
    }
    let unsatisfiable: HashSet<&str> = output.unsatisfiable.iter().map(String::as_str).collect();
    if certificate.assertion_ids.iter().any(|&assertion| {
        certificate
            .concepts
            .get(assertion)
            .is_none_or(|name| unsatisfiable.contains(name.as_str()))
    }) {
        return false;
    }
    let pairs: HashSet<(&str, &str)> = output
        .subsumptions
        .iter()
        .filter_map(|pair| (pair.len() >= 2).then_some((pair[0].as_str(), pair[1].as_str())))
        .collect();
    let entails = |individual: usize, concept: usize| -> bool {
        let Some(&assertion) = certificate.assertion_ids.get(individual) else {
            return false;
        };
        let (Some(asserted), Some(required)) = (
            certificate.concepts.get(assertion),
            certificate.concepts.get(concept),
        ) else {
            return false;
        };
        asserted == required || pairs.contains(&(asserted.as_str(), required.as_str()))
    };

    let individual_count = certificate.assertion_ids.len();
    let mut facts: HashSet<(usize, usize, usize)> =
        certificate.role_assertions.iter().copied().collect();
    // Ground a normalized two-variable positive Horn body.  The certificate's
    // structural phase has already rejected every other atom/term shape.
    let body_holds = |body: &[HAtom],
                      x: usize,
                      y: usize,
                      role_facts: &HashSet<(usize, usize, usize)>,
                      internal_facts: &HashSet<(usize, usize)>| {
        let individual = |term: usize| if term == 0 { x } else { y };
        body.iter().all(|atom| match atom {
            HAtom::Concept { neg: false, c, t } => {
                entails(individual(*t), *c) || internal_facts.contains(&(individual(*t), *c))
            }
            HAtom::Role { r, s, t } => role_facts.contains(&(*r, individual(*s), individual(*t))),
            _ => false,
        })
    };

    // Close the concrete asserted graph under every admitted Horn rule and
    // normalized role chain. Internal chain/transitivity markers may be added
    // on named individuals because they are implementation state, not OWL
    // classes. Every public class consequence must already follow from that
    // individual's asserted class in the exact TBox taxonomy. Unrelated
    // existential witnesses can be chosen fresh in this nominal-free route, so
    // they need not acquire an edge to a named individual.
    let mut internal_facts: HashSet<(usize, usize)> = HashSet::new();
    loop {
        let mut added = Vec::new();
        let mut added_internal = Vec::new();
        for clause in &certificate.relevant_clauses {
            for x in 0..individual_count {
                for y in 0..individual_count {
                    if !body_holds(&clause.body, x, y, &facts, &internal_facts) {
                        continue;
                    }
                    let individual = |term: usize| if term == 0 { x } else { y };
                    match clause.head[0] {
                        HAtom::Role { r, s, t } => {
                            added.push((r, individual(s), individual(t)));
                        }
                        HAtom::Concept { neg: false, c, t } => {
                            let at = individual(t);
                            if cb_to_ht::is_internal(&certificate.concepts[c]) {
                                added_internal.push((at, c));
                            } else if !entails(at, c) {
                                return false;
                            }
                        }
                        _ => return false,
                    }
                }
            }
        }
        for &(left, right, target) in &certificate.chains {
            let mut right_by_source: std::collections::HashMap<usize, Vec<usize>> =
                std::collections::HashMap::new();
            for &(role, source, end) in &facts {
                if role == right {
                    right_by_source.entry(source).or_default().push(end);
                }
            }
            for &(role, source, middle) in &facts {
                if role != left {
                    continue;
                }
                if let Some(ends) = right_by_source.get(&middle) {
                    for &end in ends {
                        added.push((target, source, end));
                    }
                }
            }
        }
        let before = (facts.len(), internal_facts.len());
        facts.extend(added);
        internal_facts.extend(added_internal);
        if (facts.len(), internal_facts.len()) == before {
            break;
        }
    }
    true
}

fn proxy_abox_filter_output(certificate: &ProxyAboxCertificate, output: &mut TOutput) {
    output.subsumptions.retain(|pair| {
        pair.len() >= 2
            && certificate.public_queries.contains(&pair[0])
            && certificate.public_queries.contains(&pair[1])
    });
    output
        .unsatisfiable
        .retain(|concept| certificate.public_queries.contains(concept));
}

/// Apply the production proxy-ABox publication certificate to a retained HT
/// result.  This deliberately round-trips through the same `TOutput` shape as
/// the batch worker, so the concrete-ABox closure and public-query filtering
/// have one implementation.
pub(crate) fn certify_incremental_proxy_abox(
    certificate: &ProxyAboxCertificate,
    result: crate::incremental::IncrementalResult,
) -> Option<crate::incremental::IncrementalResult> {
    let mut output = TOutput {
        consistent: !result.inconsistent,
        subsumptions: Vec::new(),
        unsatisfiable: Vec::new(),
    };
    for (subject, supers) in result.subsumptions {
        for superclass in supers {
            if superclass == "owl:Nothing"
                || superclass == "http://www.w3.org/2002/07/owl#Nothing"
                || superclass == "⊥"
            {
                output.unsatisfiable.push(subject.clone());
            } else if subject != superclass {
                output.subsumptions.push([subject.clone(), superclass]);
            }
        }
    }
    output.unsatisfiable.sort();
    output.unsatisfiable.dedup();
    output.subsumptions.sort();
    output.subsumptions.dedup();
    if !proxy_abox_certificate_accepts(certificate, &output) {
        return None;
    }
    proxy_abox_filter_output(certificate, &mut output);
    let mut subsumptions: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for [subject, superclass] in output.subsumptions {
        subsumptions.entry(subject).or_default().push(superclass);
    }
    for subject in output.unsatisfiable {
        subsumptions
            .entry(subject)
            .or_default()
            .push("owl:Nothing".into());
    }
    Some(crate::incremental::IncrementalResult {
        subsumptions,
        inconsistent: false,
        dropped: 0,
        unresolved: Vec::new(),
    })
}

/// Build the exact TBox-plus-certificate state used by
/// `certified_card_proxy_abox`. A native-ABox shape that is directly
/// materializable belongs to [`prepare_incremental_card`] instead; this
/// adapter owns only the production proxy branch.
pub(crate) fn prepare_incremental_card_proxy(
    frontend: &crate::frontend::FrontendResult,
) -> Option<(cb_to_ht::TInput, ProxyAboxCertificate)> {
    if !frontend.rules.is_empty() || std::env::var_os("KM_HT_CARD_PROXY_ABOX").is_none() {
        return None;
    }
    let view = native_nominal_bridge_clauses(
        &frontend.clauses,
        &frontend.nominal_abox,
        &frontend.definers,
        std::env::var_os("KM_NOMINALS").is_some(),
        false,
    );
    let named = frontend.named.iter().cloned().collect();
    let mut tin = cb_to_ht::convert(
        &view,
        Some(frontend.rbox.as_slice()),
        &named,
        &frontend.cardinalities,
        &frontend.definers,
        &frontend.source_axioms,
        std::env::var_os("KM_NO_HT_CARD").is_none(),
        &[],
        false,
    );
    cb_to_ht::attach_data_roles(&mut tin, &frontend.data_roles);
    let card_recog = std::env::var_os("KM_NO_HT_CARD_RECOG").is_none();
    if !card_candidate_from(
        &tin,
        std::env::var_os("KM_NO_HT_CARD").is_none(),
        card_recog,
        has_datatype(&frontend.clauses),
    ) {
        return None;
    }
    let mut native = tin.clone();
    if !cb_to_ht::install_nominal_abox_with_same(&mut native, &frontend.nominal_abox, false) {
        return None;
    }
    if native_abox_role_automata_separable(&native) {
        return None;
    }
    let certificate = positive_role_proxy_abox_certificate(&native)?;
    tin.queries
        .extend(certificate.extra_queries.iter().copied());
    tin.queries.sort_unstable();
    tin.queries.dedup();
    Some((tin, certificate))
}

/// Spawn `tableau_cli` under `KM_HT=1` as a racer on the HT-routable fragment.
/// Returns `(child, out_path)` or `None`. Port of `_spawn_ht`.
fn spawn_ht(
    cfg: &Config,
    clauses_path: &Path,
    named: &std::collections::HashSet<String>,
) -> Option<(
    Child,
    super::tmpfile::TempPath,
    bool,
    Option<usize>,
    bool,
    bool,
    Option<ProxyAboxCertificate>,
    Option<super::tmpfile::TempPath>,
)> {
    prepare_ht(cfg, clauses_path, named)?.launch()
}

fn spawn_ht_with_input(
    cfg: &Config,
    clauses_path: &Path,
    named: &std::collections::HashSet<String>,
    cached_input: Option<JInput>,
) -> Option<(
    Child,
    super::tmpfile::TempPath,
    bool,
    Option<usize>,
    bool,
    bool,
    Option<ProxyAboxCertificate>,
    Option<super::tmpfile::TempPath>,
)> {
    prepare_ht_with_input(cfg, clauses_path, named, cached_input)?.launch()
}

/// Owns the validated input and command before any HT worker exists.
/// Output/marker paths retain their original RAII cleanup while preparation
/// is dropped or launch fails. Serialization remains part of launch.
struct PreparedHt {
    cmd: Command,
    tin: cb_to_ht::TInput,
    out_path: super::tmpfile::TempPath,
    short_race: bool,
    bridge_candidate: bool,
    bridge_exclusive: bool,
    cb_first_structural_source: bool,
    proxy_abox_certificate: Option<ProxyAboxCertificate>,
    bridge_answer_marker: Option<super::tmpfile::TempPath>,
}

/// Perform the original HT conversion, eligibility checks and command setup.
/// This opens the output file as before, but does not spawn or serialize.
fn prepare_ht(
    cfg: &Config,
    clauses_path: &Path,
    named: &std::collections::HashSet<String>,
) -> Option<PreparedHt> {
    prepare_ht_with_input(cfg, clauses_path, named, None)
}

fn prepare_ht_with_input(
    cfg: &Config,
    clauses_path: &Path,
    named: &std::collections::HashSet<String>,
    cached_input: Option<JInput>,
) -> Option<PreparedHt> {
    let (tab_prog, tab_pre) = cfg.tab_cmd();
    let anytime_input: Option<std::sync::Arc<str>>;
    let anytime_tbox_only: bool;
    let (cl, rbox, cards, definers, source_axioms, source_axioms_complete, nominal_abox, rules, data_roles): (
        Vec<JClause>,
        Vec<Vec<String>>,
        Vec<crate::json_io::CardMeta>,
        Vec<crate::json_io::DefinerMeta>,
        Vec<crate::json_io::SourceAxiomMeta>,
        bool,
        crate::json_io::NominalAboxMeta,
        Vec<crate::json_io::JRule>,
        Vec<String>,
    ) = {
        let mut v: JInput = if let Some(v) =
            cached_input.or_else(|| super::frontend_run::take_recent_input(clauses_path))
        {
            v
        } else {
            // from_slice on a read buffer, not from_reader — the clause file is
            // multi-MB on large onts and the reader path is markedly slower.
            let buf = std::fs::read(clauses_path).ok()?;
            serde_json::from_slice(&buf).ok()?
        };
        if std::env::var_os("KM_DISJOINT_UNION_ABOX_CONSISTENT").is_some() {
            v.nominal_abox = crate::json_io::NominalAboxMeta::default();
        }
        // Anytime mode: register the input the tableau worker classifies
        // (a no-op unless the anytime supervisor asked for snapshots).
        anytime_input = super::anytime::register_input(&v, true);
        anytime_tbox_only = anytime_input.is_some() && super::anytime::input_is_tbox_only(&v);
        (
            v.clauses,
            v.rbox,
            v.cardinalities,
            v.definers,
            v.source_axioms,
            v.source_axioms_complete,
            v.nominal_abox,
            v.rules,
            v.data_roles,
        )
    };
    // Raw source metadata must be checked before conversion can project it.
    // Retain only this scheduling bit, not another copy of the concept trees.
    let cb_first_structural_source = cfg.threads == Some(1)
        && cb_first_duration(
            std::env::var("KM_CB_FIRST_TYPED_NOMINAL_S").ok().as_deref(),
        ).is_some()
        && cb_first_source_candidate(
            &source_axioms,
            &cl,
            std::env::var_os("KM_TRIGGER_ABSORB").is_some(),
            std::env::var_os("KM_NO_SOURCE_TBOX").is_some(),
        );
    let _tconv = Instant::now();
    let certified_tbox_only = std::env::var_os("KM_HT_CERT_TBOX_ONLY").is_some();
    let specialist_only = std::env::var("KM_HT_ONLY").ok();
    let general_only = general_only_route(specialist_only.as_deref());
    let nominal_bridge_view = native_nominal_bridge_clauses(
        &cl,
        &nominal_abox,
        &definers,
        std::env::var_os("KM_NOMINALS").is_some()
            && (std::env::var_os("KM_TRIGGER_ABSORB").is_some()
                || std::env::var_os("KM_HT_CERT_NO_BLOCKING").is_some()
                // The exact nominal CB fallback and the proxy-card worker
                // share one clause file. Project only the worker's view back
                // to the TBox; the CB process still reads every ground ABox
                // clause from the original file.
                || std::env::var_os("KM_HT_CARD_PROXY_ABOX").is_some())
            // SameIndividual is represented by native nominal assertions in
            // this worker. Remove only clauses certified by that typed ABox.
            || (specialist_only.as_deref() == Some("bridge") && !nominal_abox.same.is_empty()),
        !rules.is_empty(),
    );
    let mut tin = cb_to_ht::convert(
        &nominal_bridge_view,
        (!certified_tbox_only).then_some(rbox.as_slice()),
        named,
        &cards,
        &definers,
        &source_axioms,
        std::env::var_os("KM_NO_HT_CARD").is_none(),
        &[],
        false,
    );
    cb_to_ht::attach_data_roles(&mut tin, &data_roles);
    tin.source_axioms_complete = source_axioms_complete || !tin.source_axioms.is_empty();
    let card_recog = std::env::var_os("KM_NO_HT_CARD_RECOG").is_none();
    // Native-ABox admission for the cardinality arm (`KM_HT_CARD_PROXY_ABOX`,
    // set by the `certified_card_proxy_abox` route). If the ordinary role-
    // automata materialization gate declines, classify the TBox and retain a
    // normalized positive-role ABox certificate. The scheduler publishes that
    // taxonomy only when the exact result proves every asserted class
    // satisfiable and every concrete role-derived public type already entailed.
    // Otherwise this worker defers and the route's `KM_NOMINALS=1` CB arm stays
    // authoritative. Seeding the uncertified ABox itself is not a fallback:
    // ore_ont_7499 does not finish in 400 s that way.
    let card_proxy_abox = std::env::var_os("KM_HT_CARD_PROXY_ABOX").is_some()
        && card_candidate_from(&tin, cfg.ht_card, card_recog, has_datatype(&cl));
    let mut proxy_abox_certificate = None;
    let global_native_abox = std::env::var_os("KM_HT_GLOBAL_NATIVE_ABOX").is_some();
    // `install_nominal_abox_with_same` installs the exact `SameIndividual`
    // pre-merge (docs/HYBRID-CB-HT.md section 13). Every route admits it
    // since the restricted automaton re-fire, the read-only blocking scans and
    // Konclude's full-completion-graph decision let the bridge finish the
    // large equality ABoxes (section 17). `KM_HT_NO_ADMIT_SAME=1` restores
    // the earlier decline on the generic automatic racer (measurement only).
    let allow_same = std::env::var_os("KM_HT_CERT_NO_BLOCKING").is_some()
        || global_native_abox
        || specialist_only.as_deref() == Some("bridge")
        || std::env::var_os("KM_HT_NO_ADMIT_SAME").is_none();
    if card_proxy_abox {
        let mut native = tin.clone();
        cb_to_ht::install_nominal_abox_with_same(&mut native, &nominal_abox, allow_same);
        if native_abox_role_automata_separable(&native) {
            tin = native;
        } else {
            if let Some(path) = std::env::var_os("KM_DUMP_PROXY_TIN") {
                if let Ok(bytes) = serde_json::to_vec(&native) {
                    let _ = std::fs::write(path, bytes);
                }
            }
            let certificate = positive_role_proxy_abox_certificate(&native)?;
            tin.queries
                .extend(certificate.extra_queries.iter().copied());
            tin.queries.sort_unstable();
            tin.queries.dedup();
            proxy_abox_certificate = Some(certificate);
        }
    } else if should_install_native_abox(certified_tbox_only, general_only, global_native_abox) {
        let atomic_certificate = if global_native_abox {
            None
        } else {
            atomic_component_abox_certificate(&tin, &nominal_abox)
        };
        if let Some(certificate) = atomic_certificate {
            proxy_abox_certificate = Some(certificate);
        } else if !cb_to_ht::install_nominal_abox_with_same(&mut tin, &nominal_abox, allow_same) {
            return None;
        }
    }
    if std::env::var_os("KM_HT_REQUIRE_MASKED_DISJOINT_UNION_SHAPE").is_some()
        && !cb_to_ht::masked_disjoint_union_clause_shape(&tin)
    {
        return None;
    }
    // Anytime opt-in: the tableau classifier may snapshot its committed rows.
    // Faithful (a model of the TInput is one of the ontology) only without
    // ABox, projection, proxy certificate or dropped role box.
    if let Some(id) = &anytime_input {
        tin.anytime_input = Some(id.to_string());
        tin.anytime_faithful = anytime_tbox_only
            && proxy_abox_certificate.is_none()
            && !certified_tbox_only
            && nominal_bridge_view.len() == cl.len();
    }
    if std::env::var_os("KM_TIMING").is_some() {
        eprintln!(
            "KM_TIMING spawn_ht: read+convert {} clauses (ht_view={}) in {:.2}s",
            cl.len(),
            nominal_bridge_view.len(),
            _tconv.elapsed().as_secs_f64()
        );
    }
    // KM_DUMP_TIN=<path>: write the cb_to_ht TInput JSON (so the tableau worker can
    // be run standalone on it with any flags + visible stderr) and print the
    // routing-guard-relevant fields, then carry on. Diagnostic only.
    if let Some(p) = std::env::var_os("KM_DUMP_TIN") {
        if let Ok(bytes) = serde_json::to_vec(&tin) {
            let _ = std::fs::write(&p, &bytes);
        }
        eprintln!(
            "KM_DUMP_TIN clauses={} dropped={} fenced={} nominals={} inverse={} number={} queries={} -> {:?}",
            cl.len(),
            tin.dropped,
            tin.fenced.len(),
            tin.nominals.len(),
            tin.inverse,
            tin.number,
            tin.queries.len(),
            p,
        );
    }
    // KM_HT_FORCE: bypass the soundness routing guard to test the HT algorithm on
    // out-of-fragment onts (inverse / nominals / fenced role-chains). The cb_to_ht
    // encoding may be an approximation there, so results are NOT guaranteed
    // gold-clean — this is for algorithm/scaling measurement only, not production.
    // KM_HT_QO_ROUTER candidate: a faithful, nominal-free TInput that HAS inverse
    // roles. `ht_routable` rejects inverse (the plain HT is unsound there), but the
    // hybrid QO certify path handles exactly this fragment soundly (certify or
    // defer), so such onts get the HT arm under the router even though
    // `ht_routable` is false.
    // cb_to_ht reports `tin.inverse=false` for 7581-style onts because their
    // inverse is encoded as BRIDGE CLAUSES (`R(a,b) → R'(b,a)`), not the
    // pairwise-inverse flag. The hybrid's target signal is exactly those bridges
    // (what `compose_inverse` resolves), so detect them in the clause set — and
    // gate ONLY on bridges so non-inverse HT-routable onts (e.g. 5303) keep their
    // normal branching HT path rather than the certify-only hybrid.
    // SHQ number route (KM_HT_CARD): a faithful, datatype/inverse/nominal-free
    // TInput that HAS first-class number restrictions (`card_defs`). `ht_routable`
    // rejects `number`, so these would otherwise never reach the fast Ht. The
    // first-class `≥n`/`≤n` rules fold the cardinality model the legacy Eq-merge
    // cannot (the disjunction-family cardinality wall). Inverse is admitted only
    // under the dual source/normalized number-role separation certificate;
    // uncertified SHIQ stays fenced. Datatype onts are excluded (no concrete-domain
    // oracle in the Ht). Computed FIRST so it
    // takes precedence over the QO route: a card ont may also carry inert inverse
    // bridges (so `has_inverse_bridge` is true), but the QO certify path's
    // `apply_head` does not handle the kept cardinality recognition Eq-heads — the
    // branching classify with the card rules is the correct route. Monotone-safe:
    // fallback mode keeps CB's answer whenever CB finishes, so the corpus sweep
    // validates soundness — the card arm only answers on CB timeout.
    // Nominals ARE allowed here (unlike qo/shoq's structural split): the fast Ht's
    // SHOQ o-rule composes with the first-class card rules through the shared
    // `merge_into` (Konclude `mergeIndividual`), so a SHOQ number ont folds under
    // the card arm instead of the non-folding QMERGE shoq arm (ore_ont_9540:
    // 46252→64 nodes, 66/66 gold-exact). The card branch already forces
    // KM_HT_PAR=1, which the nominal o-rule requires (parallel merges race).
    // KM_HT_CARD_RECOG (propagation-based ≤n recognition, see the card env block
    // below) is necessary but not sufficient for inverse inputs. The route also
    // requires `inverse_cardinality_role_separable`, independently reconstructed
    // from normalized clauses/RBox data. That certificate rules out the NN/NI
    // nominal-predecessor premise missing from the fast HT while inverse axioms
    // themselves remain exact. Uncertified inverse+cardinality inputs stay out;
    // datatype inputs always stay out (no concrete-domain oracle in the Ht).
    let card_candidate =
        !general_only && card_candidate_from(&tin, cfg.ht_card, card_recog, has_datatype(&cl));
    let qo_candidate = !general_only
        && cfg.qo_router
        && !card_candidate
        && tin.dropped == 0
        && tin.fenced.is_empty()
        && tin.nominals.is_empty()
        && has_inverse_bridge(&cl);
    // SHOQ/SHOIN/SHON route (KM_HT_SHOQ): a faithful, datatype-free ontology that
    // HAS nominals. `ht_routable` rejects nominals (and these onts carry inverse
    // bridges that the fast Ht's nominal o-rule + self-loop fix + ≥n recognition
    // handle soundly — 10908/15672 are gold-exact), so they would otherwise never
    // reach the fast Ht. The nominal requirement is the structural separator from
    // the number-only inverse SRIQ giants (9724/7914, nominals=0) where the fast
    // Ht IS unsound (shared-filler ∀ pollution) — those stay on CB. Datatype onts
    // are excluded (no concrete-domain oracle in the Ht; cf 10621). Monotone-safe:
    // fallback mode keeps CB's answer whenever CB finishes.
    let shoq_candidate = !general_only
        && cfg.ht_shoq
        && !card_candidate
        && tin.dropped == 0
        && tin.fenced.is_empty()
        && !tin.nominals.is_empty()
        && tin.native_abox.complete
        && !has_datatype(&cl);
    // Complete-answer-or-defer SHOIQ route. The fast Ht has every rule needed
    // by this wire representation except nominal introduction. The worker
    // publishes only if no completed model contains a number-role blockable
    // neighbour that is not a direct successor of its root, which is the NI
    // premise. The automatic TBox-only use is separately restricted by the
    // source-layout gate in routing.rs; ordinary nominal inputs retain CB.
    let no_blocking_shoiq_candidate = !general_only
        && !card_candidate
        && no_blocking_shoiq_candidate_from(&tin, certified_tbox_only, &cl, cfg.ht_shoq);
    if std::env::var_os("KM_HT_CERT_TRACE").is_some() {
        eprintln!(
            "KM_HT_CERT_TRACE no_blocking={} card={} dropped={} nominals={} native={} tbox_only={} inverse={} inv_bridge={} datatype={} fences={:?}",
            no_blocking_shoiq_candidate,
            card_candidate,
            tin.dropped,
            tin.nominals.len(),
            tin.native_abox.complete,
            certified_tbox_only,
            tin.inverse,
            has_inverse_bridge(&cl),
            has_datatype(&cl),
            tin.fenced
                .iter()
                .map(|fence| {
                    (
                        fence.reason.as_str(),
                        (fence.reason == "inverse-functional")
                            .then(|| inverse_functional_clause_retained(&tin, &fence.detail)),
                    )
                })
                .collect::<Vec<_>>()
        );
    }
    // KM_HT_BRIDGE route: the konclude_ht bridge (Konclude's completion kernel
    // in Rust) answers sound+complete-or-DEFER by construction (deterministic
    // read-off / pairwise-verified candidates; declines anything it cannot
    // encode losslessly). Nominal-free faithful TInputs only; the worker's
    // bridge arm re-checks coverage per clause. Nominal inputs require the
    // typed source/ABox certificate; the worker independently re-checks it.
    let trigger_bridge = std::env::var_os("KM_TRIGGER_ABSORB").is_some();
    let source_tbox = trigger_bridge
        && tin.has_complete_source_axioms()
        && std::env::var_os("KM_NO_SOURCE_TBOX").is_none();
    let bridge_candidate = bridge_candidate_from(
        &tin,
        std::env::var_os("KM_HT_BRIDGE").is_some() || trigger_bridge,
        source_tbox,
    );
    if !specialist_route_allows(
        specialist_only.as_deref(),
        qo_candidate,
        shoq_candidate || no_blocking_shoiq_candidate,
        card_candidate,
        bridge_candidate,
    ) {
        return None;
    }
    if !ht_routable(&tin)
        && !qo_candidate
        && !shoq_candidate
        && !no_blocking_shoiq_candidate
        && !card_candidate
        && !bridge_candidate
        && std::env::var_os("KM_HT_FORCE").is_none()
    {
        return None;
    }
    let out_path = super::tmpfile::TempPath::new(".htrace.json");
    // a light nice keeps HT from preempting CB on the onts CB finishes quickly.
    let ht_nice = (cfg.ht_nice != "0" && !cfg.ht_nice.is_empty()).then_some(cfg.ht_nice.as_str());
    let mut cmd = engine_run::worker_command(&tab_prog, &tab_pre, ht_nice, true);
    cfg.prepare_classification_worker(&mut cmd);
    cmd.stdin(Stdio::piped())
        .stdout(File::create(out_path.path()).ok()?);
    // stderr: inherit when stats/trace requested (diagnostic). Under
    // KM_TIMING alone, pipe it so `PreparedHt::launch` can forward the
    // worker's error line (for a bridge defer, the gate it names); else null.
    if std::env::var_os("KM_HT_STATS").is_some() || std::env::var_os("KM_HT_TRACE").is_some() {
        cmd.stderr(Stdio::inherit());
    } else if std::env::var_os("KM_TIMING").is_some() {
        cmd.stderr(Stdio::piped());
    } else {
        cmd.stderr(Stdio::null());
    }
    cmd.env("KM_HT", "1");
    if bridge_candidate || std::env::var_os("KM_TRIGGER_ABSORB").is_some() {
        cmd.env("KM_HT_BRIDGE", "1");
    }
    let bridge_exclusive = bridge_only_worker(
        specialist_only.as_deref(),
        bridge_candidate,
        ht_routable(&tin),
        qo_candidate,
        shoq_candidate || no_blocking_shoiq_candidate,
        card_candidate,
    );
    if bridge_exclusive {
        // The bridge is the ONLY reason this worker was spawned: if its arm
        // declines, the worker must produce NO answer (the legacy tableau is
        // not validated on this fragment — "tableau is NOT a fallback"). When a
        // card arm rides along (certified production portfolio), the worker must
        // instead hand a bridge defer off to the card path, so this stays unset.
        cmd.env("KM_HT_BRIDGE_ONLY", "1");
    }
    if bridge_candidate
        && proxy_abox_certificate.is_none()
        && !crate::tableau::ht_lean_certification_requested()
    {
        // When publication does not require the proxy-ABox post-filter, retain
        // concept names once and carry bridge relation endpoints through the
        // strict versioned binary handoff. Mixed workers still fall back to JSON
        // if the bridge arm defers to their secondary certified specialist arm.
        cmd.env("KM_HT_BRIDGE_OUTPUT_BINARY", "1");
    }
    // A bridge worker that also carries another arm (the certified portfolio's
    // card fallback) records which arm produced its answer. Only an answer
    // the bridge itself published carries the complete-answer-or-defer
    // guarantee that justifies the instant harvest below; any other arm keeps
    // its fallback budget.
    let bridge_answer_marker = (bridge_candidate
        && (!bridge_exclusive || std::env::var_os("KM_EXPORT_MODEL_ACTIVE").is_some()))
    .then(|| {
        let marker = super::tmpfile::TempPath::new(".bridge-answer");
        cmd.env("KM_HT_BRIDGE_ANSWER_MARKER", marker.path());
        marker
    });
    if qo_candidate {
        // Route this Horn-inverse ont to the validated hybrid certify path, run as
        // a sound certify-OR-DEFER arm: KM_HT_QO_CERTIFY_ONLY makes it emit a
        // (sound+complete-by-construction) answer only when kpset certifies, and
        // produce NO answer otherwise — so the CB engine wins the race on anything
        // the hybrid cannot certify. KM_HT_FORCE lets the inverse ont reach the Ht
        // QO path (the in-fragment gate otherwise routes inverse onts away).
        for (k, v) in [
            ("KM_HT_FORCE", "1"),
            ("KM_HT_QO", "1"),
            ("KM_HT_QO_PC", "1"),
            ("KM_HT_QO_INVCOMPOSE", "1"),
            ("KM_HT_QO_FPROP", "1"),
            ("KM_HT_QO_SAT", "1"),
            ("KM_HT_QO_KPSET", "1"),
            // Preserve the same monotone QO closure while coalescing repeated
            // NF4 writes per drain wave and indexing exact edge membership.
            // These are throughput/data-structure changes only; the adjacency
            // vectors and KPSet inverse containment checks remain authoritative.
            ("KM_HT_QO_PROP_BATCH", "1"),
            ("KM_HT_QO_EDGESET", "1"),
            // KM_HT_QO_CARD: a functional/≤n cardinality Eq-head otherwise bails the
            // whole pass `unsupported` at the first occurrence (apply_head:4474), so
            // any SHIF/SRIQ giant (9724: 674 eq-heads) never even completes the
            // forward pass. card_defer instead marks the cardinality anchor
            // INSUFFICIENT (sound — routes those concepts to the per-node card-split
            // verify) and lets the deterministic bulk certify. Required for the
            // cardinality throughput giants.
            ("KM_HT_QO_CARD", "1"),
            // KM_HT_QO_INVCHAIN / INVONEWAY: compose the one-way and chain-consumed
            // inverse bridges too (not just the single-role-body ones), so an ont
            // whose few inverse bridges are all composable reaches ZERO residual
            // bridges and the forward closure becomes complete. KM_HT_QO_GFCERT then
            // lets the certify-only router return that CLEAN global-forward closure
            // (sound+complete by construction; defers otherwise). Together these
            // recover 7581 (4 bridges → 0 residual, certifies ~18s) which the bare
            // certify-only kpset path defers to a CB timeout. Composition is a
            // semantics-preserving resolvent (compose_inverse), and GFCERT only
            // answers when global_fwd is fully clean — so no unsound/incomplete risk.
            ("KM_HT_QO_INVCHAIN", "1"),
            ("KM_HT_QO_INVONEWAY", "1"),
            ("KM_HT_QO_GFCERT", "1"),
            ("KM_HT_QO_CERTIFY_ONLY", "1"),
        ] {
            cmd.env(k, v);
        }
    }
    if shoq_candidate {
        // Activate the nominal o-rule + cardinality rules for the SHOQ route, and
        // force SINGLE-THREADED classify. KM_HT_NOMINALS makes run_json's nominal
        // path fire (set_nominals + set_number); KM_HT_QMERGE enables the qualified
        // ≤n merge and the ≥n recognition head. KM_HT_PAR=1 is REQUIRED: the
        // parallel per-concept classify is UNSOUND with the nominal o-rule (nominal
        // merges are global state; parallel workers race -> false-UNSAT, e.g. 10908
        // collapses to 86 of 6001 subs at PAR=8 but is gold-exact single-threaded).
        // These onts classify in <1s to a few seconds single-threaded, so no
        // parallelism is needed. Validated on ws: 10908 6001/6001 (0.22s), 15672
        // 142/142 (3s). Explicit env overrides win.
        for (k, v) in [
            ("KM_HT_NOMINALS", "1"),
            ("KM_HT_QMERGE", "1"),
            ("KM_HT_PAR", "1"),
        ] {
            if std::env::var_os(k).is_none() {
                cmd.env(k, v);
            }
        }
    }
    if no_blocking_shoiq_candidate {
        for (k, v) in [
            ("KM_HT_FORCE", "1"),
            ("KM_HT_NOMINALS", "1"),
            ("KM_HT_QMERGE", "1"),
            ("KM_HT_PAR", "1"),
            ("KM_HT_BLOCK", "3"),
            ("KM_HT_CERT_NO_BLOCKING", "1"),
        ] {
            if std::env::var_os(k).is_none() {
                cmd.env(k, v);
            }
        }
    }
    if card_candidate {
        // KM_HT_FORCE bypasses run_json's `number` in-fragment gate so the SHQ ont
        // reaches the fast Ht; the worker installs the first-class `card_defs` from
        // the TInput (independent of env) and the `≥n`/`≤n` rules fire instead of
        // the clausal Eq-merge. KM_HT_QMERGE is NOT set — the card rules replace it.
        // Single-threaded by default: `classify_parallel` IS now sound with card +
        // nominals (it re-installs `card_defs`/`nom_set` per worker), but the
        // per-concept card+nominal classify is heavy (ore_ont_9540: 86 nominals, 50
        // tests, ~18 GB, times out even all-cores) and all-cores here would
        // oversubscribe a concurrent sweep, so leave it serial; set KM_HT_PAR to opt
        // into the parallel card classify.
        for (k, v) in [
            ("KM_HT_FORCE", "1"),
            ("KM_HT_CARD", "1"),
            ("KM_HT_PAR", "1"),
        ] {
            if std::env::var_os(k).is_none() {
                cmd.env(k, v);
            }
        }
        // Propagation-based ≤n RECOGNITION (KM_HT_CARD_RECOG): replaces the
        // frontend's per-node `⊤→Q∨NQ` excluded middle (which branches on every
        // node × every cardinality definer -> disjunction non-convergence) with a
        // deterministic count at saturation (card_recog_step + filler_impossible).
        // When enabled, also activate the SHIQ non-shared-successor ∀ handling
        // (KM_HT_QO_SHIQ) and Konclude optimized blocking (mode 5) that keep the
        // recognition convergent and preserve inverse semantics for the separately
        // certified number-role fragment. Closes the small SHIQ cardinality giants
        // (10019 162/162, 12107 116/116, gold-exact vs the HermiT transitive
        // closure). Scoped to the card route only; recognition itself is never
        // treated as an inverse/cardinality soundness certificate.
        if card_recog {
            for (k, v) in [("KM_HT_QO_SHIQ", "1"), ("KM_HT_BLOCK", "5")] {
                if std::env::var_os(k).is_none() {
                    cmd.env(k, v);
                }
            }
        }
    }
    // Production HT search discipline (validated on the live ∀+⊔ disjunction
    // family, ore_ont_5303): EAGER model folding + NEGTRIED (HermiT
    // startNextChoice) + ORD=1 (least-failing-first disjunct order). Together
    // these turn 5303 from a timeout into a sound+complete classification in
    // ~20s single-threaded (the inverted-index subset blocking is already the
    // default). Each is set only when not already specified in the environment,
    // so explicit overrides (e.g. for A/B testing) still win.
    // INCRBLOCK2: incremental subset blocking — re-evaluate only the changed node
    // suffix per saturation pass instead of rescanning every node. Result-identical
    // to the default full subset scan (validated byte-for-byte on the family); it
    // cut blocking from ~65% to ~23% of the per-test wall (5303 standalone 54s→25s).
    // INCROBLIG: incremental ∃-obligation processing — a pass scans only the
    // obligations of currently-unblocked, not-yet-discharged nodes instead of every
    // accumulated obligation. Result-identical to the flat scan; on 5303 it cut the
    // obligation loop 11x (240M→3M iterations), standalone 25s→10s single-threaded.
    // WITREUSE: a named concept carried by any node in a completed phase-1 model
    // already has a satisfiability witness. Reuse that node's label as the
    // concept's candidate subsumer set; phase 2 still confirms every retained
    // candidate. MODELPRUNE: every satisfiable A∧¬B phase-2 model witnesses all
    // concepts absent from its root label as non-subsumers and removes them from
    // A's remaining candidate set. Both preserve the exhaustive classifier's
    // result and only reduce independent SAT calls. The parallel classifier
    // already performs model-based candidate pruning internally and does not use
    // these sequential, order-dependent caches, so the flags affect only serial
    // workers.
    for (k, v) in [
        ("KM_HT_EAGER", "1"),
        ("KM_HT_NEGTRIED", "1"),
        ("KM_HT_ORD", "1"),
        ("KM_HT_INCRBLOCK2", "1"),
        ("KM_HT_INCROBLIG", "1"),
        ("KM_HT_WITREUSE", "1"),
        ("KM_HT_MODELPRUNE", "1"),
    ] {
        if std::env::var_os(k).is_none() {
            cmd.env(k, v);
        }
    }
    // Parallelise the HT racer's per-concept SAT tests (KM_HT_PAR). The racer is
    // `nice`'d, so on ontologies CB wins these threads simply fill idle cores and
    // yield to CB; on the disjunction-family / central-blowup onts where CB never
    // finishes, the parallelism is what brings HT in under budget (5303: ~23s
    // single-threaded → ~10s). Default to the available core count, except for
    // very large clause sets where measured replication cost makes eight workers
    // faster and smaller than sixteen; explicit KM_HT_PAR wins.
    // NB shoq_candidate forces KM_HT_PAR=1 above (parallel classify is unsound with
    // the nominal o-rule); do not override it back to all-cores here.
    if std::env::var_os("KM_HT_PAR").is_none()
        && !shoq_candidate
        && !no_blocking_shoiq_candidate
        && !card_candidate
    {
        cmd.env(
            "KM_HT_PAR",
            ordinary_ht_workers(tin.clauses.len(), avail_cpus()).to_string(),
        );
    }
    if cfg.ht_qo {
        // QuasiOrderClassification: non-branching park-saturation + residual SAT
        // tests. Contrapositives of clash clauses (A∧B=>⊥ ⇒ A=>¬B) feed unit
        // propagation inside the park fixpoint. Default OFF (opt-in via
        // KM_HT_QO): validation found it a strict -2 regression with no
        // recoveries (see config.rs / project_km_qo_deadend). Kept for the record.
        cmd.env("KM_HT_QO", "1").env("KM_HT_CONTRA", "1");
    }
    Some(PreparedHt {
        cmd,
        tin,
        out_path,
        short_race: shoq_candidate
            || no_blocking_shoiq_candidate
            || qo_candidate
            || card_candidate
            || bridge_candidate,
        bridge_candidate,
        bridge_exclusive,
        cb_first_structural_source,
        proxy_abox_certificate,
        bridge_answer_marker,
    })
}

impl PreparedHt {
    fn launch(self) -> Option<(
        Child,
        super::tmpfile::TempPath,
        bool,
        Option<usize>,
        bool,
        bool,
        Option<ProxyAboxCertificate>,
        Option<super::tmpfile::TempPath>,
    )> {
        let PreparedHt {
            mut cmd,
            tin,
            out_path,
            short_race,
            bridge_candidate,
            bridge_exclusive,
            cb_first_structural_source: _,
            proxy_abox_certificate,
            bridge_answer_marker,
        } = self;
        if std::env::var_os("KM_EXPORT_MODEL_ACTIVE").is_some() {
            let mut model_out = out_path.path().as_os_str().to_os_string();
            model_out.push(".model");
            cmd.env("KM_WORKER_MODEL_OUT", model_out);
        }
        crate::mem::release_code_pages();
        let mut child = cmd.spawn().ok()?;
        if let Some(stderr) = child.stderr.take() {
            forward_ht_worker_errors(stderr);
        }
        let stdin = child.stdin.take()?;
        let typed_nominal_exclusive = typed_nominal_bridge_exclusive(&tin, bridge_exclusive);
        let bridge_queries = bridge_candidate.then_some(tin.queries.len());
        thread::spawn(move || {
            let mut w = std::io::BufWriter::with_capacity(1 << 20, stdin);
            let _ = serde_json::to_writer(&mut w, &tin);
            let _ = w.flush();
            // The TInput is the largest transient this process holds while the
            // worker runs, and it is dead once the pipe has drained. The
            // callers' trim runs before this write finishes, so release it here
            // exactly as `spawn_tableau` does.
            drop(w);
            drop(tin);
            release_transient_heap();
        });
        // The third element gates the SHORT race budget: true for the fast certify-or-
        // defer arms (SHOQ fast-Ht AND the QO hybrid). Both emit an answer ONLY when
        // they soundly+completely certify (CERTIFY_ONLY), so harvesting that answer as
        // soon as it is ready — instead of waiting out the full ht_budget_s for a doomed
        // CB — is monotone-safe (CB is still preferred whenever CB finishes first). The
        // QO arm certifies 7581 in ~17s but the old full-budget path never harvested it
        // within the 120-240s wall, so 7581 timed out despite a ready sound answer.
        // card_candidate joins the SHORT-race arms: the first-class card rules + o-rule
        // are a complete decision procedure for the SHQ/SHOQ fragment and fold quickly
        // (9540: 64 nodes, <1s), so harvest the answer after the short budget instead of
        // waiting out the doomed CB for the full ht_budget_s (which on a 240s sweep gives
        // the card arm only a 15s window). CB-preference is preserved: `take_cb` is
        // checked every loop iteration, so a card ont CB solves fast still goes to CB.
        Some((
            child,
            out_path,
            short_race,
            bridge_queries,
            // Whether KM_HT_BRIDGE_ONLY was set on this worker: only then does the
            // race scheduler's instant (0 s) trigger-absorb harvest apply — any
            // other worker can answer from a non-bridge arm without the bridge's
            // complete-answer-or-defer guarantee.
            bridge_exclusive,
            // Only the native bridge consumes this exact typed ABox channel.  The
            // scheduler uses the conjunction with bridge exclusivity to prevent a
            // speculative multi-threaded CB fallback from starving that serial,
            // certified worker without ever making the bridge authoritative.
            typed_nominal_exclusive,
            proxy_abox_certificate,
            bridge_answer_marker,
        ))
    }
}

/// Drain a race HT worker's piped stderr (piped only under `KM_TIMING`) and
/// repeat its error lines, so a decline names its reason in the timing trace
/// (`tableau error: konclude_ht bridge defer: <gate>`). Every other line is
/// dropped, exactly as the null stderr dropped it. Diagnostic only: the
/// thread never touches the worker's answer or exit status.
fn forward_ht_worker_errors(stderr: std::process::ChildStderr) {
    thread::spawn(move || {
        for line in BufReader::new(stderr).lines().map_while(Result::ok) {
            if line.starts_with("tableau error:")
                || line.contains("bridge defer")
                || line.starts_with("BRIDGE-")
                || line.starts_with("SAT-")
                || line.starts_with("SATEXP-")
            {
                eprintln!("KM_TIMING race: HT worker reported: {line}");
            }
        }
    });
}

/// Read a finished HT worker's taxonomy, applying the proxy ABox certificate
/// exactly as the race does. `None` when the output is missing, malformed, or
/// rejected by the certificate.
fn read_ht_answer(p: &Path, proxy_abox_certificate: Option<&ProxyAboxCertificate>) -> Option<EngineOut> {
    let mut probe = BufReader::new(File::open(p).ok()?);
    if crate::json_io::is_elc_output_binary(probe.fill_buf().ok()?) {
        // The producer enables compact output only when no proxy
        // certificate rewrite is required. Fail closed if a future
        // caller violates that transport contract.
        if proxy_abox_certificate.is_some() {
            return None;
        }
        // HT compact output lists only subjects with a superclass.
        return super::parse_out_path(p).ok().map(ht_pair_form);
    }
    // Whole-file read plus slice parse: the same value as the streaming
    // reader, without its per-byte `IoRead` cost on large answers.
    let bytes = std::fs::read(p).ok()?;
    let mut output = serde_json::from_slice::<TOutput>(&bytes).ok()?;
    drop(bytes);
    if proxy_abox_certificate
        .is_some_and(|certificate| !proxy_abox_certificate_accepts(certificate, &output))
    {
        return None;
    }
    if let Some(certificate) = proxy_abox_certificate {
        proxy_abox_filter_output(certificate, &mut output);
    }
    let mut out = tableau_to_out(output);
    out.worker_model_path = super::model_export::worker_model_sidecar_if_exists(p);
    Some(out)
}

/// The HT-first worker of `race_cb_vs_ht`, started early: while the in-process
/// CB engine runs its short budget, so a bridge answer that arrives in
/// milliseconds is not held behind that budget.
///
/// Only a worker the race itself would run in its HT-first phase is started
/// (same `ht_first_deadline`, typed-nominal exclusion and acceptance rule),
/// and only an answer that phase would accept at once is returned. Every
/// answer this can publish is therefore one the race publishes when the
/// in-process engine overruns; a defer, a crash or a non-accepted answer
/// leaves the in-process engine and the unchanged race to decide.
pub struct HtFirstProbe {
    child: Child,
    out: super::tmpfile::TempPath,
    proxy: Option<ProxyAboxCertificate>,
    marker: Option<super::tmpfile::TempPath>,
    budget: f64,
    trigger_absorb: bool,
    fast_certify: bool,
    shoq_budget_s: f64,
    ht_budget_s: f64,
    cap_bytes: u64,
    finished: bool,
}

pub enum HtFirstProbeState {
    Running,
    Accepted(EngineOut),
    NoAnswer,
}

impl HtFirstProbe {
    pub fn spawn(
        cfg: &Config,
        clauses_path: &Path,
        named: &std::collections::HashSet<String>,
        mode: &str,
    ) -> Option<HtFirstProbe> {
        if mode == "race" || ht_first_deadline().is_none() {
            return None;
        }
        let prepared = prepare_ht(cfg, clauses_path, named)?;
        let trigger_absorb = std::env::var_os("KM_TRIGGER_ABSORB").is_some();
        let budget = ht_acceptance_budget(
            trigger_absorb,
            prepared.bridge_exclusive,
            prepared.short_race,
            cfg.shoq_budget_s,
            cfg.ht_budget_s,
        );
        let typed_nominal_exclusive =
            typed_nominal_bridge_exclusive(&prepared.tin, prepared.bridge_exclusive);
        if (typed_nominal_exclusive && prepared.cb_first_structural_source)
            || !(budget == 0.0
                || prepared.bridge_answer_marker.is_some()
                || prepared.proxy_abox_certificate.is_some())
        {
            return None;
        }
        let (child, out, fast_certify, _, _bridge_exclusive, _typed_nominal_exclusive, proxy, marker) =
            prepared.launch()?;
        Some(HtFirstProbe {
            child,
            out,
            proxy,
            marker,
            budget,
            trigger_absorb,
            fast_certify,
            shoq_budget_s: cfg.shoq_budget_s,
            ht_budget_s: cfg.ht_budget_s,
            cap_bytes: engine_run::ht_memory_cap_bytes(),
            finished: false,
        })
    }

    pub fn bridge_answered(&self) -> bool {
        self.marker
            .as_ref()
            .is_some_and(|marker| std::fs::read(marker.path()).is_ok_and(|b| b == b"bridge"))
    }

    pub fn poll(&mut self) -> HtFirstProbeState {
        if self.finished {
            return HtFirstProbeState::NoAnswer;
        }
        match self.child.try_wait() {
            Ok(None) => {
                if engine_run::read_rss(self.child.id()).is_some_and(|rss| rss > self.cap_bytes) {
                    self.stop();
                    return HtFirstProbeState::NoAnswer;
                }
                HtFirstProbeState::Running
            }
            Ok(Some(status)) => {
                self.finished = true;
                if !status.success() {
                    return HtFirstProbeState::NoAnswer;
                }
                let Some(answer) = read_ht_answer(self.out.path(), self.proxy.as_ref()) else {
                    return HtFirstProbeState::NoAnswer;
                };
                let mut budget = self.budget;
                if self.marker.as_ref().is_some_and(|marker| {
                    std::fs::read(marker.path()).is_ok_and(|b| b == b"bridge")
                }) {
                    budget = ht_acceptance_budget(
                        self.trigger_absorb,
                        true,
                        self.fast_certify,
                        self.shoq_budget_s,
                        self.ht_budget_s,
                    );
                }
                if budget == 0.0 || self.proxy.is_some() {
                    HtFirstProbeState::Accepted(answer)
                } else {
                    HtFirstProbeState::NoAnswer
                }
            }
            Err(_) => {
                self.stop();
                HtFirstProbeState::NoAnswer
            }
        }
    }

    /// Kill and reap the worker (no-op once it has exited).
    pub fn stop(&mut self) {
        if !self.finished {
            let _ = self.child.kill();
            let _ = self.child.wait();
            self.finished = true;
        }
    }
}

impl Drop for HtFirstProbe {
    fn drop(&mut self) {
        self.stop();
    }
}

/// Whether a worker was terminated by SIGABRT (Rust's response to an
/// allocation failure) rather than exiting with a status of its own.
#[cfg(unix)]
fn worker_aborted(status: &std::process::ExitStatus) -> bool {
    use std::os::unix::process::ExitStatusExt;
    status.signal() == Some(6)
}

/// Other platforms report no signal number: no exit counts as an abort.
#[cfg(not(unix))]
fn worker_aborted(_status: &std::process::ExitStatus) -> bool {
    false
}

/// Run exactly the selected HT mechanism. Unlike `race_cb_vs_ht`, this starts
/// no CB thread and has no fallback: a structural gate failure or a
/// certify-only defer is reported as out-of-fragment to the caller.
pub fn run_ht_only(
    cfg: &Config,
    clauses_path: &Path,
    named: &std::collections::HashSet<String>,
) -> Result<EngineOut, OrchestrateError> {
    let Some(prepared) = prepare_ht(cfg, clauses_path, named) else {
        return Err(OrchestrateError::OutOfFragment(
            "ontology is outside the selected HT mechanism's structural gate".into(),
        ));
    };
    let bypass_drops = forced_ht_bypass_drops(&prepared.tin);
    let Some((mut child, mut out_path, _, _, _, _, mut proxy_abox_certificate, _)) = prepared.launch()
    else {
        return Err(OrchestrateError::OutOfFragment(
            "ontology is outside the selected HT mechanism's structural gate".into(),
        ));
    };
    release_transient_heap();
    let mut status = child.wait()?;
    // A worker that aborted (SIGABRT: a failed allocation under strict
    // overcommit, observed about once in eight runs on ore_ont_7345 on a
    // loaded host) produced no answer and says nothing about the ontology.
    // The worker is deterministic, so rerun it once instead of deferring to
    // a route that may not publish a complete answer.  A deterministic abort
    // reproduces and still defers below.
    if worker_aborted(&status) {
        if std::env::var_os("KM_TIMING").is_some() {
            eprintln!("KM_TIMING selected HT worker aborted (signal); retrying once");
        }
        drop(out_path);
        let Some((retry_child, retry_out, _, _, _, _, retry_proxy, _)) =
            spawn_ht(cfg, clauses_path, named)
        else {
            return Err(OrchestrateError::OutOfFragment(
                "ontology is outside the selected HT mechanism's structural gate".into(),
            ));
        };
        child = retry_child;
        out_path = retry_out;
        proxy_abox_certificate = retry_proxy;
        status = child.wait()?;
    }
    if !status.success() {
        return Err(OrchestrateError::OutOfFragment(format!(
            "selected HT mechanism deferred (worker exit {})",
            crate::orchestrate::engine_run::exit_status_code(&status)
        )));
    }
    let mut probe = BufReader::new(File::open(out_path.path())?);
    if crate::json_io::is_elc_output_binary(probe.fill_buf()?) {
        if proxy_abox_certificate.is_some() {
            return Err(OrchestrateError::OutOfFragment(
                "compact native output cannot bypass proxy ABox verification".into()));
        }
        let mut out = ht_pair_form(super::parse_out_path(out_path.path())?);
        out.dropped += bypass_drops;
        return Ok(out);
    }
    let output = std::fs::read(out_path.path())?;
    let mut parsed: TOutput = serde_json::from_slice(&output).map_err(|error| {
        OrchestrateError::Worker {
            bin: "tableau/ht".into(),
            code: 0,
            stderr: format!("successful worker emitted no valid taxonomy: {error}"),
        }
    })?;
    drop(output);
    if proxy_abox_certificate
        .as_ref()
        .is_some_and(|certificate| !proxy_abox_certificate_accepts(certificate, &parsed))
    {
        return Err(OrchestrateError::OutOfFragment(
            "proxy ABox consistency certificate failed".into(),
        ));
    }
    if let Some(certificate) = &proxy_abox_certificate {
        proxy_abox_filter_output(certificate, &mut parsed);
    }
    let mut out = tableau_to_out(parsed);
    out.dropped += bypass_drops;
    out.worker_model_path = super::model_export::worker_model_sidecar_if_exists(out_path.path());
    Ok(out)
}

/// Run the narrowly routed SHOQ worker in this process.
///
/// The automatic high-unqualified-cardinality route has already selected an
/// isolated, complete SHOQ mechanism.  Reusing the typed frontend value here
/// avoids rereading it and avoids retaining a second Rust process while the
/// tableau classifies.  The converter, structural checks, worker flags, JSON
/// wire decoder, and output decoder are deliberately the same as `spawn_ht`;
/// this changes only the hand-off schedule, not the derived taxonomy.
pub fn run_ht_shoq_in_process(
    cfg: &Config,
    mut frontend: JInput,
    named: &std::collections::HashSet<String>,
) -> Result<EngineOut, OrchestrateError> {
    if std::env::var_os("KM_DISJOINT_UNION_ABOX_CONSISTENT").is_some() {
        frontend.nominal_abox = crate::json_io::NominalAboxMeta::default();
    }
    let JInput {
        clauses,
        rbox,
        cardinalities,
        definers,
        source_axioms,
        nominal_abox,
        rules,
        data_roles,
        ..
    } = frontend;
    let view =
        native_nominal_bridge_clauses(&clauses, &nominal_abox, &definers, false, !rules.is_empty());
    let mut tin = cb_to_ht::convert(
        &view,
        Some(rbox.as_slice()),
        named,
        &cardinalities,
        &definers,
        &source_axioms,
        std::env::var_os("KM_NO_HT_CARD").is_none(),
        &[],
        false,
    );
    cb_to_ht::attach_data_roles(&mut tin, &data_roles);
    if !cb_to_ht::install_nominal_abox_with_same(&mut tin, &nominal_abox, false) {
        return Err(OrchestrateError::OutOfFragment(
            "SHOQ typed ABox conversion was incomplete".into(),
        ));
    }
    let card_recog = std::env::var_os("KM_NO_HT_CARD_RECOG").is_none();
    let card_candidate = card_candidate_from(&tin, cfg.ht_card, card_recog, has_datatype(&clauses));
    let shoq_candidate = cfg.ht_shoq
        && !card_candidate
        && tin.dropped == 0
        && tin.fenced.is_empty()
        && !tin.nominals.is_empty()
        && tin.native_abox.complete
        && !has_datatype(&clauses);
    if !shoq_candidate {
        return Err(OrchestrateError::OutOfFragment(
            "ontology is outside the selected SHOQ mechanism's structural gate".into(),
        ));
    }

    drop(view);
    drop(clauses);
    // The converter consumed the typed side data by reference and `tin` now
    // owns everything the classifier reads. Release the frontend-owned copies
    // here instead of holding them, unread, under the classification peak.
    drop((
        rbox,
        cardinalities,
        definers,
        source_axioms,
        nominal_abox,
        rules,
    ));
    release_transient_heap();

    let _guard = crate::routing::EnvironmentGuard::capture();
    for (key, value) in [
        ("KM_HT", "1"),
        ("KM_HT_NOMINALS", "1"),
        ("KM_HT_QMERGE", "1"),
        ("KM_HT_PAR", "1"),
        ("KM_HT_EAGER", "1"),
        ("KM_HT_NEGTRIED", "1"),
        ("KM_HT_ORD", "1"),
        ("KM_HT_INCRBLOCK2", "1"),
        ("KM_HT_INCROBLIG", "1"),
        ("KM_HT_WITREUSE", "1"),
        ("KM_HT_MODELPRUNE", "1"),
    ] {
        if std::env::var_os(key).is_none() {
            std::env::set_var(key, value);
        }
    }
    let result = crate::tableau::run_producer_input_typed(tin).map_err(|error| {
        OrchestrateError::OutOfFragment(format!("selected SHOQ mechanism deferred ({error})"))
    })?;
    let mut out = tableau_to_out(TOutput {
        consistent: result.consistent,
        subsumptions: result.subsumptions,
        unsatisfiable: result.unsatisfiable,
    });
    out.worker_model_payload = super::model_export::take_inproc_worker_payload().map(Arc::new);
    Ok(out)
}

/// Run the selected clause-only general hypertableau in this process. The
/// conversion and worker flags are the same as the isolated `KM_HT_ONLY=general`
/// worker. In particular, this route deliberately keeps its clause-only view:
/// it does not install the native ABox or any specialist side channel.
pub fn run_ht_general_in_process(
    frontend: JInput,
    named: &std::collections::HashSet<String>,
) -> Result<EngineOut, OrchestrateError> {
    let JInput {
        clauses,
        rbox,
        cardinalities,
        definers,
        source_axioms,
        nominal_abox,
        rules,
        data_roles,
        ..
    } = frontend;
    if !rules.is_empty() {
        return Err(OrchestrateError::OutOfFragment(
            "general HT route received rules".into(),
        ));
    }
    let view = native_nominal_bridge_clauses(&clauses, &nominal_abox, &definers, false, false);
    let mut tin = cb_to_ht::convert(
        &view,
        Some(rbox.as_slice()),
        named,
        &cardinalities,
        &definers,
        &source_axioms,
        false,
        &[],
        false,
    );
    cb_to_ht::attach_data_roles(&mut tin, &data_roles);
    drop(view);
    drop(clauses);
    // The converter consumed the typed side data by reference and `tin` now
    // owns everything the classifier reads. Release the frontend-owned copies
    // here instead of holding them, unread, under the classification peak.
    drop((
        rbox,
        cardinalities,
        definers,
        source_axioms,
        nominal_abox,
        rules,
    ));
    release_transient_heap();
    let _guard = crate::routing::EnvironmentGuard::capture();
    for (key, value) in [
        ("KM_HT", "1"),
        ("KM_HT_EAGER", "1"),
        ("KM_HT_NEGTRIED", "1"),
        ("KM_HT_ORD", "1"),
        ("KM_HT_INCRBLOCK2", "1"),
        ("KM_HT_INCROBLIG", "1"),
        ("KM_HT_WITREUSE", "1"),
        ("KM_HT_MODELPRUNE", "1"),
    ] {
        if std::env::var_os(key).is_none() {
            std::env::set_var(key, value);
        }
    }
    if std::env::var_os("KM_HT_PAR").is_none() {
        std::env::set_var(
            "KM_HT_PAR",
            ordinary_ht_workers(tin.clauses.len(), avail_cpus()).to_string(),
        );
    }
    let bypass_drops = forced_ht_bypass_drops(&tin);
    let result = crate::tableau::run_producer_input_typed(tin).map_err(|error| {
        OrchestrateError::OutOfFragment(format!("selected general HT mechanism deferred ({error})"))
    })?;
    let mut out = tableau_to_out(TOutput {
        consistent: result.consistent,
        subsumptions: result.subsumptions,
        unsatisfiable: result.unsatisfiable,
    });
    out.dropped += bypass_drops;
    out.worker_model_payload = super::model_export::take_inproc_worker_payload().map(Arc::new);
    Ok(out)
}

/// Run the exact native completion bridge over the typed frontend payload in
/// this process. This mirrors the isolated `KM_HT_ONLY=bridge` conversion and
/// its complete-answer-or-defer publication gate; only the JSON pipe and
/// worker process boundary are removed.
pub fn run_ht_bridge_in_process(
    frontend: JInput,
    named: &std::collections::HashSet<String>,
) -> Result<EngineOut, OrchestrateError> {
    // Anytime mode: register the input (a no-op unless asked for).
    let anytime_input = super::anytime::register_input(&frontend, true);
    let anytime_tbox_only = anytime_input.is_some() && super::anytime::input_is_tbox_only(&frontend);
    let JInput {
        clauses,
        rbox,
        cardinalities,
        definers,
        source_axioms,
        source_axioms_complete,
        nominal_abox,
        rules,
        data_roles,
        ..
    } = frontend;
    let allow_native_rules =
        !rules.is_empty() && std::env::var_os("KM_NO_NATIVE_BRIDGE_RULES").is_none();
    if !rules.is_empty() && !allow_native_rules {
        return Err(OrchestrateError::OutOfFragment(
            "native HT bridge received rules (KM_NO_NATIVE_BRIDGE_RULES set)".into(),
        ));
    }
    let normalized_rule_abox = if allow_native_rules {
        let Some(norm) = cb_to_ht::nominal_abox_for_native_rules(&nominal_abox) else {
            return Err(OrchestrateError::OutOfFragment(
                "native HT bridge rule ABox coverage certificate was incomplete".into(),
            ));
        };
        Some(norm)
    } else {
        None
    };
    let clause_view_abox = normalized_rule_abox.as_ref().unwrap_or(&nominal_abox);
    let view = native_nominal_bridge_clauses(
        &clauses,
        clause_view_abox,
        &definers,
        allow_native_rules
            || (std::env::var_os("KM_NOMINALS").is_some()
                && std::env::var_os("KM_TRIGGER_ABSORB").is_some())
            || !nominal_abox.same.is_empty(),
        false,
    );
    let mut tin = cb_to_ht::convert(
        &view,
        Some(rbox.as_slice()),
        named,
        &cardinalities,
        &definers,
        &source_axioms,
        std::env::var_os("KM_NO_HT_CARD").is_none(),
        &[],
        false,
    );
    cb_to_ht::attach_data_roles(&mut tin, &data_roles);
    tin.source_axioms_complete = source_axioms_complete || !tin.source_axioms.is_empty();
    if !cb_to_ht::install_nominal_abox_with_rules(
        &mut tin,
        &nominal_abox,
        &rules,
        &data_roles,
        true,
        allow_native_rules,
    ) {
        return Err(OrchestrateError::OutOfFragment(
            "native HT bridge ABox/rule conversion was incomplete".into(),
        ));
    }
    if let Some(id) = &anytime_input {
        tin.anytime_input = Some(id.to_string());
        tin.anytime_faithful = anytime_tbox_only && view.len() == clauses.len();
    }
    // Same condition as the bridge itself: without KM_TRIGGER_ABSORB it rebuilds
    // the terminology from the clauses, and the source-only admissions are void.
    let source_tbox = std::env::var_os("KM_TRIGGER_ABSORB").is_some()
        && tin.has_complete_source_axioms()
        && std::env::var_os("KM_NO_SOURCE_TBOX").is_none();
    if let Some(path) = std::env::var_os("KM_DUMP_TIN") {
        if let Ok(bytes) = serde_json::to_vec(&tin) {
            let _ = std::fs::write(path, bytes);
        }
    }
    if !bridge_candidate_from(&tin, true, source_tbox) {
        return Err(OrchestrateError::OutOfFragment(
            "ontology is outside the native HT bridge certificate".into(),
        ));
    }
    drop(view);
    drop(clauses);
    // The converter consumed the typed side data by reference and `tin` now
    // owns everything the classifier reads. Release the frontend-owned copies
    // here instead of holding them, unread, under the classification peak.
    drop((
        rbox,
        cardinalities,
        definers,
        source_axioms,
        nominal_abox,
        rules,
    ));
    release_transient_heap();

    let _guard = crate::routing::EnvironmentGuard::capture();
    for (key, value) in [
        ("KM_HT", "1"),
        ("KM_HT_BRIDGE", "1"),
        ("KM_HT_BRIDGE_ONLY", "1"),
        ("KM_HT_EAGER", "1"),
        ("KM_HT_NEGTRIED", "1"),
        ("KM_HT_ORD", "1"),
        ("KM_HT_INCRBLOCK2", "1"),
        ("KM_HT_INCROBLIG", "1"),
        ("KM_HT_WITREUSE", "1"),
        ("KM_HT_MODELPRUNE", "1"),
    ] {
        if std::env::var_os(key).is_none() {
            std::env::set_var(key, value);
        }
    }
    let result = crate::tableau::run_bridge_producer_input_typed(tin).map_err(|error| {
        OrchestrateError::OutOfFragment(format!("selected native HT bridge deferred ({error})"))
    })?;
    let mut out = tableau_to_out(TOutput {
        consistent: result.consistent,
        subsumptions: result.subsumptions,
        unsatisfiable: result.unsatisfiable,
    });
    out.worker_model_payload = super::model_export::take_inproc_worker_payload().map(Arc::new);
    Ok(out)
}

/// Bounded variant used by fail-open preprocessing probes. A timeout,
/// structural refusal, or worker defer returns `Ok(None)` after reaping the
/// exact child PID; no partial output can become a classification.
pub fn run_ht_only_bounded(
    cfg: &Config,
    clauses_path: &Path,
    named: &std::collections::HashSet<String>,
    budget: Duration,
) -> Result<Option<EngineOut>, OrchestrateError> {
    run_ht_only_bounded_from(cfg, clauses_path, named, budget, None)
}

/// [`run_ht_only_bounded`] whose budget is charged from `charged_from`
/// (the caller's attempt start) instead of from the worker spawn, so input
/// conversion counts against the same wall-clock bound.
pub fn run_ht_only_until(
    cfg: &Config,
    clauses_path: &Path,
    named: &std::collections::HashSet<String>,
    deadline: Instant,
) -> Result<Option<EngineOut>, OrchestrateError> {
    run_ht_only_until_with_input(cfg, clauses_path, named, deadline, None)
}

pub fn run_ht_only_until_with_input(
    cfg: &Config,
    clauses_path: &Path,
    named: &std::collections::HashSet<String>,
    deadline: Instant,
    cached_input: Option<JInput>,
) -> Result<Option<EngineOut>, OrchestrateError> {
    let now = Instant::now();
    run_ht_only_bounded_from_with_input(
        cfg,
        clauses_path,
        named,
        deadline.saturating_duration_since(now),
        Some(now),
        cached_input,
    )
}

fn run_ht_only_bounded_from(
    cfg: &Config,
    clauses_path: &Path,
    named: &std::collections::HashSet<String>,
    budget: Duration,
    charged_from: Option<Instant>,
) -> Result<Option<EngineOut>, OrchestrateError> {
    run_ht_only_bounded_from_with_input(cfg, clauses_path, named, budget, charged_from, None)
}

fn run_ht_only_bounded_from_with_input(
    cfg: &Config,
    clauses_path: &Path,
    named: &std::collections::HashSet<String>,
    budget: Duration,
    charged_from: Option<Instant>,
    cached_input: Option<JInput>,
) -> Result<Option<EngineOut>, OrchestrateError> {
    let Some((mut child, out_path, _, _, _, _, proxy_abox_certificate, _)) =
        spawn_ht_with_input(cfg, clauses_path, named, cached_input)
    else {
        return Ok(None);
    };
    release_transient_heap();
    let started = charged_from.unwrap_or_else(Instant::now);
    // Block on the worker's pidfd (Linux) so its exit is seen immediately;
    // the 10 ms cadence remains the budget check interval.
    let pidfd = engine_run::open_pidfd(child.id());
    let status = loop {
        if let Some(status) = child.try_wait()? {
            break status;
        }
        if started.elapsed() >= budget {
            let _ = child.kill();
            let _ = child.wait();
            return Ok(None);
        }
        engine_run::wait_for_exit_or_interval(pidfd.as_ref(), Duration::from_millis(10));
    };
    if !status.success() {
        return Ok(None);
    }
    let mut probe = BufReader::new(File::open(out_path.path())?);
    if crate::json_io::is_elc_output_binary(probe.fill_buf()?) {
        if proxy_abox_certificate.is_some() {
            return Err(OrchestrateError::OutOfFragment(
                "compact native output cannot bypass proxy ABox verification".into()));
        }
        return super::parse_out_path(out_path.path()).map(|out| Some(ht_pair_form(out)));
    }
    let output = std::fs::read(out_path.path())?;
    let mut parsed: TOutput = serde_json::from_slice(&output).map_err(|error| {
        OrchestrateError::Worker {
            bin: "tableau/ht".into(),
            code: 0,
            stderr: format!("successful worker emitted no valid taxonomy: {error}"),
        }
    })?;
    drop(output);
    if proxy_abox_certificate
        .as_ref()
        .is_some_and(|certificate| !proxy_abox_certificate_accepts(certificate, &parsed))
    {
        return Ok(None);
    }
    if let Some(certificate) = &proxy_abox_certificate {
        proxy_abox_filter_output(certificate, &mut parsed);
    }
    let mut out = tableau_to_out(parsed);
    out.worker_model_path = super::model_export::worker_model_sidecar_if_exists(out_path.path());
    Ok(Some(out))
}

/// Run the historical label-caching tableau as an isolated mechanism. Its
/// existing structural gate remains authoritative, but CB is never started if
/// the gate declines or the worker fails.
pub fn run_tableau_only(
    cfg: &Config,
    clauses_path: &Path,
    named: &std::collections::HashSet<String>,
) -> Result<EngineOut, OrchestrateError> {
    let Some((mut child, out_path)) = spawn_tableau(cfg, clauses_path, named) else {
        return Err(OrchestrateError::OutOfFragment(
            "ontology is outside the selected tableau mechanism's structural gate".into(),
        ));
    };
    release_transient_heap();
    let status = child.wait()?;
    if !status.success() {
        return Err(OrchestrateError::Worker {
            bin: "tableau".into(),
            code: crate::orchestrate::engine_run::exit_status_code(&status),
            stderr: String::new(),
        });
    }
    let output = std::fs::read(out_path.path())?;
    let parsed: TOutput = serde_json::from_slice(&output)?;
    drop(output);
    let mut out = tableau_to_out(parsed);
    out.worker_model_path = super::model_export::worker_model_sidecar_if_exists(out_path.path());
    Ok(out)
}

/// Reserved engine thread count for the HT race: reduce `KM_THREADS` by one when
/// it is set and > 1, else `avail-1` when unset, else leave unchanged. Reserves
/// one core for the single-threaded HT racer. Port of `_race_cb_vs_ht`'s
/// core-reservation arithmetic. Only applied when HT actually spawned.
fn ht_reserved_threads(cfg: &Config) -> Option<usize> {
    match cfg.threads {
        Some(n) if n > 1 => Some(n - 1),
        Some(n) => Some(n), // n <= 1: unchanged (1 stays 1)
        None => Some(avail_cpus().saturating_sub(1).max(1)),
    }
}

/// The Konclude completion bridge currently executes its KPSet satisfiability
/// jobs synchronously. On very large class sets, letting the speculative CB arm
/// occupy every remaining core starves that serial, certified arm on memory
/// bandwidth. `ore_ont_3215` is the measured boundary case: 54,974 active
/// classes finish in 137 s with one CB competitor thread but exceed 240 s with
/// fifteen, while producing the same gold-exact result.
///
/// A typed-nominal bridge has the same contention pattern below that generic
/// threshold: ORE 10621 has 41,647 active classes, but its exact nominal-aware
/// CB fallback with fifteen threads pushes the shared race to 16.8 GiB and both
/// arms miss the standard limit. Give that fallback one thread whenever the
/// typed channel is complete and the worker is bridge-exclusive. A bridge
/// defer still leaves the exact CB computation running; no answer is accepted
/// without one of the unchanged reasoner certificates.
///
/// This changes only concurrent scheduling. Both reasoners and the fallback/
/// winner rules remain unchanged.
const LARGE_SYNCHRONOUS_BRIDGE_CLASS_COUNT: usize = 50_000;

fn limit_synchronous_bridge_competitor(
    reserved: Option<usize>,
    bridge_class_count: Option<usize>,
    typed_nominal_bridge_exclusive: bool,
) -> Option<usize> {
    if typed_nominal_bridge_exclusive
        || bridge_class_count.is_some_and(|count| count >= LARGE_SYNCHRONOUS_BRIDGE_CLASS_COUNT)
    {
        Some(1)
    } else {
        reserved
    }
}

/// Wall-clock threshold after which a finished HT answer is accepted in
/// fallback mode. Under source-terminology trigger absorption a
/// BRIDGE-EXCLUSIVE worker's answer can only come from the Konclude bridge
/// (sound+complete or no result — `KM_HT_BRIDGE_ONLY` forbids any other arm
/// from answering), so it is harvested the moment it is ready — waiting out
/// CB's fallback budget on a 3215-scale terminology would discard a finished
/// exact closure. The instant harvest is gated on `bridge_exclusive`: a
/// certified worker that also carries a card (or, under manual env
/// combinations, a legacy/specialist) arm can emit an answer that does NOT
/// carry the bridge's complete-answer-or-defer guarantee, and accepting that
/// at 0 s would let it preempt a healthy CB run — those workers keep the
/// fast-certify / full HT budgets. CB is still preferred whenever it
/// finishes: the CB slot is checked before the budget on every loop
/// iteration.
/// `KM_HT_FIRST_S`: run an immediately-accepted HT bridge worker alone for up
/// to this many seconds before starting the speculative CB stack. On one CPU
/// the racing arms otherwise time-share: the certified bridge worker, the CB
/// engine, the plain re-parse and the certified-ELC racer each get a fraction
/// of the core, so a bridge answer that needs 40 s of CPU arrives after
/// 100 s. Schedule only: every answer this can publish is one the race
/// publishes too (the bridge's complete taxonomy, accepted at 0 s), and a
/// defer or the deadline falls back to the unchanged race with CB's full
/// preference window. `0` disables it.
///
/// Default 180 s. On the frozen corpus every solved race whose worker
/// qualifies finished its bridge answer alone within 116 s locally (about
/// 160 s on the benchmark nodes), and HT-first never lost a case CB had won:
/// in each of them the bridge alone was faster than the shared race.
const HT_FIRST_DEFAULT_S: f64 = 180.0;

fn ht_first_deadline() -> Option<Duration> {
    let seconds = std::env::var("KM_HT_FIRST_S")
        .ok()
        .and_then(|v| v.parse::<f64>().ok())
        .unwrap_or(HT_FIRST_DEFAULT_S);
    (seconds > 0.0).then(|| Duration::from_secs_f64(seconds))
}

/// Scheduling evidence only: never substitutes for worker/certificate gates.
fn cb_first_source_candidate(
    source_axioms: &[crate::json_io::SourceAxiomMeta],
    raw_clauses: &[crate::json_io::JClause],
    trigger_absorb: bool,
    source_tbox_disabled: bool,
) -> bool {
    trigger_absorb
        && !source_tbox_disabled
        && !source_axioms.is_empty()
        && source_axioms.iter().all(|axiom| {
            cb_first_concept_nominal_free(&axiom.left)
                && cb_first_concept_nominal_free(&axiom.right)
        })
        && !has_datatype(raw_clauses)
}

fn cb_first_concept_nominal_free(concept: &crate::frontend::syntax::Concept) -> bool {
    use crate::frontend::syntax::Concept;
    match concept {
        Concept::Nominal(_) => false,
        Concept::Not(child)
        | Concept::Exists(_, child)
        | Concept::Forall(_, child)
        | Concept::AtLeast(_, _, child)
        | Concept::AtMost(_, _, child) => cb_first_concept_nominal_free(child),
        Concept::And(children) | Concept::Or(children) => {
            children.iter().all(cb_first_concept_nominal_free)
        }
        Concept::Name(_) | Concept::Top | Concept::Bottom | Concept::HasSelf(_) => true,
    }
}

/// Opt-in solo-CB grace. Invalid, nonfinite, negative and zero values disable it.
fn cb_first_duration(value: Option<&str>) -> Option<Duration> {
    let seconds = value?.parse::<f64>().ok()?;
    if !seconds.is_finite() || seconds <= 0.0 {
        return None;
    }
    Duration::try_from_secs_f64(seconds).ok().filter(|d| !d.is_zero())
}

fn cb_first_eligible(mode: &str, threads: Option<usize>, typed_nominal: bool) -> bool {
    mode == "fallback" && threads == Some(1) && typed_nominal
}

/// Prefer a completed CB answer before creating any worker. Errors stay in
/// the slot for the existing race; error/deadline consumes the launch closure
/// exactly once. The grace clock is independent of CB's preference clock.
fn cb_first_then_launch<T, E, L>(
    slot: &Mutex<Option<Result<T, E>>>,
    event: &engine_run::ArmEvent,
    started: Instant,
    grace: Duration,
    launch: impl FnOnce() -> L,
) -> Result<T, L> {
    loop {
        let seen = event.epoch();
        {
            let mut guard = slot.lock().unwrap();
            match guard.as_ref() {
                Some(Ok(_)) => return Ok(guard.take().unwrap().ok().unwrap()),
                Some(Err(_)) => break,
                None => {}
            }
        }
        let Some(remaining) = grace.checked_sub(started.elapsed()) else {
            break;
        };
        if remaining.is_zero() {
            break;
        }
        event.wait_past(seen, remaining.min(Duration::from_millis(50)));
    }
    Err(launch())
}

fn ht_acceptance_budget(
    trigger_absorb: bool,
    bridge_exclusive: bool,
    fast_certify: bool,
    shoq_budget_s: f64,
    ht_budget_s: f64,
) -> f64 {
    if trigger_absorb && bridge_exclusive {
        0.0
    } else if fast_certify {
        shoq_budget_s.min(ht_budget_s)
    } else {
        ht_budget_s
    }
}

/// Race the CB engine stack against the KM_HT hypertableau. CB is the certified
/// sound+complete engine; HT is sound but incomplete on the live-disjunction
/// fragment, so the win rule is correctness-aware:
///   - "fallback" (default, monotone-safe): CB is preferred whenever it
///     finishes; HT's answer is taken ONLY when CB errors or runs past
///     `KM_HT_BUDGET_S`.
///   - "race" (speed): the first VALID finisher wins.
/// On a non-routable ontology HT never spawns and CB runs alone (no reservation).
/// `engine_run(budget)` runs the CB stack; it starts before the HT input is
/// prepared and reads its engine thread count from the `ThreadBudget` when it
/// spawns its first engine. Port of `_race_cb_vs_ht`.
pub fn race_cb_vs_ht<F>(
    cfg: &Config,
    clauses_path: &Path,
    named: &std::collections::HashSet<String>,
    mode: &str,
    engine_run: F,
) -> Result<EngineOut, OrchestrateError>
where
    F: Fn(ThreadBudget) -> Result<EngineOut, OrchestrateError> + Send + Sync,
{
    // The completion bridge is complete-answer-or-defer. Certified portfolios
    // can therefore run it before allocating their exact CB fallback, avoiding
    // the sum of both process trees when the bridge succeeds. Any rejection,
    // worker error, or honest defer falls through to the unchanged CB
    // mechanism. Named measurement routes do not set this switch.
    if std::env::var_os("KM_HT_BRIDGE_SEQUENTIAL").is_some() {
        let started = Instant::now();
        match run_ht_only(cfg, clauses_path, named) {
            Ok(out) => {
                if std::env::var_os("KM_TIMING").is_some() {
                    eprintln!(
                        "KM_TIMING sequential bridge accepted after {:.2}s",
                        started.elapsed().as_secs_f64()
                    );
                }
                return Ok(out);
            }
            Err(error) => {
                if std::env::var_os("KM_TIMING").is_some() {
                    eprintln!(
                        "KM_TIMING sequential bridge deferred after {:.2}s: {error}",
                        started.elapsed().as_secs_f64()
                    );
                }
                return engine_run(ThreadBudget::ready(cfg.threads));
            }
        }
    }
    // The CB stack starts now, before this thread reads, converts, and
    // serialises the HT worker's input. That preparation was on the critical
    // path of every CB-stack answer (about 1.1 s of parent-only work between
    // the frontend and the first racer on ORE 10032, about 2 s on ORE 4604).
    // The stack's engine thread count is resolved once the HT input is known:
    // a non-routable input keeps the ambient count, a routable one keeps the
    // reservation, and a large synchronous bridge still limits its concurrent
    // CB fallback to one thread. The stack reads the count only when it spawns
    // its first engine, so the racers it starts before that point (the EL
    // certificate worker and the plain frontend probe) no longer wait. Worker
    // set, inputs, answers, and the winner rule are unchanged.
    let budget_cell = ThreadBudget::pending();
    // the CB result, written by the CB thread when it finishes — the analogue of
    // Python's `done` dict (Ok = `done["out"]`, Err = `done["exc"]`). Inspecting
    // it each iteration lets the loop distinguish "CB succeeded" (always prefer)
    // from "CB errored" (wait for HT) without consuming the join handle.
    let cb_slot: Arc<Mutex<Option<Result<EngineOut, OrchestrateError>>>> =
        Arc::new(Mutex::new(None));
    let race_mode = mode.to_string();
    // Completion event shared by the CB thread and the HT worker: the
    // scheduler wakes when either finishes instead of at its next quantum.
    let event = engine_run::ArmEvent::new();
    let timing = std::env::var_os("KM_TIMING").is_some();
    let cb_started = Instant::now();
    // HT-first schedule (see `ht_first_deadline`): the CB stack is held back
    // while a worker whose answer is accepted at once runs alone.
    let ht_first = (race_mode != "race").then(ht_first_deadline).flatten();
    let parent_synth = crate::frontend::synthetic::current();
    let engine_run_ref = &engine_run;
    let result: Result<EngineOut, OrchestrateError> = thread::scope(|s| {
        let mut cb_started_flag = false;
        let mut cb_handle: Option<thread::ScopedJoinHandle<'_, ()>> = None;
        let mut cb_t0: Option<Instant> = None;
        macro_rules! start_cb {
            () => {
                if !cb_started_flag {
                    cb_started_flag = true;
                    let slot = cb_slot.clone();
                    let cb_event = event.clone();
                    let cb_budget = budget_cell.clone();
                    let cb_synth = parent_synth.clone();
                    cb_t0 = Some(Instant::now());
                    cb_handle = Some(s.spawn(move || {
                        let _synth = crate::frontend::synthetic::enter_exact(cb_synth);
                        let r = engine_run_ref(cb_budget);
                        *slot.lock().unwrap() = Some(r);
                        cb_event.notify();
                    }));
                }
            };
        }
        if ht_first.is_none() {
            start_cb!();
        }
        // Whatever happens below, the CB thread must receive its count.
        let budget_guard = budget_cell.resolve_on_drop(cfg.threads);
        let prepared = prepare_ht(cfg, clauses_path, named);
        let cb_first_source = prepared
            .as_ref()
            .is_some_and(|prepared| prepared.cb_first_structural_source);
        let cb_first = cb_first_duration(
            std::env::var("KM_CB_FIRST_TYPED_NOMINAL_S").ok().as_deref(),
        )
        .filter(|_| {
            prepared.as_ref().is_some_and(|prepared| {
                cb_first_eligible(
                    &race_mode,
                    cfg.threads,
                    typed_nominal_bridge_exclusive(&prepared.tin, prepared.bridge_exclusive)
                        || prepared.bridge_exclusive,
                ) && prepared.cb_first_structural_source
            })
        });
        let spawned = match (prepared, cb_first) {
            (Some(prepared), Some(grace)) => {
                // Release the serial CB worker before measuring its solo opportunity.
                // start_cb! is a no-op if the original pre-prepare start already ran;
                // its original cb_t0 continues to govern the later preference budget.
                budget_cell.resolve(Some(1));
                let grace_started = Instant::now();
                start_cb!();
                match cb_first_then_launch(&cb_slot, &event, grace_started, grace, || {
                    prepared.launch()
                }) {
                    Ok(out) => {
                        drop(budget_guard);
                        release_transient_heap();
                        if timing {
                            eprintln!(
                                "KM_TIMING race: CB-first accepted without HT after {:.2}s solo grace",
                                grace_started.elapsed().as_secs_f64()
                            );
                        }
                        return Ok(out);
                    }
                    Err(spawned) => spawned,
                }
            }
            (prepared, _) => {
                // No opt-in/eligibility: preserve the original HT-first scheduler.
                prepared.and_then(PreparedHt::launch)
            }
        };
        release_transient_heap();
        let Some((
            mut ht,
            ht_out,
            fast_certify,
            bridge_class_count,
            bridge_exclusive,
            typed_nominal_exclusive,
            proxy_abox_certificate,
            bridge_answer_marker,
        )) = spawned
        else {
            // HT not routable: CB alone, no reservation.
            budget_cell.resolve(cfg.threads);
            drop(budget_guard);
            start_cb!();
            if timing {
                eprintln!(
                    "KM_TIMING race: HT not routable @ {:.2}s after the CB stack started",
                    cb_started.elapsed().as_secs_f64()
                );
            }
            loop {
                let seen = event.epoch();
                if let Some(r) = cb_slot.lock().unwrap().take() {
                    return r;
                }
                event.wait_past(seen, Duration::from_millis(50));
            }
        };
        let reserved = limit_synchronous_bridge_competitor(
            ht_reserved_threads(cfg),
            bridge_class_count,
            typed_nominal_exclusive,
        );
        budget_cell.resolve(reserved);
        drop(budget_guard);
        if timing
            && (typed_nominal_exclusive
                || bridge_class_count
                    .is_some_and(|count| count >= LARGE_SYNCHRONOUS_BRIDGE_CLASS_COUNT))
        {
            eprintln!(
                "KM_TIMING race: synchronous bridge classes={} typed_nominal={} cb_threads={}",
                bridge_class_count.unwrap_or_default(),
                typed_nominal_exclusive,
                reserved.unwrap_or(1),
            );
        }
        if timing {
            eprintln!(
                "KM_TIMING race: HT worker spawned @ {:.2}s after the CB stack started",
                cb_started.elapsed().as_secs_f64()
            );
        }
        // Fast certify-or-defer arms (SHOQ fast-Ht, QO hybrid): sound+complete on their
        // fragment and decide quickly (SHOQ <1-3s, QO certify ~tens of s), so take the
        // answer after a SHORT budget instead of waiting out the doomed CB for the full
        // ht_budget_s. CB still wins when it finishes first (preserves CB-preference /
        // monotone-safety on CB-solvable onts). The budget is only the "start accepting
        // HT" threshold: past it, the certified answer is harvested the moment it is
        // ready, so a QO arm that certifies later than the SHOQ default is still taken.
        let trigger_absorb = std::env::var_os("KM_TRIGGER_ABSORB").is_some();
        let mut budget = ht_acceptance_budget(
            trigger_absorb,
            bridge_exclusive,
            fast_certify,
            cfg.shoq_budget_s,
            cfg.ht_budget_s,
        );

        let read_tout = |p: &Path| read_ht_answer(p, proxy_abox_certificate.as_ref());
        engine_run::notify_on_exit(ht.id(), event.clone());

        let mut ht_res: Option<EngineOut> = None;
        let mut ht_polled = false;
        let t0 = Instant::now();
        let mut cb_logged = false;

        // RSS cap on the HT racer (`ht_memory_cap_bytes`): the HT arm is a
        // helper — it must never grow until the harness memcap kills the WHOLE
        // process group (observed: ore_ont_541's bridge arm reached 56 GB in
        // 51 s and turned a CB timeout into a memout). Kill the arm over-cap
        // and let CB keep its full budget; monotone-safe (same as HT erroring).
        let ht_cap_bytes = engine_run::ht_memory_cap_bytes();

        // HT-first: only for a worker whose answer, when it arrives, is
        // accepted immediately in fallback mode (a bridge-exclusive worker
        // under trigger absorption, budget 0) or may turn out to be (a mixed
        // worker that marks bridge answers). Run it alone for at most the
        // deadline; then start the unchanged CB stack and race as before.
        let mut ht_first_won: Option<EngineOut> = None;
        // Typed-nominal bridge workers whose source TBox is nominal-free
        // (`cb_first_source`) are excluded: on the frozen corpus their nominal
        // ABox completion is often far slower than the exact nominal-aware CB
        // fallback (ORE 5544: CB 3 s vs bridge 169 s; ORE 11085: CB 35 s vs
        // bridge > 180 s), so they keep the shared race. When the TBox itself
        // contains nominals (`!cb_first_source`), the native bridge is the
        // primary arm and runs HT-first before starting the CB stack.
        if let Some(deadline) = ht_first.filter(|_| !(typed_nominal_exclusive && cb_first_source)) {
            if !cb_started_flag
                && (budget == 0.0
                    || bridge_answer_marker.is_some()
                    || proxy_abox_certificate.is_some())
            {
                let mut interval = Duration::from_millis(1);
                let export_active = std::env::var_os("KM_EXPORT_MODEL_ACTIVE").is_some();
                let export_ext = deadline * 2 + Duration::from_secs(3);
                while t0.elapsed() < deadline
                    || (export_active
                        && t0.elapsed() < export_ext
                        && bridge_answer_marker.as_ref().is_some_and(|marker| {
                            std::fs::read(marker.path()).is_ok_and(|b| b == b"bridge")
                        }))
                {
                    let seen = event.epoch();
                    if engine_run::read_rss(ht.id()).is_some_and(|rss| rss > ht_cap_bytes) {
                        let _ = ht.kill();
                    }
                    if let Ok(Some(st)) = ht.try_wait() {
                        ht_polled = true;
                        if st.success() {
                            ht_res = read_tout(ht_out.path());
                            if ht_res.is_some()
                                && bridge_answer_marker.as_ref().is_some_and(|marker| {
                                    std::fs::read(marker.path()).is_ok_and(|b| b == b"bridge")
                                })
                            {
                                budget = ht_acceptance_budget(
                                    trigger_absorb,
                                    true,
                                    fast_certify,
                                    cfg.shoq_budget_s,
                                    cfg.ht_budget_s,
                                );
                            }
                        }
                        break;
                    }
                    event.wait_past(seen, interval);
                    interval = (interval * 2).min(Duration::from_millis(50));
                }
                if timing {
                    eprintln!(
                        "KM_TIMING race: HT-first phase ended @ {:.2}s (exited={} answer={} budget={budget:.0}s)",
                        t0.elapsed().as_secs_f64(),
                        ht_polled,
                        ht_res.is_some()
                    );
                }
                if budget == 0.0 || proxy_abox_certificate.is_some() {
                    ht_first_won = ht_res.take();
                }
            }
        }
        if let Some(w) = ht_first_won {
            let _ = ht.wait();
            return Ok(w);
        }
        start_cb!();
        // The CB preference window is measured from the moment CB starts.
        let t0 = cb_t0.unwrap_or(t0);

        let concurrent_shed_bytes = crate::mem::detect_concurrent_memory_limit()
            .ok()
            .flatten()
            .map(|l| (l.bytes.saturating_mul(72) / 100).max(1));
        let mut cb_shed_for_ht = false;
        let mut ht_shed_for_cb = false;
        let mut last_tree_rss_check = Instant::now();
        let self_pid = std::process::id() as i32;

        let mut interval = Duration::from_millis(1);
        loop {
            let seen = event.epoch();
            // Poll HT once it finishes (capture its valid answer) before checking
            // concurrent shedding so a finished HT worker is never shed.
            if !ht_polled {
                if let Ok(Some(st)) = ht.try_wait() {
                    ht_polled = true;
                    if timing {
                        eprintln!(
                            "KM_TIMING race: HT worker exited @ {:.2}s (success={})",
                            t0.elapsed().as_secs_f64(),
                            st.success()
                        );
                    }
                    if st.success() {
                        ht_res = read_tout(ht_out.path());
                        // A mixed worker whose answer came from the bridge arm
                        // is, for this answer, exactly a bridge-exclusive one.
                        if ht_res.is_some()
                            && bridge_answer_marker.as_ref().is_some_and(|marker| {
                                std::fs::read(marker.path()).is_ok_and(|b| b == b"bridge")
                            })
                        {
                            budget = ht_acceptance_budget(
                                trigger_absorb,
                                true,
                                fast_certify,
                                cfg.shoq_budget_s,
                                cfg.ht_budget_s,
                            );
                            if timing {
                                eprintln!(
                                    "KM_TIMING race: answer published by the bridge arm (budget {budget:.0}s)"
                                );
                            }
                        }
                        if timing {
                            eprintln!(
                                "KM_TIMING race: read_tout done @ {:.2}s",
                                t0.elapsed().as_secs_f64()
                            );
                        }
                    }
                }
            }
            if timing && !cb_logged {
                if let Some(r) = cb_slot.lock().unwrap().as_ref() {
                    eprintln!(
                        "KM_TIMING race: CB slot filled @ {:.2}s (ok={})",
                        t0.elapsed().as_secs_f64(),
                        r.is_ok()
                    );
                    cb_logged = true;
                }
            }

            // inspect the CB result slot (without removing it unless we commit).
            let mut take_cb = false;
            let mut cb_errored = false;
            match cb_slot.lock().unwrap().as_ref() {
                Some(Ok(_)) => take_cb = true,     // CB succeeded: always prefer CB
                Some(Err(_)) => cb_errored = true, // CB errored: HT is the only hope
                None => {}
            }
            if take_cb {
                let cb = cb_slot.lock().unwrap().take().unwrap();
                let _ = ht.kill();
                let _ = ht.wait();
                return cb; // the scope joins the (finished) CB thread
            }

            // Watchdog the still-running HT racer's individual RSS and, while
            // BOTH arms are still live, shed the secondary arm when combined
            // HT+CB RSS crosses 72% of the hard memory limit. When HT is the
            // primary bridge, mixed-bridge, typed-nominal (excluding CB-first
            // nominal-free source TBoxes), or proxy-ABox arm, shed CB so
            // primary HT finishes solo (and retry CB solo if HT ends without an
            // answer). Otherwise shed helper HT so CB gets full memory (and
            // retry HT solo if CB fails). Neither shed direction can lose an
            // answer that base produces.
            if !ht_polled {
                let mut ht_over_cap = false;
                if let Some(rss) = engine_run::read_rss(ht.id()) {
                    if rss > ht_cap_bytes {
                        if timing {
                            eprintln!(
                                "KM_TIMING race: HT worker over memcap ({} MB) @ {:.2}s, killed",
                                rss >> 20,
                                t0.elapsed().as_secs_f64()
                            );
                        }
                        let _ = ht.kill();
                        ht_over_cap = true;
                    }
                }
                if !ht_over_cap
                    && !cb_errored
                    && !cb_shed_for_ht
                    && !ht_shed_for_cb
                    && last_tree_rss_check.elapsed() >= Duration::from_millis(100)
                {
                    if let Some(shed_bytes) = concurrent_shed_bytes {
                        last_tree_rss_check = Instant::now();
                        let tree_rss = crate::mem::tree_rss_bytes(self_pid);
                        if tree_rss > shed_bytes {
                            let ht_primary = !(typed_nominal_exclusive && cb_first_source)
                                && (budget == 0.0
                                    || bridge_exclusive
                                    || typed_nominal_exclusive
                                    || bridge_answer_marker.is_some()
                                    || proxy_abox_certificate.is_some());
                            if ht_primary {
                                if timing {
                                    eprintln!(
                                        "KM_TIMING race: combined RSS {} MB > concurrent cap {} MB @ {:.2}s, shedding CB to preserve primary HT",
                                        tree_rss >> 20,
                                        shed_bytes >> 20,
                                        t0.elapsed().as_secs_f64()
                                    );
                                }
                                engine_run::cancel_and_kill_engines();
                                cb_shed_for_ht = true;
                            } else {
                                if timing {
                                    eprintln!(
                                        "KM_TIMING race: combined RSS {} MB > concurrent cap {} MB @ {:.2}s, shedding helper HT",
                                        tree_rss >> 20,
                                        shed_bytes >> 20,
                                        t0.elapsed().as_secs_f64()
                                    );
                                }
                                let _ = ht.kill();
                                ht_shed_for_cb = true;
                            }
                        }
                    }
                }
            }

            if race_mode == "race" {
                if let Some(w) = ht_res.take() {
                    // HT finished first (and valid): kill CB and win.
                    engine_run::cancel_and_kill_engines();
                    let _ = ht.wait();
                    return Ok(w);
                }
                if cb_shed_for_ht && ht_polled {
                    engine_run::cancel_and_kill_engines();
                    let _ = ht.wait();
                    if let Some(h) = cb_handle.take() {
                        let _ = h.join();
                    }
                    if let Some(Ok(out)) = cb_slot.lock().unwrap().take() {
                        return Ok(out);
                    }
                    engine_run::reset_cancel();
                    if timing {
                        eprintln!(
                            "KM_TIMING race: primary HT ended without answer after CB shed @ {:.2}s; retrying CB solo",
                            t0.elapsed().as_secs_f64()
                        );
                    }
                    return engine_run_ref(ThreadBudget::ready(cfg.threads));
                }
                if cb_errored && ht_polled {
                    if ht_shed_for_cb {
                        let _ = ht.wait();
                        if let Some(h) = cb_handle.take() {
                            let _ = h.join();
                        }
                        let cb_err = cb_slot.lock().unwrap().take().unwrap();
                        engine_run::reset_cancel();
                        if timing {
                            eprintln!(
                                "KM_TIMING race: CB ended without answer after helper HT shed @ {:.2}s; retrying HT solo",
                                t0.elapsed().as_secs_f64()
                            );
                        }
                        if let Ok(out) = run_ht_only(cfg, clauses_path, named) {
                            return Ok(out);
                        }
                        return cb_err;
                    }
                    // CB failed and HT produced no valid answer: surface CB's error.
                    return cb_slot.lock().unwrap().take().unwrap();
                }
            } else {
                // fallback mode
                if cb_errored || cb_shed_for_ht {
                    if let Some(w) = ht_res.take() {
                        engine_run::cancel_and_kill_engines();
                        let _ = ht.wait();
                        return Ok(w);
                    }
                    if cb_shed_for_ht && ht_polled {
                        engine_run::cancel_and_kill_engines();
                        let _ = ht.wait();
                        if let Some(h) = cb_handle.take() {
                            let _ = h.join();
                        }
                        if let Some(Ok(out)) = cb_slot.lock().unwrap().take() {
                            return Ok(out);
                        }
                        engine_run::reset_cancel();
                        if timing {
                            eprintln!(
                                "KM_TIMING race: primary HT ended without answer after CB shed @ {:.2}s; retrying CB solo",
                                t0.elapsed().as_secs_f64()
                            );
                        }
                        return engine_run_ref(ThreadBudget::ready(cfg.threads));
                    }
                    if cb_errored && ht_polled {
                        if ht_shed_for_cb {
                            let _ = ht.wait();
                            if let Some(h) = cb_handle.take() {
                                let _ = h.join();
                            }
                            let cb_err = cb_slot.lock().unwrap().take().unwrap();
                            engine_run::reset_cancel();
                            if timing {
                                eprintln!(
                                    "KM_TIMING race: CB ended without answer after helper HT shed @ {:.2}s; retrying HT solo",
                                    t0.elapsed().as_secs_f64()
                                );
                            }
                            if let Ok(out) = run_ht_only(cfg, clauses_path, named) {
                                return Ok(out);
                            }
                            return cb_err;
                        }
                        return cb_slot.lock().unwrap().take().unwrap();
                    }
                } else if t0.elapsed().as_secs_f64() > budget {
                    if let Some(w) = ht_res.take() {
                        // CB over budget: HT fills the gap.
                        engine_run::cancel_and_kill_engines();
                        let _ = ht.wait();
                        return Ok(w);
                    }
                }
            }
            event.wait_past(seen, interval);
            interval = (interval * 2).min(Duration::from_millis(50));
        }
    });
    result
}

#[cfg(test)]
mod tests {
    use super::*;

    fn cb_first_source_axiom(
        left: crate::frontend::syntax::Concept,
        right: crate::frontend::syntax::Concept,
    ) -> crate::json_io::SourceAxiomMeta {
        crate::json_io::SourceAxiomMeta {
            kind: crate::json_io::SourceAxiomKind::SubClass,
            left,
            right,
        }
    }

    #[test]
    fn cb_first_source_requires_enabled_present_nonempty_metadata() {
        let _test_env = crate::test_env::write();
        use crate::frontend::syntax::Concept;
        let axioms = [cb_first_source_axiom(Concept::Top, Concept::Name("A".into()))];
        for trigger in [false, true] {
            for disabled in [false, true] {
                assert_eq!(cb_first_source_candidate(&axioms, &[], trigger, disabled), trigger && !disabled);
                assert!(!cb_first_source_candidate(&[], &[], trigger, disabled));
            }
        }
        let missing: crate::json_io::JInput = serde_json::from_str(r#"{"clauses":[]}"#).unwrap();
        assert!(missing.source_axioms.is_empty());
        assert!(!cb_first_source_candidate(&missing.source_axioms, &missing.clauses, true, false));
    }

    #[test]
    fn cb_first_source_checks_every_concept_constructor_and_both_axiom_sides() {
        let _test_env = crate::test_env::write();
        use crate::frontend::syntax::{Concept, Role};
        fn wrappers(child: Concept) -> Vec<Concept> {
            let role = Role::Name("r".into());
            vec![
                Concept::Not(Box::new(child.clone())),
                Concept::And([Concept::Top, child.clone()].into_iter().collect()),
                Concept::Or([Concept::Bottom, child.clone()].into_iter().collect()),
                Concept::Exists(role.clone(), Box::new(child.clone())),
                Concept::Forall(role.clone(), Box::new(child.clone())),
                Concept::AtLeast(1, role.clone(), Box::new(child.clone())),
                Concept::AtMost(2, role, Box::new(child)),
            ]
        }
        let mut positive = vec![Concept::Name("A".into()), Concept::Top, Concept::Bottom,
            Concept::HasSelf(Role::Inverse("r".into())), Concept::HasSelf(Role::Universal),
            Concept::And(Default::default()), Concept::Or(Default::default())];
        positive.extend(wrappers(Concept::Name("A".into())));
        for child in wrappers(Concept::Name("A".into())) { positive.extend(wrappers(child)); }
        for concept in positive {
            assert!(cb_first_concept_nominal_free(&concept));
            for axiom in [cb_first_source_axiom(concept.clone(), Concept::Top), cb_first_source_axiom(Concept::Top, concept)] {
                assert!(cb_first_source_candidate(&[axiom], &[], true, false));
            }
        }
        let mut negative = vec![Concept::Nominal("a".into())];
        negative.extend(wrappers(Concept::Nominal("a".into())));
        for child in wrappers(Concept::Nominal("a".into())) { negative.extend(wrappers(child)); }
        for concept in negative {
            assert!(!cb_first_concept_nominal_free(&concept));
            for axiom in [cb_first_source_axiom(concept.clone(), Concept::Top), cb_first_source_axiom(Concept::Top, concept)] {
                // A clean first axiom must not hide a later nominal-bearing axiom.
                assert!(!cb_first_source_candidate(&[cb_first_source_axiom(Concept::Top, Concept::Top), axiom], &[], true, false));
            }
        }
    }

    #[test]
    fn cb_first_source_uses_exact_raw_datatype_marker_in_body_and_head() {
        let _test_env = crate::test_env::write();
        use crate::frontend::syntax::Concept;
        use crate::json_io::{JAtom, JClause, JTerm};
        let source = [cb_first_source_axiom(Concept::Top, Concept::Name("A".into()))];
        for name in ["ordinary", "__dt__val__literal", "prefix__dt__val__suffix"] {
            let atom = JAtom::Concept { concept: name.into(), term: JTerm::Var { name: "x".into() } };
            for clause in [JClause { body: vec![atom.clone()], head: vec![] }, JClause { body: vec![], head: vec![atom] }] {
                assert_eq!(cb_first_source_candidate(&source, &[clause], true, false), !name.contains("__dt__val__"));
            }
        }
        // Same spelling in a role is not the existing exact datatype predicate.
        let role = JAtom::Role { role: "__dt__val__role".into(), source: JTerm::Var { name: "x".into() }, target: JTerm::Var { name: "y".into() } };
        assert!(cb_first_source_candidate(&source, &[JClause { body: vec![role], head: vec![] }], true, false));
    }

    #[test]
    fn cb_first_duration_defaults_off_and_rejects_invalid_values() {
        let _test_env = crate::test_env::write();
        assert_eq!(cb_first_duration(None), None);
        for value in ["", "0", "-1", "NaN", "inf", "-inf", "1e300", "1e-100"] {
            assert_eq!(cb_first_duration(Some(value)), None, "{value}");
        }
        assert_eq!(cb_first_duration(Some("0.25")), Some(Duration::from_millis(250)));
    }

    #[test]
    fn cb_first_eligibility_requires_fallback_explicit_serial_and_typed() {
        let _test_env = crate::test_env::write();
        for mode in ["fallback", "race", "other"] {
            for threads in [None, Some(1), Some(2)] {
                for typed in [false, true] {
                    assert_eq!(
                        cb_first_eligible(mode, threads, typed),
                        mode == "fallback" && threads == Some(1) && typed
                    );
                }
            }
        }
    }

    #[test]
    fn cb_first_success_never_consumes_worker_launch_closure() {
        let _test_env = crate::test_env::write();
        let prepared = prepared_ht_test_command("/this/worker/must/not/launch");
        let output = prepared.out_path.path().to_owned();
        let slot: Mutex<Option<Result<u32, ()>>> = Mutex::new(Some(Ok(7)));
        let event = engine_run::ArmEvent::new();
        let result = cb_first_then_launch(&slot, &event, Instant::now(), Duration::from_secs(1), || {
            let _ = prepared.launch();
            panic!("CB success must not attempt HT launch");
        });
        assert_eq!(result.ok(), Some(7));
        assert!(slot.lock().unwrap().is_none());
        assert!(!output.exists()); // dropped uncalled closure owns PreparedHt
    }

    #[test]
    fn cb_first_error_launches_once_without_consuming_cb_error() {
        let _test_env = crate::test_env::write();
        let slot = Mutex::new(Some(Err::<u32, _>("CB error")));
        let event = engine_run::ArmEvent::new();
        let launches = std::cell::Cell::new(0);
        let started = Instant::now();
        let result = cb_first_then_launch(&slot, &event, started, Duration::from_secs(60), || {
            launches.set(launches.get() + 1);
            prepared_ht_test_command("/bin/false").launch()
        });
        let (mut child, output, _, _, _, _, _, marker) = result.err().unwrap().unwrap();
        assert!(!child.wait().unwrap().success());
        drop((output, marker));
        assert_eq!(launches.get(), 1);
        assert_eq!(*slot.lock().unwrap(), Some(Err("CB error")));
        assert!(started.elapsed() < Duration::from_secs(5));
    }

    #[test]
    fn cb_first_deadline_launch_failure_returns_without_waiting_for_cb() {
        let _test_env = crate::test_env::write();
        let slot: Mutex<Option<Result<u32, ()>>> = Mutex::new(None);
        let event = engine_run::ArmEvent::new();
        let launches = std::cell::Cell::new(0);
        let result = cb_first_then_launch(&slot, &event, Instant::now(), Duration::ZERO, || {
            launches.set(launches.get() + 1);
            prepared_ht_test_command("/this/worker/does/not/exist").launch()
        });
        assert!(result.err().unwrap().is_none());
        assert_eq!(launches.get(), 1);
        assert!(slot.lock().unwrap().is_none());
    }

    #[test]
    fn cb_first_prepare_failure_resolves_budget_and_retains_cb_only_fallback() {
        let _test_env = crate::test_env::write();
        let mut cfg = Config::from_env();
        cfg.threads = Some(1);
        let out = race_cb_vs_ht(
            &cfg,
            Path::new("/this/clause/file/does/not/exist"),
            &std::collections::HashSet::new(),
            "fallback",
            |budget| {
                assert_eq!(budget.get(), Some(1));
                Ok(EngineOut { dropped: 17, ..Default::default() })
            },
        ).unwrap();
        assert_eq!(out.dropped, 17);
    }

    #[test]
    fn cb_first_observes_notified_success_during_grace_without_launch() {
        let _test_env = crate::test_env::write();
        let slot: Arc<Mutex<Option<Result<u32, ()>>>> = Arc::new(Mutex::new(None));
        let event = engine_run::ArmEvent::new();
        let producer_slot = slot.clone();
        let producer_event = event.clone();
        let producer = thread::spawn(move || {
            thread::sleep(Duration::from_millis(10));
            *producer_slot.lock().unwrap() = Some(Ok(9));
            producer_event.notify();
        });
        let result = cb_first_then_launch(&slot, &event, Instant::now(), Duration::from_secs(5), || {
            panic!("notified CB success must avoid worker launch");
        });
        producer.join().unwrap();
        assert_eq!(result.ok(), Some(9));
    }

    fn prepared_ht_test_command(program: &str) -> PreparedHt {
        let out_path = super::super::tmpfile::TempPath::new(".prepared-ht-test");
        let mut cmd = Command::new(program);
        cmd.stdin(Stdio::piped())
            .stdout(File::create(out_path.path()).unwrap());
        PreparedHt {
            cmd,
            tin: cb_to_ht::TInput {
                concepts: vec!["test:A".into()],
                queries: vec![0],
                ..Default::default()
            },
            out_path,
            short_race: true,
            bridge_candidate: true,
            bridge_exclusive: true,
            cb_first_structural_source: true,
            proxy_abox_certificate: None,
            bridge_answer_marker: Some(super::super::tmpfile::TempPath::new(
                ".prepared-ht-marker-test",
            )),
        }
    }

    #[test]
    fn prepared_ht_drop_cleans_output_and_marker_without_launch() {
        let _test_env = crate::test_env::write();
        let prepared = prepared_ht_test_command("/this/path/must/not/be/executed");
        let output = prepared.out_path.path().to_owned();
        let marker = prepared.bridge_answer_marker.as_ref().unwrap().path().to_owned();
        std::fs::write(&marker, b"marker").unwrap();
        assert!(output.exists());
        drop(prepared);
        assert!(!output.exists());
        assert!(!marker.exists());
    }

    #[test]
    fn prepared_ht_launch_failure_cleans_owned_paths() {
        let _test_env = crate::test_env::write();
        let prepared = prepared_ht_test_command("/this/path/does/not/exist/km-worker");
        let output = prepared.out_path.path().to_owned();
        let marker = prepared.bridge_answer_marker.as_ref().unwrap().path().to_owned();
        std::fs::write(&marker, b"marker").unwrap();
        assert!(prepared.launch().is_none());
        assert!(!output.exists());
        assert!(!marker.exists());
    }

    #[test]
    fn prepared_ht_launch_preserves_serialized_input_and_metadata() {
        let _test_env = crate::test_env::write();
        let prepared = prepared_ht_test_command("/bin/cat");
        let expected_bytes = serde_json::to_vec(&prepared.tin).unwrap();
        let expected_typed = typed_nominal_bridge_exclusive(&prepared.tin, true);
        let output = prepared.out_path.path().to_owned();
        let marker = prepared.bridge_answer_marker.as_ref().unwrap().path().to_owned();
        std::fs::write(&marker, b"marker").unwrap();
        let (mut child, out_path, short, queries, exclusive, typed, proxy, answer_marker) =
            prepared.launch().unwrap();
        assert!(child.wait().unwrap().success());
        assert_eq!(std::fs::read(&output).unwrap(), expected_bytes);
        assert!(short);
        assert_eq!(queries, Some(1));
        assert!(exclusive);
        assert_eq!(typed, expected_typed);
        assert!(proxy.is_none());
        assert_eq!(answer_marker.as_ref().unwrap().path(), marker);
        drop((out_path, answer_marker));
        assert!(!output.exists());
        assert!(!marker.exists());
    }

    #[test]
    fn prepared_ht_immediate_worker_error_keeps_existing_launch_contract() {
        let _test_env = crate::test_env::write();
        let prepared = prepared_ht_test_command("/bin/false");
        let (mut child, out_path, _, _, _, _, _, marker) = prepared.launch().unwrap();
        // As before, a broken stdin write is ignored by the detached writer;
        // launching still succeeds and the existing racer observes the exit.
        assert!(!child.wait().unwrap().success());
        drop((out_path, marker));
    }

    #[test]
    fn ready_thread_budget_answers_without_blocking() {
        let _test_env = crate::test_env::write();
        assert_eq!(ThreadBudget::ready(Some(8)).get(), Some(8));
        assert_eq!(ThreadBudget::ready(None).get(), None);
        assert!(ThreadBudget::ready(None).is_resolved());
        assert!(!ThreadBudget::pending().is_resolved());
    }

    #[test]
    fn pending_thread_budget_blocks_a_racer_until_the_ht_input_resolves_it() {
        let _test_env = crate::test_env::write();
        // A CB stack that reaches its first engine spawn before the HT input
        // is converted must wait for the reservation, not guess one.
        let budget = ThreadBudget::pending();
        let racer_budget = budget.clone();
        let racer = thread::spawn(move || racer_budget.get());
        thread::sleep(Duration::from_millis(30));
        assert!(!racer.is_finished());
        budget.resolve(Some(1));
        assert_eq!(racer.join().unwrap(), Some(1));
        assert!(budget.is_resolved());
    }

    #[test]
    fn first_thread_budget_resolution_wins() {
        let _test_env = crate::test_env::write();
        let budget = ThreadBudget::pending();
        budget.resolve(Some(15));
        budget.resolve(Some(1));
        budget.resolve(None);
        assert_eq!(budget.get(), Some(15));
    }

    #[test]
    fn thread_budget_guard_resolves_the_fallback_only_when_still_pending() {
        let _test_env = crate::test_env::write();
        // The main thread failing between starting the CB stack and
        // resolving the count must not leave the stack blocked forever.
        let budget = ThreadBudget::pending();
        {
            let _guard = budget.resolve_on_drop(Some(16));
        }
        assert_eq!(budget.get(), Some(16));

        let explicit = ThreadBudget::pending();
        {
            let _guard = explicit.resolve_on_drop(Some(16));
            explicit.resolve(Some(1));
        }
        assert_eq!(explicit.get(), Some(1));

        let unwound = ThreadBudget::pending();
        let waiter_budget = unwound.clone();
        let waiter = thread::spawn(move || waiter_budget.get());
        let guarded = unwound.clone();
        let panicked = thread::spawn(move || {
            let _guard = guarded.resolve_on_drop(None);
            panic!("main thread failed before resolving");
        })
        .join();
        assert!(panicked.is_err());
        assert_eq!(waiter.join().unwrap(), None);
    }

    #[test]
    fn very_large_ht_inputs_cap_replication_at_eight_workers() {
        let _test_env = crate::test_env::write();
        assert_eq!(ordinary_ht_workers(199_999, 16), 16);
        assert_eq!(ordinary_ht_workers(200_000, 16), 8);
        assert_eq!(ordinary_ht_workers(283_229, 16), 8);
        assert_eq!(ordinary_ht_workers(283_229, 4), 4);
        assert_eq!(ordinary_ht_workers(283_229, 0), 1);
    }

    fn ind(name: &str) -> crate::json_io::JTerm {
        crate::json_io::JTerm::Ind { name: name.into() }
    }

    fn var(name: &str) -> crate::json_io::JTerm {
        crate::json_io::JTerm::Var { name: name.into() }
    }

    #[test]
    fn native_nominal_projection_preserves_assertion_only_query_classes() {
        let _test_env = crate::test_env::write();
        use crate::json_io::{JAtom, JClause, NominalAboxMeta, NominalIndividualMeta};
        use crate::frontend::syntax::Concept;
        let clauses = vec![
            JClause { body: vec![], head: vec![JAtom::Concept {
                concept: "A".into(), term: ind("a"),
            }] },
            JClause { body: vec![], head: vec![JAtom::Concept {
                concept: "T".into(), term: var("x"),
            }] },
        ];
        let meta = NominalAboxMeta {
            complete: true,
            individuals: vec![NominalIndividualMeta {
                individual: "a".into(), proxies: vec![],
                assertions: vec![Concept::Name("A".into())],
                assertion_markers: vec!["A".into()],
            }],
            ..Default::default()
        };
        let view = native_nominal_bridge_clauses(&clauses, &meta, &[], true, false);
        let named = ["A".to_string(), "T".to_string()].into_iter().collect();
        let tin = cb_to_ht::convert(&view, None, &named, &[], &[], &[], false, &[], false);
        let queries: std::collections::HashSet<_> = tin.queries.iter()
            .map(|&index| tin.concepts[index].as_str()).collect();
        assert!(queries.contains("A"), "assertion-only A must be queried for A <= T");
        assert!(queries.contains("T"));
        assert_eq!(tin.dropped, 0);
        assert_eq!(clauses.len(), 2, "CB source stays unchanged");
    }

    #[test]
    fn native_nominal_view_filters_only_exact_typed_shapes_and_preserves_cb_input() {
        let _test_env = crate::test_env::write();
        use crate::json_io::{
            JAtom, JClause, NominalAboxMeta, NominalIndividualMeta, NominalRoleAssertionMeta,
        };
        let meta = NominalAboxMeta {
            complete: true,
            individuals: vec![
                NominalIndividualMeta {
                    individual: "a".into(),
                    proxies: vec!["NA".into()],
                    assertions: vec![crate::frontend::syntax::Concept::Name("A".into())],
                    assertion_markers: vec!["A".into()],
                },
                NominalIndividualMeta {
                    individual: "b".into(),
                    proxies: vec!["NB".into()],
                    assertions: Vec::new(),
                    assertion_markers: Vec::new(),
                },
            ],
            same: Vec::new(),
            different: vec![("a".into(), "b".into())],
            role_assertions: vec![NominalRoleAssertionMeta {
                role: "r".into(),
                source: "a".into(),
                target: "b".into(),
            }],
            negative_role_assertions: vec![NominalRoleAssertionMeta {
                role: "s".into(),
                source: "b".into(),
                target: "a".into(),
            }],
            unsupported: Vec::new(),
            rule_domain_individuals: Vec::new(),
        };
        let clauses = vec![
            JClause {
                body: Vec::new(),
                head: vec![JAtom::Concept {
                    concept: "NA".into(),
                    term: ind("a"),
                }],
            },
            JClause {
                body: Vec::new(),
                head: vec![JAtom::Concept {
                    concept: "A".into(),
                    term: ind("a"),
                }],
            },
            JClause {
                body: Vec::new(),
                head: vec![JAtom::Role {
                    role: "r".into(),
                    source: ind("a"),
                    target: ind("b"),
                }],
            },
            JClause {
                body: vec![JAtom::Role {
                    role: "s".into(),
                    source: ind("b"),
                    target: ind("a"),
                }],
                head: Vec::new(),
            },
            JClause {
                body: vec![JAtom::Eq {
                    left: ind("a"),
                    right: ind("b"),
                }],
                head: Vec::new(),
            },
            JClause {
                body: vec![JAtom::Concept {
                    concept: "NA".into(),
                    term: var("x"),
                }],
                head: vec![JAtom::Eq {
                    left: var("x"),
                    right: ind("a"),
                }],
            },
            // Unknown ground clause: contains an individual but is not in the
            // typed payload, so it must remain for cb_to_ht to reject/fence.
            JClause {
                body: Vec::new(),
                head: vec![JAtom::Concept {
                    concept: "UNKNOWN".into(),
                    term: ind("a"),
                }],
            },
            // Near-DL8 with a mismatched equality variable must also remain.
            JClause {
                body: vec![JAtom::Concept {
                    concept: "NA".into(),
                    term: var("x"),
                }],
                head: vec![JAtom::Eq {
                    left: var("y"),
                    right: ind("a"),
                }],
            },
        ];
        let original_bytes = serde_json::to_vec(&clauses).unwrap();
        let view = native_nominal_ht_view(&clauses, &meta, true, false);
        assert_eq!(view.iter().filter(|clause| clause.body != clause.head).count(), 2,
            "only the two unknown shapes remain besides signature tautologies");
        assert_eq!(
            serde_json::to_vec(&clauses).unwrap(),
            original_bytes,
            "the complete CB clause vector must be byte-identical after making the HT view"
        );
        assert!(matches!(view, Cow::Owned(_)));

        let disabled = native_nominal_ht_view(&clauses, &meta, false, false);
        assert!(matches!(disabled, Cow::Borrowed(_)));
        assert_eq!(serde_json::to_vec(&*disabled).unwrap(), original_bytes);
    }

    #[test]
    fn source_auto_route_serializes_and_consumes_the_complete_native_card_abox() {
        let _test_env = crate::test_env::write();
        // Reduced 9540 shape: first-class has_point cardinality plus a direct
        // positive/negative has_point clash on named roots; a separate active
        // inverse role pair; and DifferentIndividuals. The test crosses every
        // production boundary: source OFN -> auto route -> exact HT clause view
        // -> cb_to_ht numeric install -> serialized worker input -> run_json.
        let source = r#"
            Prefix(:=<http://example.org/>)
            Ontology(
              Declaration(Class(:Shape))
              Declaration(Class(:Point))
              Declaration(Class(:Other))
              Declaration(ObjectProperty(:has_point))
              Declaration(ObjectProperty(:is_front))
              Declaration(ObjectProperty(:is_back))
              Declaration(NamedIndividual(:a))
              Declaration(NamedIndividual(:b))
              InverseObjectProperties(:is_front :is_back)
              ObjectPropertyRange(:is_back :Other)
              SubClassOf(:Shape ObjectSomeValuesFrom(:is_front :Other))
              SubClassOf(:Shape ObjectExactCardinality(1 :has_point :Point))
              ClassAssertion(:Shape :a)
              ObjectPropertyAssertion(:has_point :a :b)
              NegativeObjectPropertyAssertion(:has_point :a :b)
              DifferentIndividuals(:a :b)
            )
        "#;
        let _environment_lock = crate::frontend::lock_test_environment();
        crate::frontend::with_ofn_to_clauses_requested_route(
            source,
            crate::routing::Route::Auto,
            |frontend| {
                assert_eq!(
                    frontend.route,
                    crate::routing::Route::CertifiedCardNominals.as_str()
                );
                assert!(frontend.profile.inverse_cardinality_role_separable);
                assert_eq!(
                    crate::routing::select(&frontend.profile),
                    crate::routing::Route::CertifiedCardNominals,
                    "the automatic source-profile policy selects the certified native-card route"
                );
                assert!(frontend.nominal_abox.complete);
                assert_eq!(frontend.nominal_abox.individuals.len(), 2);
                assert_eq!(frontend.nominal_abox.role_assertions.len(), 1);
                assert_eq!(frontend.nominal_abox.negative_role_assertions.len(), 1);
                assert_eq!(frontend.nominal_abox.different.len(), 1);
                assert!(!frontend.cardinalities.is_empty());

                let original_cb = serde_json::to_vec(&frontend.clauses).unwrap();
                let ht_view =
                    native_nominal_ht_view(&frontend.clauses, &frontend.nominal_abox, true, false);
                let named: std::collections::HashSet<String> =
                    frontend.named.iter().cloned().collect();
                let mut tin = cb_to_ht::convert(
                    &ht_view,
                    Some(&frontend.rbox),
                    &named,
                    &frontend.cardinalities,
                    &frontend.definers,
                    &frontend.source_axioms,
                    true,
                    &[],
                    false,
                );
                assert!(cb_to_ht::install_nominal_abox(
                    &mut tin,
                    &frontend.nominal_abox
                ));
                assert_eq!(
                    serde_json::to_vec(&frontend.clauses).unwrap(),
                    original_cb,
                    "constructing the HT view must not mutate the exact CB source vector"
                );
                assert!(tin.inverse_cardinality_role_separable);
                assert!(card_candidate_from(&tin, true, true, false));

                let wire = serde_json::to_string(&tin).unwrap();
                let output = crate::tableau::run_json_for_native_ht_test(&wire)
                    .expect("native card Ht consumes its complete wire payload");
                let output: serde_json::Value = serde_json::from_str(&output).unwrap();
                assert_eq!(
                    output["consistent"], false,
                    "the typed role clash must fire"
                );
            },
        )
        .expect("source fixture parses through automatic production routing");
    }

    #[test]
    fn original_data_assertions_preserve_value_identity_and_functional_clashes() {
        let _test_env = crate::test_env::write();
        for (other, consistent) in [("\"01\"^^xsd:int", true), ("\"2\"^^xsd:integer", false)] {
            let source = format!(r#"Prefix(:=<http://example.org/>)
                Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>) Ontology(
                Declaration(Class(:A)) Declaration(DataProperty(:value))
                Declaration(NamedIndividual(:a)) FunctionalDataProperty(:value)
                DataPropertyRange(:value xsd:integer)
                DataPropertyAssertion(:value :a "1"^^xsd:integer)
                DataPropertyAssertion(:value :a {other}))"#);
            let lowered = crate::frontend::ground_rule_source::compile(&source, 100_000)
                .expect("exact data assertion normalization");
            assert_eq!(lowered.source_rules, 0);
            assert_eq!(lowered.instances, 0);
            let _environment_lock = crate::frontend::lock_test_environment();
            crate::frontend::with_ofn_to_clauses_requested_route(&lowered.text,
                crate::routing::Route::CertifiedNominals, |frontend| {
                    assert!(frontend.nominal_abox.complete);
                    assert!(!frontend.source_axioms.is_empty());
                    let view = native_nominal_bridge_clauses(&frontend.clauses,
                        &frontend.nominal_abox, &frontend.definers, true, false);
                    let named = frontend.named.iter().cloned().collect();
                    let mut input = cb_to_ht::convert(&view, Some(&frontend.rbox), &named,
                        &frontend.cardinalities, &frontend.definers, &frontend.source_axioms,
                        false, &[], false);
                    assert!(cb_to_ht::install_nominal_abox_with_same(
                        &mut input, &frontend.nominal_abox, true));
                    assert_eq!(input.dropped, 0);
                    let result = crate::konclude_ht::bridge::bridged_classify_opts(&input, false, false)
                        .expect("exact value aliases in the native ABox");
                    assert_eq!(result.consistent, consistent, "{other}");
                }).unwrap();
        }
    }

    #[test]
    fn native_same_individual_source_projection_preserves_alias_clash() {
        let _test_env = crate::test_env::write();
        for same in [false, true] {
            let equality = if same { "SameIndividual(:a :b)" } else { "" };
            let source = format!(r#"Prefix(:=<http://example.org/>) Ontology(
                Declaration(Class(:A)) Declaration(Class(:B))
                Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
                DisjointClasses(:A :B) ClassAssertion(:A :a) ClassAssertion(:B :b)
                {equality})"#);
            let _environment_lock = crate::frontend::lock_test_environment();
            crate::frontend::with_ofn_to_clauses_requested_route(
                &source, crate::routing::Route::CertifiedNominals, |frontend| {
                    assert!(frontend.nominal_abox.complete);
                    assert!(!frontend.source_axioms.is_empty());
                    let original = serde_json::to_vec(&frontend.clauses).unwrap();
                    let view = native_nominal_bridge_clauses(&frontend.clauses,
                        &frontend.nominal_abox, &frontend.definers, true, false);
                    let named = frontend.named.iter().cloned().collect();
                    let mut input = cb_to_ht::convert(&view, Some(&frontend.rbox), &named,
                        &frontend.cardinalities, &frontend.definers, &frontend.source_axioms,
                        false, &[], false);
                    assert!(cb_to_ht::install_nominal_abox_with_same(
                        &mut input, &frontend.nominal_abox, true));
                    assert_eq!(input.dropped, 0);
                    let _guard = crate::routing::EnvironmentGuard::capture();
                    std::env::set_var("KM_TRIGGER_ABSORB", "1");
                    let result = crate::konclude_ht::bridge::bridged_classify_opts(
                        &input, false, false).unwrap_or_else(|| panic!(
                            "complete native ABox projection: same={same} no_source={} input={}",
                            std::env::var_os("KM_NO_SOURCE_TBOX").is_some(),
                            serde_json::to_string(&input).unwrap()));
                    assert_eq!(result.consistent, !same);
                    assert_eq!(serde_json::to_vec(&frontend.clauses).unwrap(), original);
                }).unwrap();
        }
    }

    #[test]
    fn native_nominal_bridge_view_preserves_the_exact_cb_clause_file() {
        let _test_env = crate::test_env::write();
        use crate::frontend::syntax::Concept;
        use crate::json_io::{JAtom, JTerm, NominalAboxMeta, NominalIndividualMeta};

        let var = || JTerm::Var { name: "x".into() };
        let ind = |name: &str| JTerm::Ind { name: name.into() };
        let clauses = vec![
            // Ground class assertion retained for the nominal-aware CB arm.
            JClause {
                body: vec![],
                head: vec![JAtom::Concept {
                    concept: "A".into(),
                    term: ind("b"),
                }],
            },
            // DL7 is removed only because the typed payload maps this exact
            // proxy spelling to this exact individual.
            JClause {
                body: vec![],
                head: vec![JAtom::Concept {
                    concept: "__nom__a".into(),
                    term: ind("a"),
                }],
            },
            // Singleton defining equality retained for CB and reconstructed
            // natively by the bridge from the typed proxy mapping.
            JClause {
                body: vec![JAtom::Concept {
                    concept: "__nom__a".into(),
                    term: var(),
                }],
                head: vec![JAtom::Eq {
                    left: var(),
                    right: ind("a"),
                }],
            },
            // Pairwise expansion of DifferentIndividuals(a,b).
            JClause {
                body: vec![JAtom::Eq {
                    left: ind("a"),
                    right: ind("b"),
                }],
                head: vec![],
            },
            // Ordinary TBox clause remains in both arms.
            JClause {
                body: vec![JAtom::Concept {
                    concept: "A".into(),
                    term: var(),
                }],
                head: vec![JAtom::Concept {
                    concept: "C".into(),
                    term: var(),
                }],
            },
            // An unsupported mixed-individual clause is not inferred from the
            // presence of the same individual in the payload. It must remain
            // so cb_to_ht records the coverage loss and the bridge defers.
            JClause {
                body: vec![JAtom::Concept {
                    concept: "A".into(),
                    term: ind("a"),
                }],
                head: vec![JAtom::Concept {
                    concept: "C".into(),
                    term: var(),
                }],
            },
            // Likewise, a DL8-looking clause for a proxy not mapped by the
            // typed ObjectOneOf/ObjectHasValue coverage must remain.
            JClause {
                body: vec![JAtom::Concept {
                    concept: "__nom__uncovered".into(),
                    term: var(),
                }],
                head: vec![JAtom::Eq {
                    left: var(),
                    right: ind("a"),
                }],
            },
        ];
        let exact = NominalAboxMeta {
            complete: true,
            individuals: vec![
                NominalIndividualMeta {
                    individual: "a".into(),
                    proxies: vec!["__nom__a".into()],
                    assertions: vec![],
                    assertion_markers: vec![],
                },
                NominalIndividualMeta {
                    individual: "b".into(),
                    proxies: vec!["__nom__b".into()],
                    assertions: vec![Concept::Name("A".into())],
                    assertion_markers: vec!["A".into()],
                },
            ],
            same: Vec::new(),
            different: vec![("a".into(), "b".into())],
            role_assertions: vec![],
            negative_role_assertions: vec![],
            unsupported: vec![],
            rule_domain_individuals: Vec::new(),
        };

        let bridge = native_nominal_bridge_clauses(&clauses, &exact, &[], true, false);
        assert_eq!(
            bridge.iter().filter(|clause| clause.body != clause.head).count(),
            3,
            "ordinary and unsupported/mismatched clauses remain in the HT coverage check"
        );
        assert_eq!(
            clauses.len(),
            7,
            "the exact CB fallback retains its ground ABox/singleton clauses"
        );
        let named = ["A".to_string(), "C".to_string()].into_iter().collect();
        let converted = cb_to_ht::convert(&bridge, None, &named, &[], &[], &[], false, &[], false);
        assert!(
            converted.dropped > 0,
            "the unsupported mixed-individual and uncovered proxy clauses force bridge defer"
        );

        let disabled = native_nominal_bridge_clauses(&clauses, &exact, &[], false, false);
        assert!(matches!(disabled, Cow::Borrowed(_)));
        assert_eq!(disabled.len(), clauses.len());

        let rules_present = native_nominal_bridge_clauses(&clauses, &exact, &[], true, true);
        assert!(
            matches!(rules_present, Cow::Borrowed(_)),
            "DL-safe rules disable every nominal-clause projection"
        );
        assert_eq!(rules_present.len(), clauses.len());

        let mut incomplete = exact;
        incomplete.complete = false;
        incomplete.unsupported.push("coverage gap".into());
        let fail_closed = native_nominal_bridge_clauses(&clauses, &incomplete, &[], true, false);
        assert!(matches!(fail_closed, Cow::Borrowed(_)));
        assert_eq!(fail_closed.len(), clauses.len());
    }

    #[test]
    fn production_top_assertions_require_typed_definer_provenance() {
        let _test_env = crate::test_env::write();
        use crate::frontend::syntax::Concept;
        use crate::json_io::{
            DefinerKind, DefinerMeta, JAtom, JTerm, NominalAboxMeta, NominalIndividualMeta,
        };

        // ORE 10621's complete ABox has exactly 85
        // ClassAssertion(owl:Thing, individual) axioms. Normalisation reifies
        // Top once and emits 85 ground copies of this exact shape.
        let individuals: Vec<NominalIndividualMeta> = (0..85)
            .map(|index| NominalIndividualMeta {
                individual: format!("individual_{index}"),
                proxies: vec![format!("__nom__individual_{index}")],
                assertions: vec![Concept::Top],
                assertion_markers: vec!["Q_top".into()],
            })
            .collect();
        let clauses: Vec<JClause> = individuals
            .iter()
            .map(|entry| JClause {
                body: vec![],
                head: vec![JAtom::Concept {
                    concept: "Q_top".into(),
                    term: JTerm::Ind {
                        name: entry.individual.clone(),
                    },
                }],
            })
            .collect();
        let nominal_abox = NominalAboxMeta {
            complete: true,
            individuals,
            same: Vec::new(),
            different: vec![],
            role_assertions: vec![],
            negative_role_assertions: vec![],
            unsupported: vec![],
            rule_domain_individuals: Vec::new(),
        };
        let top_definer = DefinerMeta {
            marker: "Q_top".into(),
            kind: DefinerKind::Top,
            operands: vec![],
            role: None,
            n: None,
        };
        let definers = vec![top_definer.clone()];

        let projected =
            native_nominal_bridge_clauses(&clauses, &nominal_abox, &definers, true, false);
        assert!(projected.iter().all(|clause| clause.body == clause.head),
            "all 85 exact Top copies are typed; only signature tautologies remain");
        assert_eq!(
            clauses.len(),
            85,
            "the nominal-aware CB input remains untouched"
        );
        let named = std::collections::HashSet::new();
        let converted = cb_to_ht::convert(
            &projected,
            None,
            &named,
            &[],
            &definers,
            &[],
            false,
            &[],
            false,
        );
        assert_eq!(converted.dropped, 0);

        // Marker spelling is never evidence. Without the exact Top definer,
        // the same 85 ground clauses remain and force an honest bridge defer.
        let no_provenance =
            native_nominal_bridge_clauses(&clauses, &nominal_abox, &[], true, false);
        assert_eq!(no_provenance.len(), 85);
        let unprojected = cb_to_ht::convert(
            &no_provenance,
            None,
            &named,
            &[],
            &[],
            &[],
            false,
            &[],
            false,
        );
        assert_eq!(
            unprojected.dropped, 85,
            "the regression reproduces the production gate failure exactly"
        );
        let wrong_definer = DefinerMeta {
            marker: "Q_top".into(),
            kind: DefinerKind::And,
            operands: vec!["A".into()],
            role: None,
            n: None,
        };
        let wrong =
            native_nominal_bridge_clauses(&clauses, &nominal_abox, &[wrong_definer], true, false);
        assert_eq!(wrong.len(), 85);

        // Even beside a valid Q_top definition, an arbitrary Q_* ground fact
        // is retained and counted as unsupported by cb_to_ht.
        let mut adversarial = clauses.clone();
        adversarial.push(JClause {
            body: vec![],
            head: vec![JAtom::Concept {
                concept: "Q_unproven".into(),
                term: JTerm::Ind {
                    name: "individual_0".into(),
                },
            }],
        });
        let fail_closed =
            native_nominal_bridge_clauses(&adversarial, &nominal_abox, &definers, true, false);
        assert_eq!(fail_closed.iter().filter(|clause| clause.body != clause.head).count(), 1,
            "the unproven ground fact remains alongside signature tautologies");
        let converted = cb_to_ht::convert(
            &fail_closed,
            None,
            &named,
            &[],
            &definers,
            &[],
            false,
            &[],
            false,
        );
        assert!(
            converted.dropped > 0,
            "an unproved Q_* ground assertion must reject the bridge candidate"
        );

        // Definer provenance alone is also insufficient: the individual's
        // typed source assertion must independently say Top.
        let mut source_mismatch = nominal_abox;
        source_mismatch.individuals[0].assertions = vec![Concept::Name("A".into())];
        let mismatch =
            native_nominal_bridge_clauses(&clauses, &source_mismatch, &definers, true, false);
        assert_eq!(mismatch.len(), 1);
    }

    #[test]
    fn certified_nominal_object_one_of_and_has_value_convert_losslessly() {
        let _test_env = crate::test_env::write();
        use crate::frontend::syntax::{Concept, Role};
        use crate::json_io::{
            JAtom, JTerm, NominalAboxMeta, NominalIndividualMeta, SourceAxiomKind, SourceAxiomMeta,
        };

        let var = || JTerm::Var { name: "x".into() };
        let ind = |name: &str| JTerm::Ind { name: name.into() };
        let fun = || JTerm::Fun {
            function: "f_has_value".into(),
            arg: Box::new(var()),
        };
        let clauses = vec![
            // Exact ABox and DL7/DL8 copies, all independently carried by the
            // typed nominal payload.
            JClause {
                body: vec![],
                head: vec![JAtom::Concept {
                    concept: "A".into(),
                    term: ind("b"),
                }],
            },
            JClause {
                body: vec![],
                head: vec![JAtom::Concept {
                    concept: "__nom__a".into(),
                    term: ind("a"),
                }],
            },
            JClause {
                body: vec![JAtom::Concept {
                    concept: "__nom__a".into(),
                    term: var(),
                }],
                head: vec![JAtom::Eq {
                    left: var(),
                    right: ind("a"),
                }],
            },
            JClause {
                body: vec![],
                head: vec![JAtom::Concept {
                    concept: "__nom__b".into(),
                    term: ind("b"),
                }],
            },
            JClause {
                body: vec![JAtom::Concept {
                    concept: "__nom__b".into(),
                    term: var(),
                }],
                head: vec![JAtom::Eq {
                    left: var(),
                    right: ind("b"),
                }],
            },
            JClause {
                body: vec![JAtom::Eq {
                    left: ind("a"),
                    right: ind("b"),
                }],
                head: vec![],
            },
            // Variable proxy definitions keep the ObjectOneOf proxy in the
            // converted concept vocabulary after its ground DL7/DL8 copies
            // are projected away.
            JClause {
                body: vec![JAtom::Concept {
                    concept: "OnlyA".into(),
                    term: var(),
                }],
                head: vec![JAtom::Concept {
                    concept: "__nom__a".into(),
                    term: var(),
                }],
            },
            JClause {
                body: vec![JAtom::Concept {
                    concept: "OnlyB".into(),
                    term: var(),
                }],
                head: vec![JAtom::Concept {
                    concept: "__nom__b".into(),
                    term: var(),
                }],
            },
            JClause {
                body: vec![JAtom::Concept {
                    concept: "HasA".into(),
                    term: var(),
                }],
                head: vec![JAtom::Role {
                    role: "r".into(),
                    source: var(),
                    target: fun(),
                }],
            },
            // Existential normalization emits role and filler obligations as
            // separate singleton-head clauses with one common body. A single
            // two-atom head would be disjunctive and must never be folded into
            // the conjunctive existential pair.
            JClause {
                body: vec![JAtom::Concept {
                    concept: "HasA".into(),
                    term: var(),
                }],
                head: vec![JAtom::Concept {
                    concept: "__nom__a".into(),
                    term: fun(),
                }],
            },
        ];
        let nominal_abox = NominalAboxMeta {
            complete: true,
            individuals: vec![
                NominalIndividualMeta {
                    individual: "a".into(),
                    proxies: vec!["__nom__a".into()],
                    assertions: vec![],
                    assertion_markers: vec![],
                },
                NominalIndividualMeta {
                    individual: "b".into(),
                    proxies: vec!["__nom__b".into()],
                    assertions: vec![Concept::Name("A".into())],
                    assertion_markers: vec!["A".into()],
                },
            ],
            same: Vec::new(),
            different: vec![("a".into(), "b".into())],
            role_assertions: vec![],
            negative_role_assertions: vec![],
            unsupported: vec![],
            rule_domain_individuals: Vec::new(),
        };
        let source_axioms = vec![
            SourceAxiomMeta {
                kind: SourceAxiomKind::Equivalent,
                left: Concept::Name("OnlyA".into()),
                right: Concept::Nominal("a".into()),
            },
            SourceAxiomMeta {
                kind: SourceAxiomKind::SubClass,
                left: Concept::Name("HasA".into()),
                right: Concept::Exists(
                    Role::Name("r".into()),
                    Box::new(Concept::Nominal("a".into())),
                ),
            },
            SourceAxiomMeta {
                kind: SourceAxiomKind::Equivalent,
                left: Concept::Name("OnlyB".into()),
                right: Concept::Nominal("b".into()),
            },
        ];
        let bridge = native_nominal_bridge_clauses(&clauses, &nominal_abox, &[], true, false);
        let named = ["A", "OnlyA", "OnlyB", "HasA"]
            .into_iter()
            .map(str::to_string)
            .collect();
        let mut tin = cb_to_ht::convert(
            &bridge,
            None,
            &named,
            &[],
            &[],
            &source_axioms,
            false,
            &[],
            false,
        );
        tin.nominal_abox = nominal_abox;
        assert_eq!(tin.dropped, 0, "the certified bridge view is lossless");
        assert!(tin.concepts.iter().any(|name| name == "__nom__a"));
        assert!(tin.concepts.iter().any(|name| name == "__nom__b"));
        assert!(
            bridge_candidate_from(&tin, true, true),
            "the exact ObjectOneOf/ObjectHasValue input reaches the native bridge"
        );
    }

    #[test]
    fn konclude_bridge_accepts_only_legacy_fast_tableau_fences() {
        let _test_env = crate::test_env::write();
        let mut tin = cb_to_ht::TInput::default();
        assert!(bridge_fences_supported(&tin, false));
        tin.fenced.push(cb_to_ht::Fenced {
            reason: "inverse+number(SHIQ)".into(),
            detail: "legacy fast-tableau fence".into(),
        });
        assert!(bridge_fences_supported(&tin, false));
        tin.fenced.push(cb_to_ht::Fenced {
            reason: "inverse-functional".into(),
            detail: "r".into(),
        });
        assert!(bridge_fences_supported(&tin, false));
        tin.fenced.push(cb_to_ht::Fenced {
            reason: "complex-domain".into(),
            detail: "R -> (A or B)".into(),
        });
        assert!(!bridge_fences_supported(&tin, false));
        assert!(bridge_fences_supported(&tin, true));
        tin.fenced.push(cb_to_ht::Fenced {
            reason: "complex-range".into(),
            detail: "R -> (C or D)".into(),
        });
        assert!(bridge_fences_supported(&tin, true));
        tin.fenced.push(cb_to_ht::Fenced {
            reason: "nominal+inverse(SHOI/SHOIQ)".into(),
            detail: "typed nominal source".into(),
        });
        assert!(
            !bridge_fences_supported(&tin, true),
            "legacy nominal+inverse fence stays closed without exact ABox coverage"
        );
        tin.nominal_abox.complete = true;
        assert!(bridge_fences_supported(&tin, true));
        tin.fenced.push(cb_to_ht::Fenced {
            reason: "irreflexivity".into(),
            detail: "r".into(),
        });
        assert!(
            bridge_fences_supported(&tin, true),
            "irreflexivity reaches the bridge's own nonempty-role certificate"
        );
    }

    #[test]
    fn number_feature_does_not_bypass_bridge_lossless_input_gate() {
        let _test_env = crate::test_env::write();
        let mut tin = cb_to_ht::TInput {
            number: true,
            dropped: 1,
            ..Default::default()
        };
        assert!(
            !bridge_candidate_from(&tin, true, true),
            "a dropped number construct must remain outside the bridge"
        );

        tin.dropped = 0;
        tin.fenced.push(cb_to_ht::Fenced {
            reason: "unsupported-number-shape".into(),
            detail: "synthetic regression".into(),
        });
        assert!(
            !bridge_candidate_from(&tin, true, true),
            "an unsupported number fence must remain outside the bridge"
        );
    }

    #[test]
    fn explicit_general_route_does_not_activate_specialist_state() {
        let _test_env = crate::test_env::write();
        assert!(general_only_route(Some("general")));
        for route in [None, Some("certified"), Some("shoq"), Some("card")] {
            assert!(!general_only_route(route));
        }
        assert!(!should_install_native_abox(false, true, false));
        assert!(should_install_native_abox(false, true, true));
        assert!(should_install_native_abox(false, false, false));
        assert!(!should_install_native_abox(true, false, true));
    }

    #[test]
    fn named_ht_specialists_never_fall_through_to_general_ht() {
        let _test_env = crate::test_env::write();
        assert!(specialist_route_allows(None, false, false, false, false));
        assert!(specialist_route_allows(
            Some("general"),
            false,
            false,
            false,
            false
        ));
        assert!(!specialist_route_allows(
            Some("certified"),
            false,
            false,
            false,
            false
        ));
        // certified admits the bridge and the CB-guarded additive card arm, but
        // NOT a lone SHOQ or QO candidate (those stay bridge-only under the
        // production portfolio; their incomplete onts could otherwise emit a
        // wrong taxonomy on a CB timeout).
        assert!(!specialist_route_allows(
            Some("certified"),
            false,
            true,
            false,
            false
        ));
        assert!(!specialist_route_allows(
            Some("certified"),
            true,
            false,
            false,
            false
        ));
        // A card candidate is enough under certified even with no bridge.
        assert!(specialist_route_allows(
            Some("certified"),
            false,
            false,
            true,
            false
        ));
        assert!(specialist_route_allows(
            Some("certified"),
            true,
            true,
            true,
            false
        ));
        assert!(specialist_route_allows(
            Some("certified"),
            true,
            true,
            true,
            true
        ));
        assert!(specialist_route_allows(
            Some("qo"),
            true,
            false,
            false,
            false
        ));
        assert!(!specialist_route_allows(
            Some("qo"),
            false,
            true,
            true,
            true
        ));
        assert!(specialist_route_allows(
            Some("shoq"),
            false,
            true,
            false,
            false
        ));
        assert!(specialist_route_allows(
            Some("card"),
            false,
            false,
            true,
            false
        ));
        assert!(specialist_route_allows(
            Some("bridge"),
            false,
            false,
            false,
            true
        ));
        assert!(specialist_route_allows(
            Some("features"),
            false,
            false,
            false,
            false
        ));
        assert!(specialist_route_allows(
            Some("full"),
            true,
            true,
            true,
            true
        ));
        assert!(!specialist_route_allows(
            Some("unknown"),
            true,
            true,
            true,
            true
        ));
    }

    /// Build the smallest TInput that carries a first-class `≥n` restriction.
    fn card_def_tin() -> cb_to_ht::TInput {
        let mut tin = cb_to_ht::TInput::default();
        tin.card_defs.push(cb_to_ht::CardDefJson {
            marker: 0,
            min: true,
            n: 2,
            role: 0,
            filler: 1,
            exact: false,
        });
        tin
    }

    #[test]
    fn inverse_functional_fence_requires_exact_equality_clause() {
        let _test_env = crate::test_env::write();
        let mut tin = cb_to_ht::TInput {
            roles: vec!["r".into()],
            ..cb_to_ht::TInput::default()
        };
        assert!(!inverse_functional_clause_retained(&tin, "r"));
        tin.clauses.push(cb_to_ht::HtClause {
            body: vec![
                cb_to_ht::HAtom::Role { r: 0, s: 0, t: 2 },
                cb_to_ht::HAtom::Role { r: 0, s: 1, t: 2 },
            ],
            head: vec![cb_to_ht::HAtom::Eq { s: 0, t: 1 }],
        });
        assert!(inverse_functional_clause_retained(&tin, "r"));
        assert!(!inverse_functional_clause_retained(&tin, "missing"));
    }

    #[test]
    fn card_arm_is_a_candidate_and_certified_admits_it() {
        let _test_env = crate::test_env::write();
        // A reduced cardinality probe: a datatype/inverse-free TInput with a
        // single `≥2 R.C` restriction is a card candidate, and the production
        // portfolio's `certified` mode admits it as the CB-guarded fallback arm
        // that recovers ore_ont_7499 / 9540.
        let tin = card_def_tin();
        let card = card_candidate_from(&tin, true, true, false);
        assert!(card, "≥n restriction must be a card candidate");
        assert!(specialist_route_allows(
            Some("certified"),
            false,
            false,
            card,
            false
        ));
    }

    fn safe_proxy_abox_tin() -> cb_to_ht::TInput {
        use cb_to_ht::{HAtom, HtClause, NativeAboxJson, NativeIndividualJson, TInput};
        TInput {
            concepts: vec!["A".into(), "D".into()],
            roles: vec!["r".into(), "s".into()],
            clauses: vec![
                HtClause {
                    body: vec![HAtom::Role { r: 0, s: 0, t: 1 }],
                    head: vec![HAtom::Role { r: 1, s: 0, t: 1 }],
                },
                HtClause {
                    body: vec![HAtom::Role { r: 1, s: 0, t: 1 }],
                    head: vec![HAtom::Concept {
                        neg: false,
                        c: 1,
                        t: 0,
                    }],
                },
            ],
            native_abox: NativeAboxJson {
                complete: true,
                individuals: vec![
                    NativeIndividualJson {
                        proxies: vec![10],
                        assertions: vec![0],
                        rule_non_bindable: false,
                    },
                    NativeIndividualJson {
                        proxies: vec![11],
                        assertions: vec![0],
                        rule_non_bindable: false,
                    },
                ],
                role_assertions: vec![(0, 0, 1)],
                ..Default::default()
            },
            ..Default::default()
        }
    }

    #[test]
    fn proxy_abox_certificate_is_fail_closed_and_taxonomy_checked() {
        let _test_env = crate::test_env::write();
        use cb_to_ht::HAtom;

        let safe = safe_proxy_abox_tin();
        let certificate = positive_role_proxy_abox_certificate(&safe).expect("safe positive role");
        let exact = TOutput {
            consistent: true,
            subsumptions: vec![["A".into(), "D".into()]],
            unsatisfiable: Vec::new(),
        };
        assert!(proxy_abox_certificate_accepts(&certificate, &exact));

        let missing_domain = TOutput {
            subsumptions: Vec::new(),
            ..exact.clone()
        };
        assert!(!proxy_abox_certificate_accepts(
            &certificate,
            &missing_domain
        ));
        let unsatisfiable = TOutput {
            consistent: true,
            subsumptions: vec![["A".into(), "D".into()]],
            unsatisfiable: vec!["A".into()],
        };
        assert!(!proxy_abox_certificate_accepts(
            &certificate,
            &unsatisfiable
        ));

        let mut positive_universal = safe.clone();
        positive_universal.clauses.push(cb_to_ht::HtClause {
            body: vec![
                HAtom::Concept {
                    neg: false,
                    c: 0,
                    t: 0,
                },
                HAtom::Role { r: 0, s: 0, t: 1 },
            ],
            head: vec![HAtom::Concept {
                neg: false,
                c: 1,
                t: 1,
            }],
        });
        let universal_certificate = positive_role_proxy_abox_certificate(&positive_universal)
            .expect("positive range consequence is structurally certifiable");
        assert!(proxy_abox_certificate_accepts(
            &universal_certificate,
            &exact
        ));
        assert!(!proxy_abox_certificate_accepts(
            &universal_certificate,
            &missing_domain
        ));

        let mut internal_chain = safe.clone();
        internal_chain.concepts.push("__trans__r__".into());
        internal_chain.clauses.push(cb_to_ht::HtClause {
            body: vec![HAtom::Role { r: 0, s: 0, t: 1 }],
            head: vec![HAtom::Concept {
                neg: false,
                c: 2,
                t: 0,
            }],
        });
        internal_chain.clauses.push(cb_to_ht::HtClause {
            body: vec![
                HAtom::Concept {
                    neg: false,
                    c: 2,
                    t: 0,
                },
                HAtom::Role { r: 0, s: 0, t: 1 },
            ],
            head: vec![HAtom::Concept {
                neg: false,
                c: 1,
                t: 0,
            }],
        });
        let internal_certificate = positive_role_proxy_abox_certificate(&internal_chain)
            .expect("internal role-automaton state is structurally certifiable");
        assert!(proxy_abox_certificate_accepts(
            &internal_certificate,
            &exact
        ));
        assert!(!proxy_abox_certificate_accepts(
            &internal_certificate,
            &missing_domain
        ));

        let mut equality = safe;
        equality.clauses.push(cb_to_ht::HtClause {
            body: vec![HAtom::Role { r: 0, s: 0, t: 1 }],
            head: vec![HAtom::Eq { s: 0, t: 1 }],
        });
        assert!(positive_role_proxy_abox_certificate(&equality).is_none());
    }

    #[test]
    fn atomic_component_abox_certificate_projects_only_exact_large_shape() {
        let _test_env = crate::test_env::write();
        use crate::frontend::syntax::Concept;
        use crate::json_io::{NominalAboxMeta, NominalIndividualMeta};

        let tin = cb_to_ht::TInput {
            concepts: vec!["A".into()],
            queries: vec![0],
            ..Default::default()
        };
        let mut meta = NominalAboxMeta {
            complete: true,
            individuals: (0..10_000)
                .map(|index| NominalIndividualMeta {
                    individual: format!("a{index}"),
                    proxies: vec![format!("__nom__a{index}")],
                    assertions: vec![Concept::Name("A".into())],
                    assertion_markers: vec!["A".into()],
                })
                .collect(),
            ..Default::default()
        };
        let certificate = atomic_component_abox_certificate(&tin, &meta)
            .expect("exact role-free atomic ABox must project");
        assert_eq!(certificate.assertion_ids.len(), 10_000);
        assert!(proxy_abox_certificate_accepts(
            &certificate,
            &TOutput {
                consistent: true,
                unsatisfiable: Vec::new(),
                subsumptions: Vec::new(),
            }
        ));

        meta.individuals[0].assertions = vec![Concept::Top];
        assert!(atomic_component_abox_certificate(&tin, &meta).is_none());
    }

    #[test]
    fn tableau_output_requires_exact_pairs_and_moves_them_into_rows() {
        let _test_env = crate::test_env::write();
        assert!(serde_json::from_str::<TOutput>(
            r#"{"consistent":true,"subsumptions":[["A","B","C"]],"unsatisfiable":[]}"#,
        )
        .is_err());

        let out = tableau_to_out(TOutput {
            consistent: true,
            subsumptions: vec![["A".into(), "B".into()], ["A".into(), "C".into()]],
            unsatisfiable: vec!["D".into()],
        });
        assert_eq!(out.subsumptions["A"], ["B", "C"]);
        assert_eq!(out.subsumptions["D"], ["owl:Nothing"]);
    }

    #[test]
    fn card_arm_respects_its_fences() {
        let _test_env = crate::test_env::write();
        let tin = card_def_tin();
        // KM_NO_HT_CARD (ht_card=false) disables the arm entirely.
        assert!(!card_candidate_from(&tin, false, true, false));
        // A datatype ontology is always excluded (no concrete-domain oracle).
        assert!(!card_candidate_from(&tin, true, true, true));
        // A dropped/fenced TInput is not faithful and is excluded.
        let mut dropped = card_def_tin();
        dropped.dropped = 1;
        assert!(!card_candidate_from(&dropped, true, true, false));
        let mut fenced = card_def_tin();
        fenced.fenced.push(cb_to_ht::Fenced {
            reason: "inverse+number(SHIQ)".into(),
            detail: "x".into(),
        });
        assert!(!card_candidate_from(&fenced, true, true, false));
        // Inverse requires BOTH recognition and the normalized role-separation
        // certificate. Recognition alone must never globally weaken the fence.
        let mut inverse = card_def_tin();
        inverse.inverse = true;
        assert!(!card_candidate_from(&inverse, true, false, false));
        assert!(!card_candidate_from(&inverse, true, true, false));
        inverse.inverse_cardinality_role_separable = true;
        assert!(card_candidate_from(&inverse, true, true, false));
        // No card_defs (e.g. the inverse+nominal ore_ont_10702, whose convert
        // refuses the card transform) is never a card candidate.
        let empty = cb_to_ht::TInput::default();
        assert!(!card_candidate_from(&empty, true, true, false));

        // A nominal-bearing card input is admitted only after the typed ABox
        // installer has produced its complete numeric certificate.
        let mut nominal = card_def_tin();
        nominal.nominals.push(7);
        assert!(!card_candidate_from(&nominal, true, true, false));
        nominal.native_abox.complete = true;
        assert!(card_candidate_from(&nominal, true, true, false));
    }

    #[test]
    fn clause_retained_fences_keep_the_card_arm() {
        let _test_env = crate::test_env::write();
        // `rbox.rs` records a row for role constraints the first-class RBox
        // channel cannot express while the frontend still clausifies them
        // exactly. Those markers must not cost the arm (ore_ont_7499 carries an
        // irreflexivity and a complex range), but every other reason still does.
        for retained in [
            "irreflexivity",
            "reflexivity",
            "complex-domain",
            "complex-range",
        ] {
            let mut tin = card_def_tin();
            tin.fenced.push(cb_to_ht::Fenced {
                reason: retained.into(),
                detail: "role".into(),
            });
            assert!(card_fences_supported(&tin), "{retained} must be supported");
            assert!(
                card_candidate_from(&tin, true, true, false),
                "{retained} must keep the card arm"
            );
        }
        for dropped in [
            "inverse+number(SHIQ)",
            "nominal+inverse(SHOI/SHOIQ)",
            "role-constraint",
            "role-chain",
            "inverse-role",
            "inverse-functional",
            "incomplete-nominal-abox",
            "unknown-rbox",
        ] {
            let mut tin = card_def_tin();
            tin.fenced.push(cb_to_ht::Fenced {
                reason: dropped.into(),
                detail: "role".into(),
            });
            assert!(!card_fences_supported(&tin), "{dropped} must fail closed");
            assert!(
                !card_candidate_from(&tin, true, true, false),
                "{dropped} must keep the ont off the card arm"
            );
        }
        // A supported fence next to an unsupported one still declines.
        let mut mixed = card_def_tin();
        for reason in ["irreflexivity", "role-chain"] {
            mixed.fenced.push(cb_to_ht::Fenced {
                reason: reason.into(),
                detail: "role".into(),
            });
        }
        assert!(!card_candidate_from(&mixed, true, true, false));
    }

    #[test]
    fn negative_native_roles_must_be_separate_from_chain_and_transitive_components() {
        let _test_env = crate::test_env::write();
        let mut chained = card_def_tin();
        chained.roles = vec!["left".into(), "right".into(), "target".into()];
        chained.native_abox.complete = true;
        chained.native_abox.negative_role_assertions.push((2, 0, 1));
        chained.chains.push((0, 1, 2));
        assert!(!native_abox_role_automata_separable(&chained));
        assert!(!card_candidate_from(&chained, true, true, false));

        let mut transitive_super = card_def_tin();
        transitive_super.roles = vec!["negative-sub".into(), "transitive-super".into()];
        transitive_super.native_abox.complete = true;
        transitive_super
            .native_abox
            .negative_role_assertions
            .push((0, 0, 1));
        transitive_super.transitive.push(1);
        transitive_super.clauses.push(cb_to_ht::HtClause {
            body: vec![cb_to_ht::HAtom::Role { r: 0, s: 0, t: 1 }],
            head: vec![cb_to_ht::HAtom::Role { r: 1, s: 0, t: 1 }],
        });
        assert!(!native_abox_role_automata_separable(&transitive_super));

        let mut positive_chain = card_def_tin();
        positive_chain.roles = vec!["left".into(), "right".into(), "target".into()];
        positive_chain.native_abox.complete = true;
        positive_chain.native_abox.role_assertions = vec![(0, 0, 1), (1, 1, 2)];
        positive_chain.chains.push((0, 1, 2));
        assert!(!native_abox_role_automata_separable(&positive_chain));
        assert!(!card_candidate_from(&positive_chain, true, true, false));

        // 9540's relevant shape: has_point carries cardinalities/negative facts;
        // is_front and is_back are an inverse pair; unrelated spatial roles are
        // transitive. None of the three negative-role components is non-simple.
        let mut separated = card_def_tin();
        separated.roles = vec![
            "has_point".into(),
            "is_front".into(),
            "is_back".into(),
            "is_completely_inside".into(),
        ];
        separated.native_abox.complete = true;
        separated.native_abox.negative_role_assertions = vec![(0, 0, 1), (1, 0, 1), (2, 1, 0)];
        separated.transitive.push(3);
        separated.clauses.extend([
            cb_to_ht::HtClause {
                body: vec![cb_to_ht::HAtom::Role { r: 1, s: 0, t: 1 }],
                head: vec![cb_to_ht::HAtom::Role { r: 2, s: 1, t: 0 }],
            },
            cb_to_ht::HtClause {
                body: vec![cb_to_ht::HAtom::Role { r: 2, s: 0, t: 1 }],
                head: vec![cb_to_ht::HAtom::Role { r: 1, s: 1, t: 0 }],
            },
        ]);
        assert!(native_abox_role_automata_separable(&separated));
        assert!(card_candidate_from(&separated, true, true, false));
    }

    #[test]
    fn convert_emits_card_defs_for_a_faithful_ge_n_restriction() {
        let _test_env = crate::test_env::write();
        // End-to-end reduced cardinality probe through cb_to_ht::convert: a
        // single `≥2 R.C` CardMeta on a datatype-free, inverse-free clause set
        // produces exactly one first-class card_def, which is what makes the
        // ontology a production card candidate.
        use crate::json_io::CardMeta;
        let named = std::collections::HashSet::new();
        let cards = vec![CardMeta {
            marker: "M".into(),
            min: true,
            n: 2,
            role: "R".into(),
            filler: "C".into(),
        }];
        let tin = cb_to_ht::convert(&[], None, &named, &cards, &[], &[], true, &[], false);
        assert_eq!(tin.card_defs.len(), 1);
        assert!(tin.card_defs[0].min && tin.card_defs[0].n == 2);
        assert!(card_candidate_from(&tin, true, true, false));

        // card_enabled=false (KM_NO_HT_CARD) suppresses the transform entirely.
        let off = cb_to_ht::convert(&[], None, &named, &cards, &[], &[], false, &[], false);
        assert!(off.card_defs.is_empty());
        assert!(!card_candidate_from(&off, true, true, false));
    }

    #[test]
    fn bridge_only_worker_keeps_card_fallback_under_certified() {
        let _test_env = crate::test_env::write();
        // Isolated bridge route: always bridge-only.
        assert!(bridge_only_worker(
            Some("bridge"),
            true,
            false,
            false,
            false,
            false
        ));
        // certified + bridge alone: bridge-only (no card to hand off to).
        assert!(bridge_only_worker(
            Some("certified"),
            true,
            true,
            false,
            false,
            false
        ));
        // certified + bridge AND card: NOT bridge-only, so a bridge defer hands
        // the worker off to the card fallback arm instead of exiting empty.
        assert!(!bridge_only_worker(
            Some("certified"),
            true,
            true,
            false,
            false,
            true
        ));
        // No bridge candidate: never bridge-only.
        assert!(!bridge_only_worker(
            Some("certified"),
            false,
            true,
            false,
            false,
            false
        ));
    }

    #[test]
    fn bridge_answers_are_harvested_immediately_under_trigger_absorption() {
        let _test_env = crate::test_env::write();
        // The proven 3215 closure depends on taking the bridge's finished
        // exact answer without waiting out CB's 225 s fallback budget — but
        // ONLY when the worker is bridge-exclusive (KM_HT_BRIDGE_ONLY), i.e.
        // its answer necessarily carries the bridge's complete-answer-or-defer
        // guarantee.
        assert_eq!(ht_acceptance_budget(true, true, false, 20.0, 225.0), 0.0);
        assert_eq!(ht_acceptance_budget(true, true, true, 20.0, 225.0), 0.0);
        // Fast certify-or-defer arms keep the short SHOQ budget; the plain HT
        // racer keeps the full fallback budget.
        assert_eq!(ht_acceptance_budget(false, false, true, 20.0, 225.0), 20.0);
        assert_eq!(
            ht_acceptance_budget(false, false, true, 300.0, 225.0),
            225.0
        );
        assert_eq!(
            ht_acceptance_budget(false, false, false, 20.0, 225.0),
            225.0
        );
    }

    /// Regression: under trigger absorption a NON-bridge-exclusive worker (the
    /// certified production portfolio may carry a card arm as the bridge-defer
    /// fallback, and manual trigger-absorb env combinations can carry legacy or
    /// specialist arms) must NOT get the instant harvest: its answer can come
    /// from an arm without the bridge's complete-answer-or-defer guarantee,
    /// and accepting it at 0 s would let it preempt a healthy CB run instead
    /// of only ever replacing a CB timeout.
    #[test]
    fn non_bridge_exclusive_workers_keep_their_budgets_under_trigger_absorption() {
        let _test_env = crate::test_env::write();
        // bridge+card certified worker: fast-certify short budget, not 0.
        assert_eq!(ht_acceptance_budget(true, false, true, 20.0, 225.0), 20.0);
        // manual trigger-absorb worker with a legacy arm: full fallback budget.
        assert_eq!(ht_acceptance_budget(true, false, false, 20.0, 225.0), 225.0);
    }

    #[test]
    fn large_synchronous_bridge_limits_speculative_cb_to_one_thread() {
        let _test_env = crate::test_env::write();
        assert_eq!(
            limit_synchronous_bridge_competitor(Some(15), Some(54_974), false),
            Some(1)
        );
        assert_eq!(
            limit_synchronous_bridge_competitor(Some(15), Some(49_999), false),
            Some(15)
        );
        assert_eq!(
            limit_synchronous_bridge_competitor(Some(15), None, false),
            Some(15)
        );
    }

    #[test]
    fn typed_nominal_bridge_limits_speculative_cb_below_large_threshold() {
        let _test_env = crate::test_env::write();
        // ORE 10621 has 41,647 active classes, below the legacy 50k cutoff,
        // but its typed nominal bridge is serial and exact. One speculative CB
        // thread preserves the honest fallback while avoiding the measured
        // 15-thread 16.8-GiB contention that makes both arms time out.
        assert_eq!(
            limit_synchronous_bridge_competitor(Some(15), Some(41_647), true),
            Some(1)
        );
        // Complete typed-nominal payloads remain conservative at every size.
        assert_eq!(
            limit_synchronous_bridge_competitor(Some(15), Some(1_507), true),
            Some(1)
        );
        // Neither class count nor a generic bridge is enough below 50k. This
        // keeps ordinary production portfolios and manual HT combinations on
        // their existing reservation policy.
        assert_eq!(
            limit_synchronous_bridge_competitor(Some(15), Some(41_647), false),
            Some(15)
        );
    }

    #[test]
    fn typed_nominal_competitor_gate_requires_complete_exclusive_payload() {
        let _test_env = crate::test_env::write();
        use crate::json_io::NominalIndividualMeta;

        let mut tin = cb_to_ht::TInput::default();
        assert!(!typed_nominal_bridge_exclusive(&tin, true));
        tin.nominal_abox.complete = true;
        tin.nominal_abox.individuals.push(NominalIndividualMeta {
            individual: "a".into(),
            proxies: vec!["__nom__a".into()],
            assertions: vec![],
            assertion_markers: vec![],
        });
        assert!(typed_nominal_bridge_exclusive(&tin, true));
        assert!(
            !typed_nominal_bridge_exclusive(&tin, false),
            "a worker with any other answer arm keeps the ordinary reservation"
        );
        tin.nominal_abox.unsupported.push("coverage gap".into());
        assert!(
            !typed_nominal_bridge_exclusive(&tin, true),
            "incomplete typed coverage must never alter scheduling"
        );
    }
}
