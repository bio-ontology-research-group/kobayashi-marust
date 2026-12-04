//! Anytime classification: `km classify --time-limit SECONDS` and
//! `--memory-limit GB` (docs/ANYTIME.md).
//!
//! The limited run is a supervisor around the normal one. It starts the
//! unchanged `km classify` (without the limit options) as a child process
//! and, beside it, computes sound lower bounds of the answer in its own
//! threads:
//!
//! * stage A, the reflexive-transitive closure of the told subsumptions
//!   `A(x) → B(x)` and `A(x) → ⊥` of the clause set;
//! * stage B, EL completion of the clauses inside the EL normal forms, the
//!   others left out (a subset of the clause set entails nothing the whole
//!   set does not, also for unsatisfiable classes and for inconsistency);
//! * stage C, the subsumptions the CB engine of the child has already
//!   derived, written by the engine as snapshot files
//!   ([`CbSnapshotter`]) that are replaced by an atomic rename, so a reader
//!   never sees a half-written one.
//!
//! When the child finishes inside the limits, its answer is published
//! unchanged with the mark `complete`. When a limit is hit, every process of
//! the tree is killed and the union of the lower bounds is published marked
//! incomplete. Without the options none of this code runs.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::io::{BufRead, BufReader, Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use super::frontend_run::Meta;

/// The directory the CB engine writes its snapshots to (set by the anytime
/// supervisor for its child, inherited by every worker).
pub const SNAPSHOT_DIR_ENV: &str = "KM_ANYTIME_SNAPSHOT_DIR";
/// Environment form of `--time-limit` (seconds).
pub const TIME_LIMIT_ENV: &str = "KM_TIME_LIMIT";
/// Environment form of `--memory-limit` (GB, 10^9 bytes).
pub const MEMORY_LIMIT_ENV: &str = "KM_MEMORY_LIMIT";
/// The marker a child writes when one of its routes saturates a clause set
/// that is not a consequence of the source (an over-approximated ABox, a
/// one-sorted data stream): the supervisor then reads no snapshot at all.
const POISON_FILE: &str = "POISON";
const SNAPSHOT_FORMAT: &str = "km-anytime-cb-v1";

/// The limits of one run.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Limits {
    pub time_s: Option<f64>,
    pub memory_gb: Option<f64>,
}

impl Limits {
    pub fn any(&self) -> bool {
        self.time_s.is_some() || self.memory_gb.is_some()
    }
}

fn positive(value: &str, what: &str) -> Result<f64, String> {
    match value.trim().parse::<f64>() {
        Ok(v) if v.is_finite() && v > 0.0 => Ok(v),
        _ => Err(format!("{what} requires a positive number, got {value:?}")),
    }
}

/// Read the limit options (and their environment forms) out of the
/// `classify` arguments. Returns the limits and the remaining arguments,
/// which are the arguments of the unlimited child run.
pub fn take_limits(args: &[String]) -> Result<(Limits, Vec<String>), String> {
    let mut limits = Limits::default();
    if let Ok(v) = std::env::var(TIME_LIMIT_ENV) {
        if !v.is_empty() {
            limits.time_s = Some(positive(&v, TIME_LIMIT_ENV)?);
        }
    }
    if let Ok(v) = std::env::var(MEMORY_LIMIT_ENV) {
        if !v.is_empty() {
            limits.memory_gb = Some(positive(&v, MEMORY_LIMIT_ENV)?);
        }
    }
    let mut rest = Vec::with_capacity(args.len());
    let mut i = 0;
    while i < args.len() {
        let a = args[i].as_str();
        if a == "--time-limit" || a == "--memory-limit" {
            let Some(v) = args.get(i + 1) else {
                return Err(format!("{a} requires a positive number"));
            };
            let v = positive(v, a)?;
            if a == "--time-limit" {
                limits.time_s = Some(v);
            } else {
                limits.memory_gb = Some(v);
            }
            i += 2;
            continue;
        }
        if let Some(v) = a.strip_prefix("--time-limit=") {
            limits.time_s = Some(positive(v, "--time-limit")?);
        } else if let Some(v) = a.strip_prefix("--memory-limit=") {
            limits.memory_gb = Some(positive(v, "--memory-limit")?);
        } else {
            rest.push(args[i].clone());
        }
        i += 1;
    }
    Ok((limits, rest))
}

// ---------------------------------------------------------------------------
// worker side: CB snapshots
// ---------------------------------------------------------------------------

static POISONED: AtomicBool = AtomicBool::new(false);

fn snapshot_dir() -> Option<PathBuf> {
    if POISONED.load(Ordering::Relaxed) {
        return None;
    }
    std::env::var_os(SNAPSHOT_DIR_ENV)
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .filter(|p| p.is_dir())
}

/// Called by a route that saturates a clause set stronger than the source:
/// nothing derived from now on, nor anything already written, may be
/// harvested. Writes the poison marker and stops all further snapshots of
/// this process and of the workers it starts later.
pub fn poison(reason: &str) {
    if let Some(dir) = std::env::var_os(SNAPSHOT_DIR_ENV).filter(|v| !v.is_empty()) {
        let _ = std::fs::write(Path::new(&dir).join(POISON_FILE), reason.as_bytes());
        std::env::remove_var(SNAPSHOT_DIR_ENV);
    }
    POISONED.store(true, Ordering::Relaxed);
}

/// Periodic writer of one CB engine's derived subsumptions. Each call to
/// [`CbSnapshotter::offer`] that is due replaces the engine's snapshot file
/// by writing a temporary file and renaming it over the old one; the rename
/// is atomic, so the reader sees either the previous or the new complete
/// file. A file is valid only if it parses whole and names its format.
pub struct CbSnapshotter {
    path: PathBuf,
    tmp: PathBuf,
    last: Option<Instant>,
    interval: Duration,
}

impl CbSnapshotter {
    /// `None` unless the anytime supervisor asked for snapshots.
    pub fn new(shard: usize) -> Option<CbSnapshotter> {
        let dir = snapshot_dir()?;
        let id = format!("cb-{}-{shard}", std::process::id());
        Some(CbSnapshotter {
            path: dir.join(format!("{id}.json")),
            tmp: dir.join(format!(".{id}.tmp")),
            last: None,
            interval: Duration::from_millis(200),
        })
    }

    /// Whether a snapshot is due (the caller then builds the rows).
    pub fn due(&self) -> bool {
        self.last.is_none_or(|t| t.elapsed() >= self.interval)
    }

    /// Write `rows` (the engine's root-context subsumptions: every entry was
    /// derived, so it is entailed) unless the engine has refuted the
    /// ontology, whose rows the supervisor does not read from snapshots.
    pub fn write(&mut self, rows: &[(String, Vec<String>)], inconsistent: bool) {
        if inconsistent || snapshot_dir().is_none() {
            return;
        }
        let t0 = Instant::now();
        #[derive(serde::Serialize)]
        struct Snap<'a> {
            format: &'a str,
            rows: &'a [(String, Vec<String>)],
        }
        let ok = std::fs::File::create(&self.tmp)
            .and_then(|f| {
                let mut w = std::io::BufWriter::new(f);
                serde_json::to_writer(&mut w, &Snap { format: SNAPSHOT_FORMAT, rows })
                    .map_err(std::io::Error::other)?;
                w.flush()
            })
            .is_ok();
        if ok {
            let _ = std::fs::rename(&self.tmp, &self.path);
        }
        // Keep the cost of snapshots near a tenth of the run.
        self.interval = Duration::from_millis(200).max(t0.elapsed() * 10);
        self.last = Some(Instant::now());
    }
}

thread_local! {
    /// The snapshot writer of the CB engine running on this thread.
    static ENGINE_SNAP: std::cell::RefCell<Option<CbSnapshotter>> =
        const { std::cell::RefCell::new(None) };
}

/// Installs a [`CbSnapshotter`] for the CB engine on the current thread
/// (when `enabled` and the supervisor asked) and removes it on drop.
pub struct EngineSnapGuard(bool);

impl EngineSnapGuard {
    pub fn install(enabled: bool, shard: usize) -> EngineSnapGuard {
        let snap = if enabled { CbSnapshotter::new(shard) } else { None };
        let installed = snap.is_some();
        if installed {
            ENGINE_SNAP.with(|c| *c.borrow_mut() = snap);
        }
        EngineSnapGuard(installed)
    }
}

impl Drop for EngineSnapGuard {
    fn drop(&mut self) {
        if self.0 {
            ENGINE_SNAP.with(|c| *c.borrow_mut() = None);
        }
    }
}

/// Called by the CB engine between rounds of its message fixpoint and after
/// each seeded query: when a snapshot is due on this thread, `rows` builds
/// the engine's current root-context subsumptions and the snapshot is
/// written. Costs one thread-local read otherwise.
pub fn engine_progress<F: FnOnce() -> (Vec<(String, Vec<String>)>, bool)>(rows: F) {
    ENGINE_SNAP.with(|c| {
        let mut c = c.borrow_mut();
        if let Some(s) = c.as_mut() {
            if s.due() {
                let (rows, inconsistent) = rows();
                s.write(&rows, inconsistent);
            }
        }
    });
}

#[derive(serde::Deserialize)]
struct SnapIn {
    format: String,
    rows: Vec<(String, Vec<String>)>,
}

/// Every valid CB snapshot in `dir`, or nothing when a route poisoned it.
fn read_snapshots(dir: &Path) -> (Vec<(String, Vec<String>)>, usize, bool) {
    if dir.join(POISON_FILE).exists() {
        return (Vec::new(), 0, true);
    }
    let mut rows = Vec::new();
    let mut files = 0;
    if let Ok(rd) = std::fs::read_dir(dir) {
        for entry in rd.flatten() {
            let name = entry.file_name();
            let name = name.to_string_lossy();
            if !(name.starts_with("cb-") && name.ends_with(".json")) {
                continue;
            }
            let Ok(bytes) = std::fs::read(entry.path()) else { continue };
            match serde_json::from_slice::<SnapIn>(&bytes) {
                Ok(s) if s.format == SNAPSHOT_FORMAT => {
                    files += 1;
                    rows.extend(s.rows);
                }
                _ => {}
            }
        }
    }
    // The poison marker may have been written while the files were read.
    if dir.join(POISON_FILE).exists() {
        return (Vec::new(), 0, true);
    }
    (rows, files, false)
}

// ---------------------------------------------------------------------------
// lower bounds (stages A and B)
// ---------------------------------------------------------------------------

type Rows = BTreeMap<String, BTreeSet<String>>;

const BOTTOM: &str = "owl:Nothing";
const TOP: &str = "owl:Thing";

/// A lower bound ready to print: computed in the background, so that only
/// the stage C rows remain to be merged when a limit is reached.
struct Prepared {
    /// The merged, closed rows in internal names (stage C rows are merged
    /// against them).
    rows: Rows,
    answer: Partial,
    /// Rows contributed by each stage (diagnostics).
    told_rows: usize,
    el_rows: usize,
    note: String,
}

#[derive(Default)]
struct Bounds {
    meta: Option<Arc<Meta>>,
    /// Why no lower bound can be computed (frontend failure, unsound stream).
    unavailable: Option<String>,
    prepared: Option<Arc<Prepared>>,
    /// Measured cost of writing the prepared answer to a sink.
    write_cost: Duration,
}

/// Which stages contribute (`KM_ANYTIME_STAGES`, default `ABC`; for
/// measuring what each stage recovers).
fn stage_enabled(stage: char) -> bool {
    std::env::var("KM_ANYTIME_STAGES").map_or(true, |v| v.contains(stage))
}

/// The clause set and side data of the frontend for the lower bounds: the
/// automatic route's configuration, after the same source rewrites the
/// classification applies first (lenient input, builtin IRI aliases).
fn frontend(ont: &Path) -> Result<(Vec<crate::json_io::JClause>, Meta), String> {
    let prepared = super::input::prepare_for_reasoning(ont).map_err(|e| e.to_string())?;
    let mut text = std::fs::read_to_string(prepared.path()).map_err(|e| e.to_string())?;
    if crate::frontend::lenient::enabled() {
        let rewritten = match crate::frontend::lenient::rewrite_source(&text) {
            Ok((std::borrow::Cow::Owned(t), _notes)) => Some(t),
            _ => None,
        };
        if let Some(t) = rewritten {
            text = t;
        }
    }
    let canonical = match crate::frontend::builtin_aliases::canonicalize(&text) {
        Ok(std::borrow::Cow::Owned(t)) => Some(t),
        _ => None,
    };
    if let Some(t) = canonical {
        text = t;
    }
    let _env_guard = crate::routing::EnvironmentGuard::capture();
    std::env::set_var("KM_ROUTE", crate::routing::Route::Auto.as_str());
    let result = crate::frontend::ofn_to_clauses_for_classifier(&text)
        .map_err(|e| format!("frontend: {}", e.0))?;
    let meta = Meta {
        iri_map: result.iri_map,
        named: result.named,
        declared: result.declared,
        el_rbox_safe: result.el_rbox_safe,
        abox_inconsistent: result.abox_inconsistent,
        asserted_classes: result.asserted_classes,
        profile: result.profile,
        route: result.route,
        uncarried_data_assertions: result.uncarried_data_assertions,
        dropped_source_axioms: result.dropped_source_axioms,
        route_approximations: result.route_approximations,
        one_sorted_data_successors: result.one_sorted_data_successors,
        rbox: result.rbox,
        nominal_abox: result.nominal_abox,
        data_roles: result.data_roles,
        separable_abox_export: result.separable_abox_export,
    };
    Ok((result.clauses, meta))
}

fn var_concept(atom: &crate::json_io::JAtom) -> Option<(&str, &str)> {
    match atom {
        crate::json_io::JAtom::Concept { concept, term: crate::json_io::JTerm::Var { name } } => {
            Some((concept.as_str(), name.as_str()))
        }
        _ => None,
    }
}

/// Stage A: the told subsumptions `A(x) → B(x)`, `A(x) → ⊥` and `→ B(x)`
/// (read as `⊤ ⊑ B`) of the clause set, transitively closed.
fn told_closure(clauses: &[crate::json_io::JClause]) -> Rows {
    let mut edges: HashMap<&str, BTreeSet<&str>> = HashMap::new();
    for c in clauses {
        let sub = match c.body.as_slice() {
            [] => Some((TOP, None)),
            [atom] => var_concept(atom).map(|(a, x)| (a, Some(x))),
            _ => None,
        };
        let Some((sub, var)) = sub else { continue };
        match c.head.as_slice() {
            [] if var.is_some() => {
                edges.entry(sub).or_default().insert(BOTTOM);
            }
            [atom] => {
                if let Some((sup, y)) = var_concept(atom) {
                    if var.is_none_or(|x| x == y) && sup != sub {
                        edges.entry(sub).or_default().insert(sup);
                    }
                }
            }
            _ => {}
        }
    }
    let top_supers: Vec<&str> = edges.get(TOP).map(|s| s.iter().copied().collect()).unwrap_or_default();
    let mut rows = Rows::new();
    let mut stack = Vec::new();
    for &start in edges.keys() {
        let mut seen: BTreeSet<&str> = BTreeSet::new();
        stack.clear();
        stack.push(start);
        stack.extend(top_supers.iter().copied());
        while let Some(n) = stack.pop() {
            if n != start && !seen.insert(n) {
                continue;
            }
            if let Some(next) = edges.get(n) {
                stack.extend(next.iter().copied().filter(|m| !seen.contains(m)));
            }
        }
        seen.remove(start);
        if !seen.is_empty() {
            rows.insert(start.to_string(), seen.into_iter().map(str::to_string).collect());
        }
    }
    rows
}

/// Stage B: EL completion of the EL clauses alone.
fn el_subset(clauses: Vec<crate::json_io::JClause>, meta: &Meta) -> Result<(Rows, bool, usize), String> {
    let mut clauses = clauses;
    let mut left_out = 0usize;
    // Leaving a clause out can leave the half of an existential whose other
    // half was residual; repeat until the rest is entirely EL.
    for _ in 0..4 {
        let residual = crate::elcomplete::el_residual_indices(&clauses)
            .ok_or("no EL normal form")?;
        if residual.is_empty() {
            break;
        }
        left_out += residual.len();
        let drop: std::collections::HashSet<usize> = residual.into_iter().collect();
        clauses = clauses
            .into_iter()
            .enumerate()
            .filter(|(i, _)| !drop.contains(i))
            .map(|(_, c)| c)
            .collect();
    }
    let _env_guard = crate::routing::EnvironmentGuard::capture();
    for key in ["KM_ELC_CERT", "KM_ELC_LEAN_CERT_OUT", "KM_ELC_LEAN_CERT_CHECKER", "KM_ELC_LEAN_REQUIRED"] {
        std::env::remove_var(key);
    }
    let res = crate::elcomplete::classify(clauses).ok_or("EL completion declined")?;
    if !res.unresolved.is_empty() {
        return Err("EL completion left residue".into());
    }
    // Only rows between classes of the source signature can be published.
    let public: std::collections::HashSet<&str> =
        meta.declared.iter().chain(meta.named.iter()).map(String::as_str).collect();
    let mut rows = Rows::new();
    for (a, sups) in res.subsumptions {
        if !public.contains(a.as_str()) {
            continue;
        }
        let sups: BTreeSet<String> = sups
            .into_iter()
            .filter(|b| super::is_bottom(b) || public.contains(b.as_str()))
            .collect();
        if !sups.is_empty() {
            rows.insert(a, sups);
        }
    }
    Ok((rows, res.inconsistent, left_out))
}

fn sum_rows(rows: &Rows) -> usize {
    rows.values().map(BTreeSet::len).sum()
}

/// Rows in internal names as an answer in output names, mapped exactly as
/// the normal answer is (`map_engine_out_to_evidence`: generated names
/// dropped, ⊥ rows become unsatisfiable classes, an unsatisfiable asserted
/// class is an inconsistency), unsatisfiable classes without rows of their
/// own, then lenient unescaping and `--iris full`.
fn to_answer(meta: &Meta, rows: &Rows, ctx: &Context) -> Option<Partial> {
    let engine_out = super::EngineOut {
        subsumptions: rows.iter().map(|(a, s)| (a.clone(), s.iter().cloned().collect())).collect(),
        compact_subsumptions: None,
        inconsistent: false,
        dropped: 0,
        unresolved: Vec::new(),
        pair_form: true,
        worker_model_path: None,
        worker_model_payload: None,
    };
    let mut evidence = super::map_engine_out_to_evidence(engine_out, meta, false, true, false).ok()?;
    if !evidence.classification.consistent {
        return Some(inconsistent_answer(ctx));
    }
    super::drop_unsatisfiable_rows(&mut evidence);
    if crate::frontend::lenient::enabled() {
        super::unescape_classification_evidence(&mut evidence);
    }
    let mut c = evidence.classification;
    if let Some(names) = &ctx.full_iris {
        names.classification(&mut c);
    }
    c.subsumptions.sort();
    c.subsumptions.dedup();
    c.unsatisfiable.sort();
    c.unsatisfiable.dedup();
    let dropped = (meta.uncarried_data_assertions + meta.dropped_source_axioms.values().sum::<u64>()) as usize;
    Some(Partial {
        consistent: None,
        subsumptions: c.subsumptions,
        unsatisfiable: c.unsatisfiable,
        dropped,
        complete: false,
    })
}

/// The complete answer of an inconsistent ontology (the normal answer's
/// shape: no subsumptions, every class unsatisfiable).
fn inconsistent_answer(ctx: &Context) -> Partial {
    let mut classes = ctx
        .ontology
        .as_deref()
        .and_then(|p| super::inconsistent_unsatisfiable_classes(p).ok())
        .unwrap_or_default();
    if let Some(names) = &ctx.full_iris {
        let mut c = super::Classification {
            consistent: false,
            subsumptions: Vec::new(),
            unsatisfiable: classes,
            dropped: 0,
            approximate: None,
        };
        names.classification(&mut c);
        classes = c.unsatisfiable;
    }
    Partial { consistent: Some(false), subsumptions: Vec::new(), unsatisfiable: classes, dropped: 0, complete: true }
}

/// Output context shared by the lower-bound thread and the supervisor.
struct Context {
    ontology: Option<PathBuf>,
    full_iris: Option<super::output_names::FullIris>,
    lines: bool,
}

/// Cost of writing `answer` (to a sink; real output is slower).
/// Cost of writing `answer`, measured by writing it to a scratch file in the
/// run directory (removed at once).
fn measure_write(answer: &Partial, lines: bool) -> Duration {
    let path = super::tmpfile::TempPath::new(".anytime-write-probe");
    let t0 = Instant::now();
    if let Ok(f) = std::fs::File::create(path.path()) {
        let mut w = std::io::BufWriter::with_capacity(1 << 20, f);
        let _ = write_answer(&mut w, answer, lines, false, "time limit");
        let _ = w.flush();
    }
    t0.elapsed()
}

/// Keep only the rows between classes of the source signature (and ⊥): the
/// only rows the answer can show, and the only ones stage C is merged with.
fn public_rows(meta: &Meta, mut rows: Rows) -> Rows {
    let public: std::collections::HashSet<&str> =
        meta.declared.iter().chain(meta.named.iter()).map(String::as_str).collect();
    rows.retain(|a, _| public.contains(a.as_str()));
    for sups in rows.values_mut() {
        sups.retain(|b| super::is_bottom(b) || public.contains(b.as_str()));
    }
    rows
}

fn lower_bounds(ont: PathBuf, shared: Arc<Mutex<Bounds>>, ctx: Arc<Context>) {
    let set = |f: &mut dyn FnMut(&mut Bounds)| {
        let mut g = shared.lock().unwrap_or_else(|e| e.into_inner());
        f(&mut g);
    };
    let publish = |prepared: Prepared| {
        let cost = measure_write(&prepared.answer, ctx.lines);
        let prepared = Arc::new(prepared);
        set(&mut |b| {
            b.prepared = Some(prepared.clone());
            b.write_cost = cost;
        });
    };
    let (clauses, meta) = match frontend(&ont) {
        Ok(v) => v,
        Err(e) => {
            set(&mut |b| b.unavailable = Some(e.clone()));
            return;
        }
    };
    // A one-sorted stream reads data successors as objects and is stronger
    // than the ontology: nothing derived from it is safe to publish.
    if meta.one_sorted_data_successors {
        set(&mut |b| b.unavailable = Some("one-sorted clause stream".into()));
        return;
    }
    let meta = Arc::new(meta);
    set(&mut |b| b.meta = Some(meta.clone()));
    // Stage A.
    let told = public_rows(&meta, told_closure(&clauses));
    let told_rows = sum_rows(&told);
    if let Some(answer) = to_answer(&meta, &told, &ctx) {
        let done = answer.complete;
        publish(Prepared {
            rows: if done { Rows::new() } else { told.clone() },
            answer,
            told_rows,
            el_rows: 0,
            note: "told closure".into(),
        });
        if done {
            return;
        }
    }
    if !stage_enabled('B') {
        return;
    }
    // Stage B.
    match el_subset(clauses, &meta) {
        Ok((el, inconsistent, left_out)) => {
            let el_rows = sum_rows(&el);
            if inconsistent {
                // An inconsistency of a subset of the clauses is the
                // ontology's: the whole answer is known.
                publish(Prepared {
                    rows: Rows::new(),
                    answer: inconsistent_answer(&ctx),
                    told_rows,
                    el_rows,
                    note: "the EL part of the ontology is inconsistent".into(),
                });
                return;
            }
            // Every told clause is in the EL normal forms, so the EL rows
            // contain the told closure.
            drop(told);
            let rows = el;
            if let Some(answer) = to_answer(&meta, &rows, &ctx) {
                publish(Prepared {
                    rows,
                    answer,
                    told_rows,
                    el_rows,
                    note: format!("told closure, EL part ({left_out} non-EL clauses left out)"),
                });
            }
        }
        Err(e) => {
            if std::env::var_os("KM_ANYTIME_DEBUG").is_some() {
                eprintln!("KM_ANYTIME EL part declined: {e}");
            }
        }
    }
}

// ---------------------------------------------------------------------------
// process tree
// ---------------------------------------------------------------------------

#[cfg(target_os = "linux")]
mod tree {
    use std::collections::HashMap;

    /// `(pid, ppid, state)` of every process, from `/proc/<pid>/stat`.
    fn processes() -> Vec<(i32, i32, u8)> {
        let mut out = Vec::new();
        let Ok(rd) = std::fs::read_dir("/proc") else { return out };
        for e in rd.flatten() {
            let Some(pid) = e.file_name().to_str().and_then(|s| s.parse::<i32>().ok()) else { continue };
            let Ok(stat) = std::fs::read_to_string(format!("/proc/{pid}/stat")) else { continue };
            let Some(close) = stat.rfind(')') else { continue };
            let mut fields = stat[close + 1..].split_whitespace();
            let state = fields.next().and_then(|s| s.bytes().next()).unwrap_or(b'?');
            let ppid = fields.next().and_then(|s| s.parse::<i32>().ok()).unwrap_or(0);
            out.push((pid, ppid, state));
        }
        out
    }

    /// Live (non-zombie) descendants of `root`.
    pub fn descendants(root: i32) -> Vec<i32> {
        let procs = processes();
        let mut children: HashMap<i32, Vec<(i32, u8)>> = HashMap::new();
        for &(pid, ppid, state) in &procs {
            children.entry(ppid).or_default().push((pid, state));
        }
        let mut out = Vec::new();
        let mut stack = vec![root];
        while let Some(p) = stack.pop() {
            if let Some(kids) = children.get(&p) {
                for &(k, state) in kids {
                    stack.push(k);
                    if state != b'Z' && state != b'X' {
                        out.push(k);
                    }
                }
            }
        }
        out
    }

    /// Resident bytes of `root` and all its descendants.
    pub fn rss_bytes(root: i32) -> u64 {
        let page = unsafe { libc::sysconf(libc::_SC_PAGESIZE) }.max(4096) as u64;
        let mut total = 0;
        for pid in std::iter::once(root).chain(descendants(root)) {
            if let Ok(statm) = std::fs::read_to_string(format!("/proc/{pid}/statm")) {
                if let Some(pages) = statm.split_whitespace().nth(1).and_then(|s| s.parse::<u64>().ok()) {
                    total += pages * page;
                }
            }
        }
        total
    }

    /// SIGKILL every descendant until none is left, then reap the zombies
    /// (this process is their subreaper).
    pub fn kill_all(root: i32) {
        for _ in 0..50 {
            let live = descendants(root);
            if live.is_empty() {
                break;
            }
            for pid in live {
                unsafe {
                    libc::kill(pid, libc::SIGKILL);
                }
            }
            std::thread::sleep(std::time::Duration::from_millis(2));
            reap();
        }
        reap();
    }

    pub fn reap() {
        loop {
            let r = unsafe { libc::waitpid(-1, std::ptr::null_mut(), libc::WNOHANG) };
            if r <= 0 {
                break;
            }
        }
    }

    pub fn become_subreaper() {
        unsafe {
            libc::prctl(libc::PR_SET_CHILD_SUBREAPER, 1, 0, 0, 0);
        }
    }
}

#[cfg(not(target_os = "linux"))]
mod tree {
    pub fn descendants(_root: i32) -> Vec<i32> { Vec::new() }
    pub fn rss_bytes(_root: i32) -> u64 { 0 }
    pub fn kill_all(_root: i32) {}
    pub fn reap() {}
    pub fn become_subreaper() {}
}

// ---------------------------------------------------------------------------
// the supervisor
// ---------------------------------------------------------------------------

/// The classify options the supervisor itself needs to know.
struct Options {
    lines: bool,
    graph_edges: bool,
    full_iris: bool,
    ontology: Option<String>,
}

const VALUE_OPTIONS: &[&str] = &[
    "--iris", "--route", "--format", "--cbalg-checker", "--export-model",
    "--export-model-budget", "--el-front-checker",
];

fn refuse(message: &str) -> ! {
    eprintln!("{message}");
    std::process::exit(2);
}

/// Refuse the combinations the anytime mode does not support (exit 2) and
/// read the output options.
fn check_options(args: &[String]) -> Options {
    let mut o = Options {
        lines: false,
        graph_edges: std::env::var("KM_JSON_GRAPH_EDGES").is_ok_and(|v| v == "1"),
        full_iris: std::env::var("KM_IRIS").is_ok_and(|v| v == "full"),
        ontology: None,
    };
    let checker_env = [
        ("KM_LEAN_CHECKERS", "KM_LEAN_CHECKERS"),
        ("KM_CB_CBALG_CHECKER", "KM_CB_CBALG_CHECKER"),
    ];
    for (key, name) in checker_env {
        if std::env::var_os(key).is_some_and(|v| !v.is_empty()) {
            refuse(&format!("--time-limit and --memory-limit cannot be combined with {name}: a checked answer is never partial"));
        }
    }
    for key in ["KM_FINITE_COVER_CHECK", "KM_CLASSIFICATION_CHECK", "KM_FRONTEND_CHECK"] {
        if std::env::var(key).as_deref() == Ok("1") {
            refuse(&format!("--time-limit and --memory-limit cannot be combined with {key}=1: a checked answer is never partial"));
        }
    }
    let mut i = 0;
    while i < args.len() {
        let a = args[i].as_str();
        let base = a.split('=').next().unwrap_or(a);
        match base {
            "--certified" | "--cbalg-checker" | "--el-front-checker" => refuse(&format!(
                "--time-limit and --memory-limit cannot be combined with {base}: a certified answer is never partial"
            )),
            "--realize" | "--properties" | "--data-properties" | "--values" | "--different" | "--top"
            | "--export-model" | "--export-model-budget" => refuse(&format!(
                "--time-limit and --memory-limit support the class taxonomy only; {base} cannot be combined with them"
            )),
            "--lines" => o.lines = true,
            "--json-edges" => o.graph_edges = true,
            "--iris" => {
                let v = if a.contains('=') {
                    a.split_once('=').map(|x| x.1).unwrap_or("")
                } else {
                    args.get(i + 1).map(String::as_str).unwrap_or("")
                };
                o.full_iris = v == "full";
            }
            _ => {}
        }
        if VALUE_OPTIONS.contains(&a) {
            i += 2;
            continue;
        }
        if !a.starts_with('-') && o.ontology.is_none() {
            o.ontology = Some(a.to_string());
        }
        i += 1;
    }
    o
}

/// Classification options that only set the environment the frontend reads;
/// the supervisor applies them for its own lower-bound frontend.
fn apply_frontend_options(args: &[String]) {
    let mut i = 0;
    while i < args.len() {
        let a = args[i].as_str();
        match a {
            "--format" => {
                if let Some(v) = args.get(i + 1) {
                    std::env::set_var("KM_INPUT_FORMAT", v);
                }
                i += 1;
            }
            "--unknown-datatypes=strict" => std::env::remove_var("KM_UNKNOWN_DATATYPES"),
            "--unknown-datatypes=free" => std::env::set_var("KM_UNKNOWN_DATATYPES", "free"),
            "--lenient" | "--lenient=true" | "--lenient=1" => std::env::set_var("KM_LENIENT", "1"),
            "--lenient=false" | "--lenient=0" => std::env::remove_var("KM_LENIENT"),
            _ => {
                if let Some(v) = a.strip_prefix("--format=") {
                    std::env::set_var("KM_INPUT_FORMAT", v);
                }
            }
        }
        i += 1;
    }
}

/// Why the published answer may be incomplete.
#[derive(Clone, Copy)]
enum Stop {
    Time,
    Memory,
    Failed(i32),
}

impl Stop {
    fn reason(self) -> String {
        match self {
            Stop::Time => "time limit".into(),
            Stop::Memory => "memory limit".into(),
            Stop::Failed(code) => format!("complete procedure failed (exit {code})"),
        }
    }
}

/// `km classify` with limits. Never returns.
pub fn classify_limited(args: Vec<String>, limits: Limits, started: Instant) -> ! {
    let opts = check_options(&args);
    tree::become_subreaper();
    super::tmpfile::install_supervisor_run_dir();
    let run_dir = super::tmpfile::run_dir().to_path_buf();
    let snap_dir = run_dir.join("anytime-snapshots");
    let child_tmp = run_dir.join("child-tmp");
    let _ = std::fs::create_dir_all(&snap_dir);
    let _ = std::fs::create_dir_all(&child_tmp);
    let out_path = run_dir.join("complete-answer.out");
    let out_file = match std::fs::File::create(&out_path) {
        Ok(f) => f,
        Err(e) => {
            eprintln!("km classify: cannot create {}: {e}", out_path.display());
            std::process::exit(1);
        }
    };
    let exe = std::env::current_exe().unwrap_or_else(|_| "km".into());
    let mut cmd = std::process::Command::new(&exe);
    cmd.arg("classify")
        .args(&args)
        .env_remove(TIME_LIMIT_ENV)
        .env_remove(MEMORY_LIMIT_ENV)
        .env_remove(super::tmpfile::RUN_DIR_ENV)
        .env(SNAPSHOT_DIR_ENV, &snap_dir)
        .env("TMPDIR", &child_tmp)
        .stdin(std::process::Stdio::null())
        .stdout(out_file);
    #[cfg(target_os = "linux")]
    {
        use std::os::unix::process::CommandExt;
        // The child dies with this supervisor.
        unsafe {
            cmd.pre_exec(|| {
                libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGKILL, 0, 0, 0);
                Ok(())
            });
        }
    }
    let mut child = match cmd.spawn() {
        Ok(c) => c,
        Err(e) => {
            eprintln!("km classify: cannot start {}: {e}", exe.display());
            std::process::exit(1);
        }
    };
    // From here on the environment may change: the child has its own copy.
    apply_frontend_options(&args);
    crate::routing::apply_release_defaults();
    let shared = Arc::new(Mutex::new(Bounds::default()));
    let ctx = Arc::new(Context {
        ontology: opts.ontology.as_ref().map(PathBuf::from),
        full_iris: if opts.full_iris {
            opts.ontology
                .as_deref()
                .and_then(|o| super::output_names::FullIris::for_input(Path::new(o)).ok())
        } else {
            None
        },
        lines: opts.lines,
    });
    if let Some(ont) = &opts.ontology {
        let ont = PathBuf::from(ont);
        let (shared, ctx) = (shared.clone(), ctx.clone());
        let _ = std::thread::Builder::new()
            .name("km-anytime-bound".into())
            .stack_size(256 << 20)
            .spawn(move || lower_bounds(ont, shared, ctx));
    }

    let limit = limits.time_s.map(Duration::from_secs_f64);
    // Stop early enough to kill, merge and write inside the limit.
    let stop_at = limit.map(|l| {
        let margin = (l.as_secs_f64() * 0.1).clamp(0.05, 0.5);
        started + l.saturating_sub(Duration::from_secs_f64(margin))
    });
    let memory_cap = limits.memory_gb.map(|gb| (gb * 1e9) as u64);
    let me = std::process::id() as i32;
    let mut next_mem_check = Instant::now();
    let stop = loop {
        match child.try_wait() {
            Ok(Some(status)) => match status.code() {
                Some(0) => publish_complete(&out_path, &opts),
                Some(2) => {
                    let _ = std::io::copy(
                        &mut std::fs::File::open(&out_path).unwrap_or_else(|_| std::process::exit(2)),
                        &mut std::io::stdout(),
                    );
                    std::process::exit(2)
                }
                Some(code) => break Stop::Failed(code),
                None => break Stop::Failed(-1),
            },
            Ok(None) => {}
            Err(_) => break Stop::Failed(-1),
        }
        let now = Instant::now();
        // Writing a large prepared answer takes time of its own: stop early
        // enough for it (1.5 times its measured cost on a file).
        let write_cost = shared.lock().map(|g| g.write_cost).unwrap_or_default();
        if stop_at.is_some_and(|t| now + write_cost.mul_f64(1.5) >= t) {
            break Stop::Time;
        }
        if let Some(cap) = memory_cap {
            if now >= next_mem_check {
                if tree::rss_bytes(me) > cap {
                    break Stop::Memory;
                }
                next_mem_check = now + Duration::from_millis(50);
            }
        }
        let wait = stop_at
            .map(|t| t.saturating_duration_since(now))
            .unwrap_or(Duration::from_millis(10))
            .min(Duration::from_millis(10));
        std::thread::sleep(wait.max(Duration::from_millis(1)));
    };
    if !matches!(stop, Stop::Failed(_)) {
        tree::kill_all(me);
        // The child may have finished between the last check and the kill.
        if let Ok(status) = child.wait() {
            if status.code() == Some(0) {
                publish_complete(&out_path, &opts);
            }
        }
    } else {
        let _ = child.wait();
        tree::kill_all(me);
    }
    tree::reap();
    debug(started, "workers stopped");
    // Stage C may use part of what is left; the rest is for writing.
    let write_cost = shared.lock().map(|g| g.write_cost).unwrap_or_default();
    let budget_end = limit.map(|l| {
        let end = (started + l).checked_sub(write_cost.mul_f64(1.5)).unwrap_or(started);
        let now = Instant::now();
        now + end.saturating_duration_since(now).mul_f64(0.5)
    });
    publish_partial(stop, &snap_dir, &shared, &opts, &ctx, started, budget_end);
}

/// `KM_ANYTIME_DEBUG=1`: phase times of the supervisor on stderr.
fn debug(started: Instant, what: &str) {
    if std::env::var_os("KM_ANYTIME_DEBUG").is_some() {
        eprintln!("KM_ANYTIME {:.3}s {what}", started.elapsed().as_secs_f64());
    }
}

/// The child's answer with the mark `complete`.
fn publish_complete(path: &Path, opts: &Options) -> ! {
    let stdout = std::io::stdout();
    let mut w = std::io::BufWriter::with_capacity(1 << 20, stdout.lock());
    let Ok(mut f) = std::fs::File::open(path) else { std::process::exit(1) };
    if opts.lines {
        // `COMPLETE` after the CONSISTENT and DROPPED rows.
        let mut r = BufReader::with_capacity(1 << 20, f);
        let mut line = String::new();
        for _ in 0..2 {
            line.clear();
            if r.read_line(&mut line).unwrap_or(0) == 0 {
                break;
            }
            let _ = w.write_all(line.as_bytes());
        }
        let _ = w.write_all(b"COMPLETE\n");
        let _ = std::io::copy(&mut r, &mut w);
    } else {
        // Insert `"complete": true` before the closing brace of the object.
        let len = f.metadata().map(|m| m.len()).unwrap_or(0);
        let tail_len = len.min(64);
        let mut tail = vec![0u8; tail_len as usize];
        let _ = f.seek(SeekFrom::Start(len - tail_len));
        let _ = f.read_exact(&mut tail);
        let Some(brace) = tail.iter().rposition(|&b| b == b'}') else {
            let _ = f.seek(SeekFrom::Start(0));
            let _ = std::io::copy(&mut f, &mut w);
            let _ = w.flush();
            std::process::exit(0);
        };
        let at = len - tail_len + brace as u64;
        let _ = f.seek(SeekFrom::Start(0));
        let _ = std::io::copy(&mut (&mut f).take(at), &mut w);
        let _ = w.write_all(b", \"complete\": true");
        let _ = w.write_all(&tail[brace..]);
    }
    let _ = w.flush();
    std::process::exit(0);
}

/// The partial answer, as it will be printed.
#[derive(Clone)]
struct Partial {
    consistent: Option<bool>,
    subsumptions: Vec<[String; 2]>,
    unsatisfiable: Vec<String>,
    dropped: usize,
    complete: bool,
}

/// Stage C: the rows of the CB snapshots that the prepared rows lack (each
/// with the prepared superclasses of its new superclass), between classes of
/// the source signature only (a snapshot may come from a worker whose clause
/// set the child rewrote).
fn cb_delta(meta: &Meta, base: &Rows, cb_rows: Vec<(String, Vec<String>)>) -> Rows {
    let public: std::collections::HashSet<&str> =
        meta.declared.iter().chain(meta.named.iter()).map(String::as_str).collect();
    let mut delta = Rows::new();
    let empty = BTreeSet::new();
    for (a, sups) in cb_rows {
        if !public.contains(a.as_str()) {
            continue;
        }
        let have = base.get(&a).unwrap_or(&empty);
        for b in sups {
            if have.contains(&b) || !(super::is_bottom(&b) || public.contains(b.as_str())) {
                continue;
            }
            let d = delta.entry(a.clone()).or_default();
            if let Some(more) = base.get(&b) {
                d.extend(more.iter().filter(|m| !have.contains(*m)).cloned());
            }
            d.insert(b);
        }
    }
    delta.retain(|_, v| !v.is_empty());
    delta
}

/// Merge two sorted pair lists, leaving out the rows of unsatisfiable classes.
fn merge_sorted(a: &[[String; 2]], b: &[[String; 2]], unsat: &BTreeSet<&str>) -> Vec<[String; 2]> {
    let mut out = Vec::with_capacity(a.len() + b.len());
    let (mut i, mut j) = (0, 0);
    while i < a.len() || j < b.len() {
        let next = if j >= b.len() || (i < a.len() && a[i] <= b[j]) {
            i += 1;
            &a[i - 1]
        } else {
            j += 1;
            &b[j - 1]
        };
        if unsat.contains(next[0].as_str()) || out.last() == Some(next) {
            continue;
        }
        out.push(next.clone());
    }
    out
}

/// The answer to publish: the prepared lower bound as it is, or with the
/// stage C rows merged in.
enum Answer {
    Prepared(Arc<Prepared>),
    Built(Partial),
}

impl Answer {
    fn get(&self) -> &Partial {
        match self {
            Answer::Prepared(p) => &p.answer,
            Answer::Built(p) => p,
        }
    }
}

fn build_partial(
    snap_dir: &Path,
    shared: &Arc<Mutex<Bounds>>,
    ctx: &Context,
    budget_end: Option<Instant>,
) -> (Answer, String) {
    let (meta, prepared, unavailable) = {
        let g = shared.lock().unwrap_or_else(|e| e.into_inner());
        (g.meta.clone(), g.prepared.clone(), g.unavailable.clone())
    };
    let empty = Partial {
        consistent: None,
        subsumptions: Vec::new(),
        unsatisfiable: Vec::new(),
        dropped: 0,
        complete: false,
    };
    let Some(meta) = meta else {
        return (Answer::Built(empty), unavailable.unwrap_or_else(|| "the frontend had not finished".into()));
    };
    let Some(prepared) = prepared else {
        return (Answer::Built(empty), "lower bound not ready".to_string());
    };
    let mut note = format!("{} (told rows {}, EL rows {})", prepared.note, prepared.told_rows, prepared.el_rows);
    if prepared.answer.complete {
        return (Answer::Prepared(prepared), note);
    }
    let unchanged = |note: String| (Answer::Prepared(prepared.clone()), note);
    if !stage_enabled('C') {
        return unchanged(note);
    }
    if budget_end.is_some_and(|t| Instant::now() >= t) {
        note.push_str("; CB snapshots skipped (time)");
        return unchanged(note);
    }
    let (cb_rows, cb_files, poisoned) = read_snapshots(snap_dir);
    if poisoned {
        note.push_str("; CB snapshots not used (a route rewrote the ontology)");
        return unchanged(note);
    }
    let delta = cb_delta(&meta, &prepared.rows, cb_rows);
    let delta_rows = sum_rows(&delta);
    note.push_str(&format!("; CB snapshots {cb_files}, new rows {delta_rows}"));
    if delta.is_empty() {
        return unchanged(note);
    }
    let Some(extra) = to_answer(&meta, &delta, ctx) else {
        return unchanged(note);
    };
    if extra.complete {
        return (Answer::Built(extra), note);
    }
    let base = &prepared.answer;
    let unsat: BTreeSet<&str> = base
        .unsatisfiable
        .iter()
        .chain(extra.unsatisfiable.iter())
        .map(String::as_str)
        .collect();
    let subsumptions = merge_sorted(&base.subsumptions, &extra.subsumptions, &unsat);
    let unsatisfiable = unsat.iter().map(|s| s.to_string()).collect();
    (
        Answer::Built(Partial {
            consistent: base.consistent,
            subsumptions,
            unsatisfiable,
            dropped: base.dropped,
            complete: false,
        }),
        note,
    )
}

fn write_answer<W: Write>(w: &mut W, p: &Partial, lines: bool, graph_edges: bool, reason: &str) -> std::io::Result<()> {
    if lines {
        let consistent = match p.consistent {
            Some(true) => "1",
            Some(false) => "0",
            None => "?",
        };
        writeln!(w, "CONSISTENT {consistent}")?;
        writeln!(w, "DROPPED {}", p.dropped)?;
        if p.complete {
            writeln!(w, "COMPLETE")?;
        } else {
            writeln!(w, "INCOMPLETE\t{reason}")?;
        }
        for [a, b] in &p.subsumptions {
            writeln!(w, "SUB\t{a}\t{b}")?;
        }
        for c in &p.unsatisfiable {
            writeln!(w, "UNSAT\t{c}")?;
        }
    } else {
        #[derive(serde::Serialize)]
        struct Json<'a> {
            consistent: Option<bool>,
            subsumptions: &'a [[String; 2]],
            unsatisfiable: &'a [String],
            dropped: usize,
            #[serde(skip_serializing_if = "std::ops::Not::not")]
            subsumptions_are_graph_edges: bool,
            complete: bool,
            #[serde(skip_serializing_if = "Option::is_none")]
            incomplete_reason: Option<&'a str>,
        }
        let json = Json {
            consistent: p.consistent,
            subsumptions: &p.subsumptions,
            unsatisfiable: &p.unsatisfiable,
            dropped: p.dropped,
            subsumptions_are_graph_edges: graph_edges,
            complete: p.complete,
            incomplete_reason: (!p.complete).then_some(reason),
        };
        let mut ser = serde_json::Serializer::with_formatter(&mut *w, super::PyFmt);
        serde::Serialize::serialize(&json, &mut ser).map_err(std::io::Error::other)?;
        w.write_all(b"\n")?;
    }
    Ok(())
}

fn publish_partial(
    stop: Stop,
    snap_dir: &Path,
    shared: &Arc<Mutex<Bounds>>,
    opts: &Options,
    ctx: &Context,
    started: Instant,
    budget_end: Option<Instant>,
) -> ! {
    let (answer, note) = build_partial(snap_dir, shared, ctx, budget_end);
    let p = answer.get();
    debug(started, "partial answer built");
    let reason = stop.reason();
    let stdout = std::io::stdout();
    let mut w = std::io::BufWriter::with_capacity(1 << 20, stdout.lock());
    let _ = write_answer(&mut w, p, opts.lines, opts.graph_edges, &reason);
    let _ = w.flush();
    drop(w);
    let elapsed = started.elapsed().as_secs_f64();
    if p.complete {
        eprintln!("km classify: {reason} reached after {elapsed:.2} s, but the answer is complete ({note})");
    } else {
        eprintln!(
            "km classify: {reason} reached after {elapsed:.2} s; the answer may be incomplete \
             ({} subsumptions, {} unsatisfiable classes; {note})",
            p.subsumptions.len(),
            p.unsatisfiable.len()
        );
    }
    std::process::exit(0);
}

#[cfg(test)]
mod tests {
    use super::*;

    fn s(v: &[&str]) -> Vec<String> {
        v.iter().map(|x| x.to_string()).collect()
    }

    #[test]
    fn limits_are_read_and_stripped() {
        let (l, rest) = take_limits(&s(&["--lines", "--time-limit", "2.5", "--memory-limit=3", "o.ofn"])).unwrap();
        assert_eq!(l.time_s, Some(2.5));
        assert_eq!(l.memory_gb, Some(3.0));
        assert_eq!(rest, s(&["--lines", "o.ofn"]));
        assert!(take_limits(&s(&["--time-limit", "0"])).is_err());
        assert!(take_limits(&s(&["--time-limit=-1"])).is_err());
        assert!(take_limits(&s(&["--memory-limit"])).is_err());
        assert!(take_limits(&s(&["--time-limit", "nan"])).is_err());
    }

    #[test]
    fn told_closure_is_transitive_and_reads_bottom() {
        use crate::json_io::{JAtom, JClause, JTerm};
        let c = |n: &str| JAtom::Concept { concept: n.into(), term: JTerm::Var { name: "x".into() } };
        let clauses = vec![
            JClause { body: vec![c("A")], head: vec![c("B")] },
            JClause { body: vec![c("B")], head: vec![c("C")] },
            JClause { body: vec![c("D")], head: vec![] },
            JClause { body: vec![c("A"), c("D")], head: vec![c("E")] },
            JClause { body: vec![c("A")], head: vec![c("E"), c("F")] },
        ];
        let rows = told_closure(&clauses);
        assert_eq!(rows["A"], ["B", "C"].iter().map(|s| s.to_string()).collect());
        assert_eq!(rows["D"], [BOTTOM.to_string()].into_iter().collect());
        assert!(!rows.contains_key("E"));
    }

    #[test]
    fn a_poisoned_or_torn_snapshot_is_not_read() {
        let dir = std::env::temp_dir().join(format!("km-anytime-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("cb-1-0.json"), br#"{"format":"km-anytime-cb-v1","rows":[["A",["B"]]]}"#).unwrap();
        std::fs::write(dir.join("cb-1-1.json"), br#"{"format":"km-anytime-cb-v1","rows":[["C",["D"#).unwrap();
        let (rows, files, poisoned) = read_snapshots(&dir);
        assert_eq!((files, poisoned), (1, false));
        assert_eq!(rows, vec![("A".to_string(), vec!["B".to_string()])]);
        std::fs::write(dir.join(POISON_FILE), b"x").unwrap();
        let (rows, _, poisoned) = read_snapshots(&dir);
        assert!(poisoned && rows.is_empty());
        let _ = std::fs::remove_dir_all(&dir);
    }
}
