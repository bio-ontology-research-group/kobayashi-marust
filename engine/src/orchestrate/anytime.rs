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

// ---------------------------------------------------------------------------
// input provenance (fail-closed)
// ---------------------------------------------------------------------------
//
// A snapshot is used only when the input it was derived from is shown to be
// part of the ontology's own clause set: every reasoner that writes snapshots
// first registers a fingerprint of its input (one hash per clause, plus one
// hash of the side data the reasoner reads), and the supervisor accepts a
// snapshot only when the clause hashes are a subset of the hashes of its own
// frontend's clauses and the side data are equal. By monotonicity, whatever
// follows from a subset of the clauses follows from the ontology. A snapshot
// without a registered input, or with an input the supervisor cannot match
// (a rewritten ABox, a one-sorted stream, an added clause), is ignored. The
// poison marker of the earlier opt-out scheme stays as a second guard.

const INPUT_FORMAT: &str = "km-anytime-input-v1";

/// The fingerprint of a reasoner input.
#[derive(serde::Serialize, serde::Deserialize, Clone, Debug, PartialEq)]
pub(crate) struct InputPrint {
    format: String,
    /// One hash per clause, sorted and without duplicates.
    clauses: Vec<u64>,
    /// Hash of the side data (role boxes, cardinality and definer records,
    /// source axioms, the typed ABox, rules, data roles); `None` for a
    /// reasoner that reads the clauses only (the CB engine).
    side: Option<u64>,
}

struct HashWriter(std::collections::hash_map::DefaultHasher);

impl Write for HashWriter {
    fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
        std::hash::Hasher::write(&mut self.0, buf);
        Ok(buf.len())
    }
    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

/// Deterministic within one binary (fixed SipHash keys), which is all that is
/// needed: the supervisor and its workers run the same executable.
fn clause_hash(c: &crate::json_io::JClause) -> u64 {
    use std::hash::{Hash, Hasher};
    let mut h = std::collections::hash_map::DefaultHasher::new();
    c.hash(&mut h);
    h.finish()
}

fn side_hash(input: &crate::json_io::JInput) -> u64 {
    use std::hash::Hasher;
    // Exhaustive: a new field of the worker input must be decided here.
    let crate::json_io::JInput {
        clauses: _,
        cb_typed_source,
        rbox,
        cardinalities,
        definers,
        source_axioms,
        source_axioms_complete,
        nominal_abox,
        rules,
        data_roles,
        cbalg_source,
    } = input;
    let mut w = HashWriter(std::collections::hash_map::DefaultHasher::new());
    let _ = serde_json::to_writer(
        &mut w,
        &(cb_typed_source, rbox, cardinalities, definers, source_axioms, source_axioms_complete, nominal_abox, rules, data_roles, cbalg_source),
    );
    w.0.finish()
}

pub(crate) fn input_print(input: &crate::json_io::JInput, with_side: bool) -> InputPrint {
    let mut clauses: Vec<u64> = input.clauses.iter().map(clause_hash).collect();
    clauses.sort_unstable();
    clauses.dedup();
    InputPrint {
        format: INPUT_FORMAT.into(),
        clauses,
        side: with_side.then(|| side_hash(input)),
    }
}

static SNAP_SEQ: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

fn unique_id(kind: &str) -> String {
    format!("{kind}-{}-{}", std::process::id(), SNAP_SEQ.fetch_add(1, Ordering::Relaxed))
}

fn write_atomic(dir: &Path, name: &str, bytes: &[u8]) -> bool {
    let tmp = dir.join(format!(".{name}.tmp"));
    std::fs::write(&tmp, bytes).is_ok() && std::fs::rename(&tmp, dir.join(name)).is_ok()
}

/// Register the input a reasoner is about to classify: writes its
/// fingerprint to the snapshot directory and returns the id its snapshots
/// name. `None` when the supervisor did not ask for snapshots. `with_side`:
/// the reasoner reads the side data too (the tableau), not only the clauses.
pub fn register_input(input: &crate::json_io::JInput, with_side: bool) -> Option<Arc<str>> {
    let dir = snapshot_dir()?;
    let id = unique_id("in");
    let bytes = serde_json::to_vec(&input_print(input, with_side)).ok()?;
    write_atomic(&dir, &format!("{id}.json"), &bytes).then(|| Arc::from(id.as_str()))
}

/// Whether the input has no individual at all (no typed ABox, no ground
/// clause): only then can a model of the classes stand for a model of the
/// ontology.
pub fn input_is_tbox_only(input: &crate::json_io::JInput) -> bool {
    use crate::json_io::{JAtom, JTerm};
    fn individual(t: &JTerm) -> bool {
        match t {
            JTerm::Var { .. } => false,
            JTerm::Ind { .. } => true,
            JTerm::Aux { .. } => false,
            JTerm::Fun { arg, .. } => individual(arg),
        }
    }
    input.nominal_abox.is_empty()
        && input.clauses.iter().all(|c| {
            c.body.iter().chain(c.head.iter()).all(|a| match a {
                JAtom::Concept { term, .. } => !individual(term),
                JAtom::Role { source, target, .. } => !individual(source) && !individual(target),
                JAtom::Eq { left, right } => !individual(left) && !individual(right),
            })
        })
}

// ---------------------------------------------------------------------------
// test hook (internal)
// ---------------------------------------------------------------------------
//
// `KM_ANYTIME_TEST_STOP_AFTER=N`, for the fuzz tests only: every writer
// snapshots at every opportunity, each write first claims the next number
// of a count kept in the snapshot directory (one file per claim), the N-th
// write leaves the marker `TEST-STOP` and the writer stops there, and a
// writer that claims a number past N stops without writing. The supervisor
// stops at the marker instead of at the time limit and waits for its lower
// bounds. The published answer then holds exactly the first N writes.

/// Environment variable of the test hook.
pub const TEST_STOP_ENV: &str = "KM_ANYTIME_TEST_STOP_AFTER";
const TEST_STOP_FILE: &str = "TEST-STOP";

fn test_stop_after() -> Option<usize> {
    static N: std::sync::OnceLock<Option<usize>> = std::sync::OnceLock::new();
    *N.get_or_init(|| std::env::var(TEST_STOP_ENV).ok().and_then(|v| v.parse().ok()).filter(|&n| n > 0))
}

/// The next number of the write count (1, 2, ...), shared by every process
/// that writes to `dir`.
fn test_claim(dir: &Path) -> usize {
    static HINT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(1);
    let mut k = HINT.load(Ordering::Relaxed);
    loop {
        let claimed = std::fs::OpenOptions::new().write(true).create_new(true).open(dir.join(format!("test-claim-{k}")));
        match claimed {
            Ok(_) => {
                HINT.store(k + 1, Ordering::Relaxed);
                return k;
            }
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => k += 1,
            // Cannot count: behave as past the end.
            Err(_) => return usize::MAX,
        }
    }
}

/// Stop this writer for good: the supervisor kills the process.
fn test_park() -> ! {
    loop {
        std::thread::sleep(Duration::from_secs(1));
    }
}

// ---------------------------------------------------------------------------
// worker side: snapshots
// ---------------------------------------------------------------------------

const SNAPSHOT_FORMAT: &str = "km-anytime-snap-v2";

/// Periodic writer of one reasoner's established results. Each write
/// replaces the reasoner's snapshot file by writing a temporary file and
/// renaming it over the old one; the rename is atomic, so the reader sees
/// either the previous or the new complete file. A file is valid only if it
/// parses whole, names its format and names a registered input.
pub struct CbSnapshotter {
    dir: PathBuf,
    name: String,
    input: Arc<str>,
    last: Option<Instant>,
    interval: Duration,
}

impl CbSnapshotter {
    /// `None` unless the anytime supervisor asked for snapshots and the
    /// reasoner registered its input.
    pub fn new(kind: &str, input: Option<Arc<str>>) -> Option<CbSnapshotter> {
        let input = input?;
        let dir = snapshot_dir()?;
        Some(CbSnapshotter {
            dir,
            name: format!("{}.json", unique_id(kind)),
            input,
            last: None,
            interval: Duration::from_millis(200),
        })
    }

    /// Whether a snapshot is due (the caller then builds the rows).
    pub fn due(&self) -> bool {
        test_stop_after().is_some() || self.last.is_none_or(|t| t.elapsed() >= self.interval)
    }

    /// Write `rows` (subject, established superclasses; `owl:Nothing` for an
    /// unsatisfiable subject) unless the reasoner has refuted the ontology.
    /// `consistent`: the reasoner has a model of its whole input (only a
    /// tableau over a faithful, ABox-free input says so).
    pub fn write(&mut self, rows: &[(String, Vec<String>)], inconsistent: bool, consistent: bool) {
        self.write_since(Instant::now(), rows, inconsistent, consistent);
    }

    /// [`write`](Self::write), charging the snapshot with its cost since
    /// `started` (when the caller began to build `rows`): the interval to the
    /// next snapshot is ten times that cost, so snapshots take about a tenth
    /// of the writer's time.
    pub fn write_since(&mut self, started: Instant, rows: &[(String, Vec<String>)], inconsistent: bool, consistent: bool) {
        if inconsistent || snapshot_dir().is_none() {
            self.last = Some(Instant::now());
            return;
        }
        let t0 = started;
        #[derive(serde::Serialize)]
        struct Snap<'a> {
            format: &'a str,
            input: &'a str,
            consistent: bool,
            rows: &'a [(String, Vec<String>)],
        }
        let last_test_write = match test_stop_after() {
            None => false,
            Some(n) => {
                let k = test_claim(&self.dir);
                if k > n {
                    test_park();
                }
                k == n
            }
        };
        if let Ok(bytes) = serde_json::to_vec(&Snap { format: SNAPSHOT_FORMAT, input: &self.input, consistent, rows }) {
            write_atomic(&self.dir, &self.name, &bytes);
        }
        if last_test_write {
            let _ = std::fs::write(self.dir.join(TEST_STOP_FILE), b"");
            test_park();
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
/// (when its input was registered) and removes it on drop.
pub struct EngineSnapGuard(bool);

impl EngineSnapGuard {
    pub fn install(input: Option<Arc<str>>) -> EngineSnapGuard {
        let snap = CbSnapshotter::new("cb", input);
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
/// written. Costs one thread-local read otherwise. The CB engine never
/// claims consistency: it knows it only at its fixpoint, when the normal
/// answer is about to be published anyway.
pub fn engine_progress<F: FnOnce() -> (Vec<(String, Vec<String>)>, bool)>(rows: F) {
    ENGINE_SNAP.with(|c| {
        let mut c = c.borrow_mut();
        if let Some(s) = c.as_mut() {
            if s.due() {
                let started = Instant::now();
                let (rows, inconsistent) = rows();
                s.write_since(started, &rows, inconsistent, false);
            }
        }
    });
}

/// Snapshots of the Konclude-port tableau classifier (`konclude_ht::bridge`):
/// the subsumptions and unsatisfiable classes its classification has already
/// committed (the rows it would publish), written at most every 200 ms and
/// about a tenth of its time.
pub struct TableauHarvest {
    snap: CbSnapshotter,
    /// The input is faithful and ABox-free, so a satisfiable class is a
    /// model of the ontology.
    may_claim_consistency: bool,
}

impl TableauHarvest {
    pub fn new(input: Option<&str>, may_claim_consistency: bool) -> Option<TableauHarvest> {
        let snap = CbSnapshotter::new("ht", input.map(Arc::from))?;
        Some(TableauHarvest { snap, may_claim_consistency })
    }

    /// Whether a snapshot is due.
    pub fn due(&self) -> bool {
        self.snap.due()
    }

    /// Offer the classification's committed state: `subsumptions` and
    /// `unsatisfiable` index `names`; `satisfiable_witness`: some class has
    /// been shown satisfiable.
    pub fn offer(
        &mut self,
        names: &[String],
        subsumptions: &[(usize, usize)],
        unsatisfiable: &[usize],
        satisfiable_witness: bool,
        force: bool,
    ) {
        self.offer_since(Instant::now(), names, subsumptions, unsatisfiable, satisfiable_witness, force);
    }

    /// [`offer`](Self::offer), charging the snapshot with its cost since
    /// `started` (when the caller began to collect `subsumptions`).
    pub fn offer_since(
        &mut self,
        started: Instant,
        names: &[String],
        subsumptions: &[(usize, usize)],
        unsatisfiable: &[usize],
        satisfiable_witness: bool,
        force: bool,
    ) {
        if !force && !self.snap.due() {
            return;
        }
        let name = |i: usize| names.get(i).cloned();
        let mut rows: BTreeMap<usize, Vec<String>> = BTreeMap::new();
        for &(a, b) in subsumptions {
            if let Some(b) = name(b) {
                rows.entry(a).or_default().push(b);
            }
        }
        for &a in unsatisfiable {
            rows.entry(a).or_default().push(BOTTOM.to_string());
        }
        let rows: Vec<(String, Vec<String>)> =
            rows.into_iter().filter_map(|(a, sups)| Some((name(a)?, sups))).collect();
        self.snap.write_since(started, &rows, false, self.may_claim_consistency && satisfiable_witness);
    }
}

#[derive(serde::Deserialize)]
struct SnapIn {
    format: String,
    input: String,
    #[serde(default)]
    consistent: bool,
    rows: Vec<(String, Vec<String>)>,
}

/// The supervisor's view of its own clause set.
pub(crate) struct SourcePrint {
    clauses: std::collections::HashSet<u64>,
    side: u64,
}

impl SourcePrint {
    pub(crate) fn of(input: &crate::json_io::JInput) -> SourcePrint {
        let p = input_print(input, true);
        SourcePrint { clauses: p.clauses.into_iter().collect(), side: p.side.unwrap_or_default() }
    }
}

/// How the supervisor judges a registered input.
#[derive(Clone, Copy, Debug, PartialEq)]
enum InputVerdict {
    /// Not shown to be part of the ontology's clause set: ignored.
    Rejected,
    /// A subset of the clauses (and the same side data, if read).
    Subset,
    /// Exactly the clauses and side data of the ontology.
    Equal,
}

fn judge(print: &InputPrint, source: &SourcePrint) -> InputVerdict {
    if print.format != INPUT_FORMAT
        || print.side.is_some_and(|s| s != source.side)
        || !print.clauses.iter().all(|h| source.clauses.contains(h))
    {
        return InputVerdict::Rejected;
    }
    if print.side.is_some() && print.clauses.len() == source.clauses.len() {
        InputVerdict::Equal
    } else {
        InputVerdict::Subset
    }
}

/// What the snapshots of a run give.
#[derive(Default, Debug)]
pub(crate) struct Harvest {
    rows: Vec<(String, Vec<String>)>,
    /// Snapshot files used, by reasoner kind (`cb`, `ht`).
    used: BTreeMap<String, usize>,
    /// Snapshot files ignored because their input was not shown sound.
    rejected: usize,
    /// A tableau over exactly the ontology's input found a model.
    consistent: bool,
    poisoned: bool,
}

/// Every snapshot in `dir` whose input is shown to be part of `source`, or
/// nothing when a route poisoned the directory.
fn read_snapshots(dir: &Path, source: &SourcePrint) -> Harvest {
    read_snapshots_kind(dir, source, "")
}

/// [`read_snapshots`] restricted to the files whose name starts with `only`.
fn read_snapshots_kind(dir: &Path, source: &SourcePrint, only: &str) -> Harvest {
    let mut h = Harvest::default();
    if dir.join(POISON_FILE).exists() {
        h.poisoned = true;
        return h;
    }
    let mut verdicts: HashMap<String, InputVerdict> = HashMap::new();
    let mut verdict = |id: &str| -> InputVerdict {
        if let Some(v) = verdicts.get(id) {
            return *v;
        }
        let v = if id.starts_with("in-") && !id.contains(['/', '.']) {
            std::fs::read(dir.join(format!("{id}.json")))
                .ok()
                .and_then(|b| serde_json::from_slice::<InputPrint>(&b).ok())
                .map_or(InputVerdict::Rejected, |p| {
                    let v = judge(&p, source);
                    if std::env::var_os("KM_ANYTIME_DEBUG").is_some() {
                        let missing = p.clauses.iter().filter(|h| !source.clauses.contains(h)).count();
                        eprintln!(
                            "KM_ANYTIME input {id}: {v:?} ({} clauses, {missing} not in the ontology's {}, side {})",
                            p.clauses.len(),
                            source.clauses.len(),
                            match p.side {
                                None => "not read",
                                Some(x) if x == source.side => "equal",
                                Some(_) => "different",
                            }
                        );
                    }
                    v
                })
        } else {
            InputVerdict::Rejected
        };
        verdicts.insert(id.to_string(), v);
        v
    };
    if let Ok(rd) = std::fs::read_dir(dir) {
        for entry in rd.flatten() {
            let name = entry.file_name();
            let name = name.to_string_lossy();
            let Some(kind) = ["cb-", "ht-"].iter().find(|k| name.starts_with(**k)) else { continue };
            if !name.ends_with(".json") || !name.starts_with(only) {
                continue;
            }
            let Ok(bytes) = std::fs::read(entry.path()) else { continue };
            let Ok(s) = serde_json::from_slice::<SnapIn>(&bytes) else { continue };
            if s.format != SNAPSHOT_FORMAT {
                continue;
            }
            match verdict(&s.input) {
                InputVerdict::Rejected => h.rejected += 1,
                v => {
                    *h.used.entry(kind.trim_end_matches('-').to_string()).or_default() += 1;
                    h.consistent |= s.consistent && v == InputVerdict::Equal && *kind == "ht-";
                    h.rows.extend(s.rows);
                }
            }
        }
    }
    // The poison marker may have been written while the files were read.
    if dir.join(POISON_FILE).exists() {
        return Harvest { poisoned: true, ..Harvest::default() };
    }
    h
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
    /// Fingerprint of the supervisor's own clause set: the reference every
    /// engine snapshot's input must be part of.
    source: Option<Arc<SourcePrint>>,
    /// The clause stream represents the whole ontology and has no ABox,
    /// nominal, data value, rule or datatype: a tableau model of exactly this
    /// stream is a model of the ontology ([`consistency_claimable`]).
    consistency_claimable: bool,
}

/// Whether a model of the clause stream is a model of the ontology, as far
/// as can be shown cheaply: nothing dropped, approximated or left uncarried
/// by the frontend, and no construct whose clause form is not exact for
/// satisfiability (individuals, nominals, data values, rules, datatypes).
fn consistency_claimable(meta: &Meta, input: &crate::json_io::JInput) -> bool {
    let src = &meta.profile.source;
    meta.dropped_source_axioms.values().all(|n| *n == 0)
        && meta.uncarried_data_assertions == 0
        && meta.route_approximations.values().all(|n| *n == 0)
        && !meta.one_sorted_data_successors
        && src.abox_axioms == 0
        && src.rule_axioms == 0
        && src.unsupported_rule_axioms == 0
        && src.nominals == 0
        && src.has_values == 0
        && src.object_nominal_concepts == 0
        && src.top_nominal_covers == 0
        && src.datatype_constructors == 0
        && input.data_roles.is_empty()
        && input.rules.is_empty()
        && input_is_tbox_only(input)
        && input.clauses.iter().all(|c| {
            c.body.iter().chain(c.head.iter()).all(|a| match a {
                crate::json_io::JAtom::Concept { concept, .. } => !concept.contains("__dt__"),
                _ => true,
            })
        })
}

/// Which stages contribute (`KM_ANYTIME_STAGES`, default `ABCT`: told
/// closure, EL part, CB snapshots, tableau snapshots; for measuring what
/// each stage recovers).
fn stage_enabled(stage: char) -> bool {
    std::env::var("KM_ANYTIME_STAGES").map_or(true, |v| v.contains(stage))
}

/// The clause set and side data of the frontend for the lower bounds: the
/// automatic route's configuration, after the same source rewrites the
/// classification applies first (lenient input, builtin IRI aliases).
fn frontend(ont: &Path) -> Result<(crate::json_io::JInput, Meta), String> {
    let prepared = super::input::prepare_for_reasoning(ont).map_err(|e| e.to_string())?;
    let mut text = std::fs::read_to_string(prepared.path()).map_err(|e| e.to_string())?;
    if crate::frontend::lenient::enabled() {
        let _env_guard = crate::routing::EnvironmentGuard::capture();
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
    // The route of the child run (`--route` or `KM_ROUTE`), else automatic:
    // the clause stream its engines classify.
    let route = std::env::var("KM_ROUTE")
        .ok()
        .filter(|r| !r.is_empty())
        .unwrap_or_else(|| crate::routing::Route::Auto.as_str().to_string());
    let _env_guard = crate::routing::EnvironmentGuard::capture();
    std::env::set_var("KM_ROUTE", route);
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
        ieee_thresholds_intervals: result.ieee_thresholds_intervals,
        rbox: result.rbox.clone(),
        nominal_abox: result.nominal_abox.clone(),
        data_roles: result.data_roles.clone(),
        separable_abox_export: result.separable_abox_export,
        synthetic: result.synthetic,
        synthetic_classes: result.synthetic_classes,
        ground_private_classes: result.ground_private_classes,
        synthetic_individuals: result.synthetic_individuals,
        synthetic_roles: result.synthetic_roles,
    };
    // The worker input exactly as the classification builds it
    // (`frontend_run::run_ofn_in_process`).
    let input = crate::json_io::JInput {
        clauses: result.clauses,
        cb_typed_source: None,
        rbox: result.rbox,
        cardinalities: result.cardinalities,
        definers: result.definers,
        source_axioms: result.source_axioms,
        source_axioms_complete: result.source_axioms_complete,
        nominal_abox: result.nominal_abox,
        rules: result.rules,
        data_roles: result.data_roles,
        cbalg_source: result.cbalg_source,
    };
    Ok((input, meta))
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
    // Only rows between classes of the source signature can be published,
    // plus bottom verdicts on internal asserted probes (which prove global
    // inconsistency in `to_answer` without publishing internal names).
    let public: std::collections::HashSet<&str> =
        meta.declared.iter().chain(meta.named.iter()).map(String::as_str).collect();
    let asserted: std::collections::HashSet<&str> =
        meta.asserted_classes.iter().map(String::as_str).collect();
    let mut rows = Rows::new();
    for (a, sups) in res.subsumptions {
        if public.contains(a.as_str()) {
            let sups: BTreeSet<String> = sups
                .into_iter()
                .filter(|b| super::is_bottom(b) || public.contains(b.as_str()))
                .collect();
            if !sups.is_empty() {
                rows.insert(a, sups);
            }
        } else if asserted.contains(a.as_str()) && sups.iter().any(|b| super::is_bottom(b)) {
            rows.insert(a, [BOTTOM.to_string()].into_iter().collect());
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
    let mut evidence = super::map_partial_engine_out_to_evidence(engine_out, meta, false, true, false).ok()?;
    if !evidence.classification.consistent {
        return Some(inconsistent_answer(ctx));
    }
    super::drop_unsatisfiable_rows(&mut evidence);
    let mut c = evidence.classification;
    if let Some(abbrev) = &ctx.source_abbrev {
        abbrev.classification(&mut c);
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
    if let Some(abbrev) = &ctx.source_abbrev {
        let mut c = super::Classification {
            consistent: false,
            subsumptions: Vec::new(),
            unsatisfiable: classes,
            dropped: 0,
            approximate: None,
        };
        abbrev.classification(&mut c);
        classes = c.unsatisfiable;
    }
    Partial { consistent: Some(false), subsumptions: Vec::new(), unsatisfiable: classes, dropped: 0, complete: true }
}

/// Output context shared by the lower-bound thread and the supervisor.
struct Context {
    ontology: Option<PathBuf>,
    source_abbrev: Option<super::output_names::SourceAbbrev>,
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

/// Keep only the rows between classes of the source signature (and ⊥), plus
/// ⊥ verdicts on internal asserted probes so proved ABox clashes still finish
/// with the exact inconsistent answer without leaking probe names.
fn public_rows(meta: &Meta, mut rows: Rows) -> Rows {
    let public: std::collections::HashSet<&str> =
        meta.declared.iter().chain(meta.named.iter()).map(String::as_str).collect();
    let asserted: std::collections::HashSet<&str> =
        meta.asserted_classes.iter().map(String::as_str).collect();
    rows.retain(|a, sups| {
        if public.contains(a.as_str()) {
            sups.retain(|b| super::is_bottom(b) || public.contains(b.as_str()));
            true
        } else if asserted.contains(a.as_str()) {
            sups.retain(|b| super::is_bottom(b));
            !sups.is_empty()
        } else {
            false
        }
    });
    rows
}

fn lower_bounds(ont: PathBuf, shared: Arc<Mutex<Bounds>>, ctx: Arc<Context>) {
    let _synth_root = crate::frontend::synthetic::enter_fresh();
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
    let (input, meta) = match frontend(&ont) {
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
    let source = Arc::new(SourcePrint::of(&input));
    let claimable = consistency_claimable(&meta, &input);
    set(&mut |b| {
        b.source = Some(source.clone());
        b.consistency_claimable = claimable;
    });
    let clauses = input.clauses;
    // Stage A (left empty without `A` in KM_ANYTIME_STAGES, so that tests
    // see the engine snapshots alone).
    let told = if stage_enabled('A') { public_rows(&meta, told_closure(&clauses)) } else { Rows::new() };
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
                let done = answer.complete;
                publish(Prepared {
                    rows: if done { Rows::new() } else { rows },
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
    pub fn rss_bytes(_root: i32) -> u64 { 0 }
    pub fn kill_all(_root: i32) {}
    pub fn reap() {}
    pub fn become_subreaper() {}
}

/// Starting and stopping the child on every platform. The child runs in a
/// process group (unix) or job object (Windows) of its own, so that the
/// supervisor can kill it with the workers it started.
pub(crate) mod child {
    use std::process::{Child, Command};

    /// Whether `--memory-limit` can be enforced here: it reads the resident
    /// memory of the process tree from /proc.
    pub const MEMORY_LIMIT_SUPPORTED: bool = cfg!(target_os = "linux");

    /// What the supervisor holds to kill the child's whole tree.
    pub struct Handle {
        #[cfg(windows)]
        job: Option<windows::Job>,
    }

    /// Set up `cmd` before it is spawned.
    pub fn prepare(cmd: &mut Command) {
        #[cfg(unix)]
        {
            use std::os::unix::process::CommandExt;
            // A group of its own: one kill reaches the workers too.
            cmd.process_group(0);
        }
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
        #[cfg(not(unix))]
        let _ = cmd;
    }

    /// Take hold of the spawned child.
    pub fn adopt(child: &Child) -> Handle {
        #[cfg(unix)]
        unix::forward_signals(child.id() as i32);
        #[cfg(windows)]
        return Handle { job: windows::Job::adopt(child) };
        #[cfg(not(windows))]
        {
            let _ = child;
            Handle {}
        }
    }

    /// Kill the child and everything it started, then reap it.
    pub fn stop(handle: &Handle, child: &mut Child) {
        stop_group(handle, child);
        // Workers that left the group (Linux: this process is their
        // subreaper and sees them).
        super::tree::kill_all(std::process::id() as i32);
    }

    /// Kill the child with its process group (Unix) or job (Windows), and
    /// nothing else that this process has started.
    pub fn stop_group(handle: &Handle, child: &mut Child) {
        #[cfg(unix)]
        unsafe {
            libc::kill(-(child.id() as i32), libc::SIGKILL);
        }
        #[cfg(windows)]
        if let Some(job) = &handle.job {
            job.terminate();
        }
        #[cfg(not(windows))]
        let _ = handle;
        // Always the direct child, whatever the group or job did.
        let _ = child.kill();
    }

    /// How the child ended, in words, when it did not exit with a code.
    pub fn signal_of(status: &std::process::ExitStatus) -> Option<i32> {
        #[cfg(unix)]
        {
            use std::os::unix::process::ExitStatusExt;
            status.signal()
        }
        #[cfg(not(unix))]
        {
            let _ = status;
            None
        }
    }

    #[cfg(unix)]
    mod unix {
        use std::sync::atomic::{AtomicI32, Ordering};

        static GROUP: AtomicI32 = AtomicI32::new(0);

        extern "C" fn on_signal(sig: libc::c_int) {
            // Only async-signal-safe calls: kill and _exit.
            let group = GROUP.load(Ordering::SeqCst);
            unsafe {
                if group > 0 {
                    libc::kill(-group, libc::SIGKILL);
                }
                libc::_exit(128 + sig);
            }
        }

        /// The child is not in the terminal's foreground group, so an
        /// interrupt reaches only this process: pass it on as a kill of the
        /// child's group. (Linux kills the child through PR_SET_PDEATHSIG as
        /// well; elsewhere a SIGKILL of this process leaves the child.)
        pub fn forward_signals(group: i32) {
            GROUP.store(group, Ordering::SeqCst);
            for sig in [libc::SIGINT, libc::SIGTERM, libc::SIGHUP] {
                unsafe {
                    libc::signal(sig, on_signal as extern "C" fn(libc::c_int) as libc::sighandler_t);
                }
            }
        }
    }

    /// A job object with `KILL_ON_JOB_CLOSE`: terminating it, or this
    /// process ending, ends every process in it. Declared by hand from
    /// kernel32 (no Windows bindings among the dependencies). A process the
    /// child starts before it is assigned to the job (a window of a few
    /// instructions after spawn; km starts workers only after reading the
    /// ontology) is outside the job and may survive.
    #[cfg(windows)]
    mod windows {
        use std::ffi::c_void;
        use std::os::windows::io::AsRawHandle;

        type Handle = *mut c_void;

        #[repr(C)]
        #[derive(Default)]
        struct BasicLimit {
            per_process_user_time_limit: i64,
            per_job_user_time_limit: i64,
            limit_flags: u32,
            minimum_working_set_size: usize,
            maximum_working_set_size: usize,
            active_process_limit: u32,
            affinity: usize,
            priority_class: u32,
            scheduling_class: u32,
        }

        #[repr(C)]
        #[derive(Default)]
        struct IoCounters {
            counts: [u64; 6],
        }

        #[repr(C)]
        #[derive(Default)]
        struct ExtendedLimit {
            basic: BasicLimit,
            io: IoCounters,
            process_memory_limit: usize,
            job_memory_limit: usize,
            peak_process_memory_used: usize,
            peak_job_memory_used: usize,
        }

        const JOB_OBJECT_EXTENDED_LIMIT_INFORMATION: i32 = 9;
        const JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE: u32 = 0x2000;
        const JOB_OBJECT_LIMIT_JOB_MEMORY: u32 = 0x200;

        #[link(name = "kernel32")]
        extern "system" {
            fn CreateJobObjectW(attributes: *mut c_void, name: *const u16) -> Handle;
            fn SetInformationJobObject(job: Handle, class: i32, info: *mut c_void, len: u32) -> i32;
            fn AssignProcessToJobObject(job: Handle, process: Handle) -> i32;
            fn TerminateJobObject(job: Handle, exit_code: u32) -> i32;
        }

        pub struct Job(Handle);

        // The handle is only used from the supervisor thread; it is closed
        // when the process ends, which kills the job.
        unsafe impl Send for Job {}
        unsafe impl Sync for Job {}

        impl Job {
            pub fn adopt(child: &std::process::Child) -> Option<Job> {
                unsafe {
                    let job = CreateJobObjectW(std::ptr::null_mut(), std::ptr::null());
                    if job.is_null() {
                        return None;
                    }
                    let mut info = ExtendedLimit::default();
                    info.basic.limit_flags = JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE;
                    SetInformationJobObject(
                        job,
                        JOB_OBJECT_EXTENDED_LIMIT_INFORMATION,
                        &mut info as *mut ExtendedLimit as *mut c_void,
                        std::mem::size_of::<ExtendedLimit>() as u32,
                    );
                    // A process sees the memory limit of its innermost job only
                    // (`mem`): a limit on the job this process is in would be
                    // hidden from the child by the new job, so the new job
                    // gets the same limit. A second call: if the system
                    // refuses it, the first setting stays.
                    if let Some(limit) = crate::mem::job_limit_bytes().and_then(|limit| usize::try_from(limit).ok()) {
                        info.basic.limit_flags |= JOB_OBJECT_LIMIT_JOB_MEMORY;
                        info.job_memory_limit = limit;
                        SetInformationJobObject(
                            job,
                            JOB_OBJECT_EXTENDED_LIMIT_INFORMATION,
                            &mut info as *mut ExtendedLimit as *mut c_void,
                            std::mem::size_of::<ExtendedLimit>() as u32,
                        );
                    }
                    if AssignProcessToJobObject(job, child.as_raw_handle() as Handle) == 0 {
                        return None;
                    }
                    Some(Job(job))
                }
            }

            pub fn terminate(&self) {
                unsafe {
                    TerminateJobObject(self.0, 1);
                }
            }
        }
    }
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
            // The lower bounds use the clause stream of the route the child
            // runs, so that its engines' inputs can be matched against it.
            "--route" => {
                if let Some(v) = args.get(i + 1) {
                    std::env::set_var("KM_ROUTE", v);
                }
                i += 1;
            }
            _ => {
                if let Some(v) = a.strip_prefix("--format=") {
                    std::env::set_var("KM_INPUT_FORMAT", v);
                } else if let Some(v) = a.strip_prefix("--route=") {
                    std::env::set_var("KM_ROUTE", v);
                }
            }
        }
        i += 1;
    }
}

/// Why the published answer may be incomplete.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Stop {
    Time,
    Memory,
    Failed(Failure),
}

/// How the complete procedure (the child) ended without an answer.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Failure {
    /// An exit code other than 0 (answer), 2 (invalid input or options) and
    /// 3 (outside the supported fragment): 1 is an error of a worker or of
    /// input/output, 124 a worker's own time limit.
    Exit(i32),
    /// Exit 101: a panic (debug builds; release builds abort instead).
    Panic,
    /// Ended by a signal: 6 (abort, a panic in a release build), 9 (killed,
    /// on Linux often the out-of-memory killer), others.
    Signal(i32),
    /// The exit status could not be read.
    Lost,
}

/// Exit codes of `km classify` that refuse the input itself: the anytime
/// mode passes them through and publishes nothing.
const REFUSED_EXITS: [i32; 2] = [2, 3];

impl Stop {
    fn reason(self) -> String {
        match self {
            Stop::Time => "time limit".into(),
            Stop::Memory => "memory limit".into(),
            Stop::Failed(Failure::Exit(124)) => "complete procedure failed: a worker reached its own time limit (exit 124)".into(),
            Stop::Failed(Failure::Exit(code)) => format!("complete procedure failed (exit {code})"),
            Stop::Failed(Failure::Panic) => "complete procedure crashed (panic, exit 101)".into(),
            Stop::Failed(Failure::Signal(6)) => "complete procedure crashed (signal 6, abort)".into(),
            Stop::Failed(Failure::Signal(9)) => "complete procedure was killed (signal 9)".into(),
            Stop::Failed(Failure::Signal(sig)) => format!("complete procedure crashed (signal {sig})"),
            Stop::Failed(Failure::Lost) => "complete procedure ended with an unreadable exit status".into(),
        }
    }
}

/// What the child's exit means: its answer (published, never returns), a
/// refusal of the input (passed through, never returns), or a failure.
fn on_exit(status: std::process::ExitStatus, out_path: &Path, opts: &Options) -> Stop {
    match status.code() {
        Some(0) => publish_complete(out_path, opts),
        Some(code) if REFUSED_EXITS.contains(&code) => {
            // The child's message is on the shared stderr already.
            if let Ok(mut f) = std::fs::File::open(out_path) {
                let _ = std::io::copy(&mut f, &mut std::io::stdout());
            }
            std::process::exit(code)
        }
        Some(101) => Stop::Failed(Failure::Panic),
        Some(code) => Stop::Failed(Failure::Exit(code)),
        None => match child::signal_of(&status) {
            Some(sig) => Stop::Failed(Failure::Signal(sig)),
            None => Stop::Failed(Failure::Lost),
        },
    }
}

/// `KM_*` variables of the caller that the lower bounds tolerate: they only
/// choose the route or the reading of the input (which the supervisor's
/// frontend applies exactly as the child does), the output form, resources,
/// timing reports, or this mode itself. Any other `KM_*` variable can change
/// the clause stream (most are diagnostics); with one set, the supervisor
/// computes no lower bound and reads no snapshot (fail-closed,
/// docs/ANYTIME.md, "The supervisor's own clause stream").
const TOLERATED_ENV: &[&str] = &[
    "KM_ROUTE", "KM_LENIENT", "KM_UNKNOWN_DATATYPES", "KM_INPUT_FORMAT", "KM_IRIS",
    "KM_JSON_GRAPH_EDGES", "KM_ALLOW_APPROXIMATE", "KM_THREADS", "KM_TIMING", "KM_PLUGIN_TIMING",
    "KM_TIMEOUT_SECONDS", "KM_BIN", "KM_SUPERVISOR_PID", "KM_ANYTIME_DEBUG", "KM_ANYTIME_STAGES",
    TEST_STOP_ENV, TIME_LIMIT_ENV, MEMORY_LIMIT_ENV, SNAPSHOT_DIR_ENV, super::tmpfile::RUN_DIR_ENV,
];

/// The caller's `KM_*` variables that are not tolerated (a release default
/// set to its own value is tolerated).
fn untolerated_env() -> Vec<String> {
    let mut out: Vec<String> = std::env::vars_os()
        .filter_map(|(k, v)| {
            let k = k.into_string().ok()?;
            if !k.starts_with("KM_") || TOLERATED_ENV.contains(&k.as_str()) {
                return None;
            }
            let default = crate::routing::RELEASE_DEFAULTS.iter().any(|(dk, dv)| *dk == k && v.to_str() == Some(*dv));
            (!default).then_some(k)
        })
        .collect();
    out.sort();
    out
}

/// `km classify` with limits. Never returns.
pub fn classify_limited(args: Vec<String>, limits: Limits, started: Instant) -> ! {
    let opts = check_options(&args);
    let untolerated = untolerated_env();
    if limits.memory_gb.is_some() && !child::MEMORY_LIMIT_SUPPORTED {
        refuse("--memory-limit (KM_MEMORY_LIMIT) is supported on Linux only: it reads the memory of the process tree from /proc; use --time-limit alone");
    }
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
    child::prepare(&mut cmd);
    let mut child = match cmd.spawn() {
        Ok(c) => c,
        Err(e) => {
            eprintln!("km classify: cannot start {}: {e}", exe.display());
            std::process::exit(1);
        }
    };
    let handle = child::adopt(&child);
    // From here on the environment may change: the child has its own copy.
    // The child removes the worker-only variables before it classifies; so
    // does the supervisor before its own frontend runs.
    let _ = crate::routing::strip_worker_only_environment();
    apply_frontend_options(&args);
    crate::routing::apply_release_defaults();
    let shared = Arc::new(Mutex::new(Bounds::default()));
    let ctx = Arc::new(Context {
        ontology: opts.ontology.as_ref().map(PathBuf::from),
        source_abbrev: if !opts.full_iris {
            opts.ontology
                .as_deref()
                .and_then(|o| super::output_names::SourceAbbrev::for_input(Path::new(o)).ok())
        } else {
            None
        },
        lines: opts.lines,
    });
    if !untolerated.is_empty() {
        let note = format!("no lower bound: {} set", untolerated.join(", "));
        if let Ok(mut g) = shared.lock() {
            g.unavailable = Some(note);
        }
    }
    let bound_thread = opts.ontology.as_ref().filter(|_| untolerated.is_empty()).and_then(|ont| {
        let ont = PathBuf::from(ont);
        let (shared, ctx) = (shared.clone(), ctx.clone());
        std::thread::Builder::new()
            .name("km-anytime-bound".into())
            .stack_size(256 << 20)
            .spawn(move || lower_bounds(ont, shared, ctx))
            .ok()
    });

    let limit = limits.time_s.map(Duration::from_secs_f64);
    // Stop early enough to kill, merge and write inside the limit.
    let stop_at = limit.map(|l| {
        let margin = (l.as_secs_f64() * 0.1).clamp(0.05, 0.5);
        started + l.saturating_sub(Duration::from_secs_f64(margin))
    });
    let memory_cap = limits.memory_gb.map(|gb| (gb * 1e9) as u64);
    let me = std::process::id() as i32;
    let test_stop = test_stop_after().is_some();
    let mut next_mem_check = Instant::now();
    let stop = loop {
        match child.try_wait() {
            Ok(Some(status)) => break on_exit(status, &out_path, &opts),
            Ok(None) => {}
            Err(_) => break Stop::Failed(Failure::Lost),
        }
        let now = Instant::now();
        if test_stop {
            if snap_dir.join(TEST_STOP_FILE).exists() {
                break Stop::Time;
            }
            std::thread::sleep(Duration::from_millis(5));
            continue;
        }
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
        // The child may have finished between the last check and now.
        if let Ok(Some(status)) = child.try_wait() {
            if status.success() {
                publish_complete(&out_path, &opts);
            }
        }
    }
    child::stop(&handle, &mut child);
    let _ = child.wait();
    tree::reap();
    debug(started, "workers stopped");
    if test_stop {
        // The test hook judges the snapshots, not the timing: wait for all
        // the lower bounds.
        if let Some(h) = bound_thread {
            let _ = h.join();
        }
        publish_partial(stop, &snap_dir, &shared, &opts, &ctx, started, None);
    }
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

/// Why the child's finished answer is still not complete for the input: it
/// drops axioms (`DROPPED N`, N > 0) or is approximate (a forced route with
/// `KM_ALLOW_APPROXIMATE=1`). `None` when it is complete. An answer whose
/// marks cannot be read counts as incomplete.
fn answer_shortfall(f: &mut std::fs::File, lines: bool) -> Option<String> {
    let unreadable = || Some("the complete procedure's answer could not be checked for drops".to_string());
    let (dropped, approximate) = if lines {
        let _ = f.seek(SeekFrom::Start(0));
        let mut r = BufReader::new(&mut *f);
        let mut head = [String::new(), String::new(), String::new()];
        for line in head.iter_mut() {
            if r.read_line(line).unwrap_or(0) == 0 {
                break;
            }
        }
        let Some(dropped) = head[1].trim_end().strip_prefix("DROPPED ").and_then(|n| n.parse::<u64>().ok()) else {
            return unreadable();
        };
        let approximate = head[2].strip_prefix("APPROXIMATE\t").map(|r| r.trim_end().to_string());
        (dropped, approximate)
    } else {
        // The keys follow `subsumptions` and `unsatisfiable`: read the file
        // from the end in growing pieces until the top-level `"dropped": N`
        // is in view. Inside a string the quotes would be escaped, and a
        // class named `dropped` as a key is followed by `[`, so the last
        // `"dropped": <digit>` is the key.
        let len = f.metadata().map(|m| m.len()).unwrap_or(0);
        let mut size = 1u64 << 16;
        loop {
            let take = size.min(len);
            let mut tail = vec![0u8; take as usize];
            if f.seek(SeekFrom::Start(len - take)).is_err() || f.read_exact(&mut tail).is_err() {
                return unreadable();
            }
            let key = b"\"dropped\": ";
            let found = tail
                .windows(key.len() + 1)
                .rposition(|w| &w[..key.len()] == key && w[key.len()].is_ascii_digit());
            if let Some(at) = found {
                let rest = &tail[at + key.len()..];
                let digits = rest.iter().take_while(|b| b.is_ascii_digit()).count();
                let Some(dropped) = std::str::from_utf8(&rest[..digits]).ok().and_then(|n| n.parse::<u64>().ok()) else {
                    return unreadable();
                };
                let after = &rest[digits..];
                let approximate = after.starts_with(b", \"approximate\": \"").then(|| {
                    let mut de = serde_json::Deserializer::from_slice(&after[17..]).into_iter::<String>();
                    de.next().and_then(Result::ok).unwrap_or_default()
                });
                break (dropped, approximate);
            }
            if take == len {
                return unreadable();
            }
            size *= 4;
        }
    };
    match (dropped, approximate) {
        (_, Some(reason)) => Some(format!("the complete procedure's answer is approximate: {reason}")),
        (0, None) => None,
        (n, None) => Some(format!("the complete procedure's answer drops {n} axioms")),
    }
}

/// The child's answer with the mark `complete`, or the mark `incomplete`
/// with the reason when the answer drops axioms or is approximate.
fn publish_complete(path: &Path, opts: &Options) -> ! {
    let stdout = std::io::stdout();
    let mut w = std::io::BufWriter::with_capacity(1 << 20, stdout.lock());
    let Ok(mut f) = std::fs::File::open(path) else { std::process::exit(1) };
    let shortfall = answer_shortfall(&mut f, opts.lines);
    let _ = f.seek(SeekFrom::Start(0));
    if opts.lines {
        // The mark after the CONSISTENT and DROPPED rows.
        let mut r = BufReader::with_capacity(1 << 20, f);
        let mut line = String::new();
        for _ in 0..2 {
            line.clear();
            if r.read_line(&mut line).unwrap_or(0) == 0 {
                break;
            }
            let _ = w.write_all(line.as_bytes());
        }
        let _ = match &shortfall {
            None => w.write_all(b"COMPLETE\n"),
            Some(reason) => writeln!(w, "INCOMPLETE\t{}", reason.replace(['\t', '\n'], " ")),
        };
        let _ = std::io::copy(&mut r, &mut w);
    } else {
        // Insert the mark before the closing brace of the object.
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
        let _ = match &shortfall {
            None => w.write_all(b", \"complete\": true"),
            Some(reason) => write!(
                w,
                ", \"complete\": false, \"incomplete_reason\": {}",
                serde_json::to_string(reason).unwrap_or_else(|_| "\"\"".into())
            ),
        };
        let _ = w.write_all(&tail[brace..]);
    }
    let _ = w.flush();
    if let Some(reason) = shortfall {
        eprintln!("km classify: the answer is marked incomplete: {reason}");
    }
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
    let asserted: std::collections::HashSet<&str> =
        meta.asserted_classes.iter().map(String::as_str).collect();
    let mut delta = Rows::new();
    let empty = BTreeSet::new();
    for (a, sups) in cb_rows {
        if !public.contains(a.as_str()) {
            if asserted.contains(a.as_str()) && sups.iter().any(|b| super::is_bottom(b)) {
                delta.entry(a).or_default().insert(BOTTOM.to_string());
            }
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
    let (meta, prepared, unavailable, source, claimable) = {
        let g = shared.lock().unwrap_or_else(|e| e.into_inner());
        (g.meta.clone(), g.prepared.clone(), g.unavailable.clone(), g.source.clone(), g.consistency_claimable)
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
        note.push_str("; engine snapshots skipped (time)");
        return unchanged(note);
    }
    let Some(source) = source else {
        note.push_str("; engine snapshots not used (own clause set not fingerprinted yet)");
        return unchanged(note);
    };
    let mut harvest = read_snapshots(snap_dir, &source);
    if harvest.poisoned {
        note.push_str("; engine snapshots not used (a route rewrote the ontology)");
        return unchanged(note);
    }
    if !stage_enabled('T') {
        // Diagnostics: leave the tableau snapshots out.
        harvest = read_snapshots_kind(snap_dir, &source, "cb-");
    }
    let used = |k: &str| harvest.used.get(k).copied().unwrap_or(0);
    // A tableau model of exactly the clause stream is a model of the
    // ontology only when the stream is exact for satisfiability.
    harvest.consistent &= claimable;
    let consistent = harvest.consistent.then_some(true).or(prepared.answer.consistent);
    let delta = cb_delta(&meta, &prepared.rows, std::mem::take(&mut harvest.rows));
    let delta_rows = sum_rows(&delta);
    note.push_str(&format!(
        "; engine snapshots: CB {}, tableau {}, ignored {}, new rows {delta_rows}{}",
        used("cb"),
        used("ht"),
        harvest.rejected,
        if harvest.consistent { ", consistency established by the tableau" } else { "" }
    ));
    if delta.is_empty() {
        if consistent == prepared.answer.consistent {
            return unchanged(note);
        }
        return (Answer::Built(Partial { consistent, ..prepared.answer.clone() }), note);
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
            consistent,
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
    if let Stop::Failed(_) = stop {
        // Not a limit: say plainly that the complete procedure broke down
        // and that what follows is the partial answer (exit status 0).
        eprintln!(
            "km classify: the {reason} after {elapsed:.2} s; published the partial answer instead, \
             which {} ({} subsumptions, {} unsatisfiable classes; {note})",
            if p.complete { "is complete" } else { "may be incomplete" },
            p.subsumptions.len(),
            p.unsatisfiable.len()
        );
    } else if p.complete {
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

    fn source_input(clauses: &[(&str, &str)]) -> crate::json_io::JInput {
        use crate::json_io::{JAtom, JClause, JTerm};
        let c = |n: &str| JAtom::Concept { concept: n.into(), term: JTerm::Var { name: "x".into() } };
        crate::json_io::JInput {
            clauses: clauses.iter().map(|(a, b)| JClause { body: vec![c(a)], head: vec![c(b)] }).collect(),
            cb_typed_source: None,
            rbox: Vec::new(),
            cardinalities: Vec::new(),
            definers: Vec::new(),
            source_axioms: Vec::new(),
            source_axioms_complete: false,
            nominal_abox: Default::default(),
            rules: Vec::new(),
            data_roles: Vec::new(),
            cbalg_source: None,
        }
    }

    fn scratch(tag: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!("km-anytime-test-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        dir
    }

    fn put_input(dir: &Path, id: &str, input: &crate::json_io::JInput, side: bool) {
        std::fs::write(dir.join(format!("{id}.json")), serde_json::to_vec(&input_print(input, side)).unwrap()).unwrap();
    }

    fn put_snap(dir: &Path, file: &str, input: &str, consistent: bool, rows: &str) {
        let body = format!(r#"{{"format":"{SNAPSHOT_FORMAT}","input":"{input}","consistent":{consistent},"rows":{rows}}}"#);
        std::fs::write(dir.join(file), body).unwrap();
    }

    #[test]
    fn a_finished_answer_is_checked_for_drops_and_approximation() {
        let dir = scratch("shortfall");
        let check = |body: &str, lines: bool| {
            let path = dir.join("answer");
            std::fs::write(&path, body).unwrap();
            answer_shortfall(&mut std::fs::File::open(&path).unwrap(), lines)
        };
        assert_eq!(check("CONSISTENT 1\nDROPPED 0\nSUB\t:A\t:B\n", true), None);
        assert!(check("CONSISTENT 1\nDROPPED 2\n", true).unwrap().contains("drops 2 axioms"));
        assert!(check("CONSISTENT 1\nDROPPED 3\nAPPROXIMATE\troute x\n", true).unwrap().ends_with("approximate: route x"));
        assert!(check("garbage", true).is_some());
        // A class named `dropped` (grouped form) and a note quoting the key
        // do not mislead the reader.
        let json = r#"{"consistent": true, "subsumptions": {"dropped": [":B"]}, "unsatisfiable": [], "dropped": 0, "lenient": ["\"dropped\": 7"]}"#;
        assert_eq!(check(json, false), None);
        let json = r#"{"consistent": true, "subsumptions": [], "unsatisfiable": [], "dropped": 4, "approximate": "route `default` drops 4"}"#;
        assert!(check(json, false).unwrap().ends_with("approximate: route `default` drops 4"));
        // Long lenient notes after the key: the reader grows its window.
        let big = format!(
            r#"{{"consistent": true, "subsumptions": [{}], "unsatisfiable": [], "dropped": 5, "lenient": [{}]}}"#,
            vec![r#"[":A", ":B"]"#; 50_000].join(", "),
            vec![r#""note \"dropped\": 0""#; 20_000].join(", ")
        );
        assert!(check(&big, false).unwrap().contains("drops 5 axioms"));
        assert!(check("{}", false).is_some());
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn a_poisoned_or_torn_snapshot_is_not_read() {
        let dir = scratch("torn");
        let src = source_input(&[("A", "B"), ("C", "D")]);
        let source = SourcePrint::of(&src);
        put_input(&dir, "in-1-0", &src, false);
        put_snap(&dir, "cb-1-1.json", "in-1-0", false, r#"[["A",["B"]]]"#);
        std::fs::write(dir.join("cb-1-2.json"), br#"{"format":"km-anytime-snap-v2","input":"in-1-0","rows":[["C",["D"#).unwrap();
        let h = read_snapshots(&dir, &source);
        assert_eq!((h.used.get("cb").copied(), h.poisoned), (Some(1), false));
        assert_eq!(h.rows, vec![("A".to_string(), vec!["B".to_string()])]);
        std::fs::write(dir.join(POISON_FILE), b"x").unwrap();
        let h = read_snapshots(&dir, &source);
        assert!(h.poisoned && h.rows.is_empty());
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// Fail-closed provenance: a snapshot is used only when its input is
    /// shown to be part of the supervisor's clause set.
    #[test]
    fn a_snapshot_is_used_only_with_a_matching_input() {
        let dir = scratch("prov");
        let src = source_input(&[("A", "B"), ("C", "D")]);
        let source = SourcePrint::of(&src);
        // No registered input, an unknown id, an old-format file: ignored.
        put_snap(&dir, "cb-9-0.json", "in-9-9", false, r#"[["X",["Y"]]]"#);
        put_snap(&dir, "cb-9-1.json", "../etc", false, r#"[["X",["Y"]]]"#);
        std::fs::write(dir.join("cb-9-2.json"), br#"{"format":"km-anytime-cb-v1","rows":[["X",["Y"]]]}"#).unwrap();
        // A stronger input (one clause the ontology lacks): ignored.
        put_input(&dir, "in-9-3", &source_input(&[("A", "B"), ("A", "Z")]), false);
        put_snap(&dir, "cb-9-4.json", "in-9-3", false, r#"[["A",["Z"]]]"#);
        // Same clauses, other side data, for a reasoner that reads them: ignored.
        let mut other_side = source_input(&[("A", "B"), ("C", "D")]);
        other_side.data_roles.push("d".into());
        put_input(&dir, "in-9-5", &other_side, true);
        put_snap(&dir, "ht-9-6.json", "in-9-5", true, r#"[["C",["Q"]]]"#);
        let h = read_snapshots(&dir, &source);
        assert!(h.rows.is_empty(), "{h:?}");
        assert_eq!(h.rejected, 4); // the old-format file is not even a snapshot
        assert!(!h.consistent);
        // A subset input is used, but says nothing about consistency.
        put_input(&dir, "in-9-7", &source_input(&[("A", "B")]), true);
        put_snap(&dir, "ht-9-8.json", "in-9-7", true, r#"[["A",["B"]]]"#);
        let h = read_snapshots(&dir, &source);
        assert_eq!(h.rows, vec![("A".to_string(), vec!["B".to_string()])]);
        assert!(!h.consistent);
        // Consistency only from a tableau over exactly the ontology's input.
        put_input(&dir, "in-9-9", &src, true);
        put_snap(&dir, "cb-9-10.json", "in-9-9", true, "[]");
        assert!(!read_snapshots(&dir, &source).consistent);
        put_snap(&dir, "ht-9-11.json", "in-9-9", true, "[]");
        assert!(read_snapshots(&dir, &source).consistent);
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn an_input_with_an_individual_is_not_tbox_only() {
        use crate::json_io::{JAtom, JClause, JTerm};
        let mut input = source_input(&[("A", "B")]);
        assert!(input_is_tbox_only(&input));
        input.clauses.push(JClause {
            body: vec![],
            head: vec![JAtom::Concept { concept: "A".into(), term: JTerm::Ind { name: "a".into() } }],
        });
        assert!(!input_is_tbox_only(&input));
    }
}
