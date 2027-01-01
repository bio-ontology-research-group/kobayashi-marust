//! Pure-Rust classify orchestrator — the replacement for
//! `engine/py/owl_classify.py`. A typed supervisor that spawns the worker
//! reasoners (`ofn`, `elc`, `kobayashi-marust`, and later `tableau_cli`) as
//! subprocesses, preserving the process-isolation the memory-watchdog and the
//! reasoner races depend on.
//!
//! Phase 1 (this file) implements the production path with all race flags off:
//!   ofn --meta  ->  (el_rbox_safe ? elc : CB-engine-adaptive)  ->  output map.
//! The elc PARTIAL-certificate residue (exit 4) is resolved by re-running the
//! engine on `KM_QUERIES`. Races (absorbed/plain, CB/tableau, CB/HT, elc/CB)
//! and the `cb_to_ht` conversion land in later phases.

pub mod cb_to_ht;
pub mod cbalg_audit;
pub mod config;
pub mod engine_run;
pub mod explain;
pub mod features;
mod flat_nf1;
mod finite_cover;
pub(crate) mod finite_cover_check;
pub(crate) mod classification_check;
mod consistency_guard;
mod publication_check;
pub mod query_check;
pub use finite_cover::{find_cover_model, CoverModel, CoverQuery};
pub mod frontend_check;
pub mod frontend_run;
pub(crate) mod inert_sorts;
mod horn_contexts;
pub mod handoff;
pub mod input;
pub mod mirror;
pub mod model_export;
pub mod model_check;
pub(crate) mod finite_check;
mod abox_quotient;
mod positive_abox_quotient;
mod symbolic_source;
mod data_source;
pub(crate) mod public_subjects;
pub mod race;
pub mod properties;
pub mod data_properties;
pub mod abox_rows;
pub mod anytime;
pub mod output_names;
mod attempt_budget;
pub mod realize;
pub mod tmpfile;

use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs::File;
use std::io::{BufRead, BufReader, Read, Write};
use std::path::Path;
use std::sync::Arc;

pub use config::Config;
use config::Mechanism;

/// Canonical spellings of the OWL bottom concept (⊥).
///
/// A class in another namespace may legitimately have local name `Nothing`;
/// the frontend keeps it as an ordinary named class, so bare `Nothing` must
/// not be interpreted as OWL bottom here.
/// The declared classes for which a consistent worker answer carries no
/// subject row (rows with no superclass count), in declaration order, or
/// `None` when every declared class is covered. Residue names an answer
/// still lists as unresolved are not covered.
pub(crate) fn undeclared_coverage(out: &EngineOut, declared: &[String]) -> Option<Vec<String>> {
    if declared.is_empty() {
        return None;
    }
    let mut covered: crate::fxhash::FxHashSet<&str> = crate::fxhash::FxHashSet::default();
    if let Some(compact) = &out.compact_subsumptions {
        for (subject, _) in &compact.rows {
            covered.insert(compact.names[*subject as usize].as_ref());
        }
    }
    for subject in out.subsumptions.keys() {
        covered.insert(subject.as_str());
    }
    for name in &out.unresolved {
        covered.remove(name.as_str());
    }
    let missing: Vec<String> = declared
        .iter()
        .filter(|name| !covered.contains(name.as_str()))
        .cloned()
        .collect();
    (!missing.is_empty()).then_some(missing)
}

fn is_bottom(s: &str) -> bool {
    s == "owl:Nothing" || s == "http://www.w3.org/2002/07/owl#Nothing" || s == "\u{22A5}"
}

pub(crate) fn inconsistent_unsatisfiable_classes_from_text(
    text: &str,
) -> Result<Vec<String>, OrchestrateError> {
    let canonical = crate::frontend::builtin_aliases::canonicalize(text)
        .map_err(OrchestrateError::from_conformance)?;
    let prefixes = crate::frontend::iri::parse_prefixes(&canonical)
        .map_err(OrchestrateError::InvalidOntology)?;
    let mut builder = crate::frontend::profile::SourceProfileBuilder::new();
    crate::frontend::parse::for_each_ontology_child(&canonical, |node| {
        builder.observe(&node);
        Ok(())
    })
    .map_err(|e| OrchestrateError::OutOfFragment(e.0))?;
    let mut out = std::collections::BTreeSet::new();
    for raw in builder.class_names() {
        let raw = raw.trim();
        if raw.is_empty() || raw.starts_with("_:") || matches!(raw, "\u{22a4}" | "\u{22a5}") {
            continue;
        }
        let abs = crate::frontend::iri::resolve_token_or_self(raw, &prefixes);
        if abs.is_empty()
            || abs.starts_with("_:")
            || crate::frontend::iri::is_builtin_class_iri(abs.as_ref())
        {
            continue;
        }
        out.insert(abs.into_owned());
    }
    Ok(out.into_iter().collect())
}

pub(crate) fn inconsistent_unsatisfiable_classes(
    ont: &Path,
) -> Result<Vec<String>, OrchestrateError> {
    let _synth = crate::frontend::synthetic::enter_root_if_needed();
    let prepared = input::prepare_for_reasoning(ont)?;
    let text = std::fs::read_to_string(prepared.path())?;
    let text = if crate::frontend::lenient::enabled() {
        let _env_guard = crate::routing::EnvironmentGuard::capture();
        let (rewritten, _) = crate::frontend::lenient::rewrite_source(&text)
            .map_err(OrchestrateError::from_conformance)?;
        rewritten
    } else {
        std::borrow::Cow::Borrowed(text.as_str())
    };
    inconsistent_unsatisfiable_classes_from_text(&text)
}

/// Flatten full-IRI rows into the same lexicographic order as sorting all
/// `[subject, superclass]` pairs globally, but compare each repeated subject
/// only at row granularity.
fn flatten_grouped_subsumptions(grouped: BTreeMap<String, Vec<String>>) -> Vec<[String; 2]> {
    let pair_count: usize = grouped.values().map(Vec::len).sum();
    let mut pairs = Vec::with_capacity(pair_count);
    for (subject, mut supers) in grouped {
        supers.sort_unstable();
        pairs.extend(
            supers
                .into_iter()
                .map(|superclass| [subject.clone(), superclass]),
        );
    }
    pairs
}

pub(super) struct GroupedJsonTaxonomy {
    pub(super) iris: Vec<Arc<str>>,
    pub(super) rows: BTreeMap<u32, Vec<u32>>,
    /// An acyclic named-subclass graph whose transitive closure is emitted one
    /// subject at a time. This avoids retaining every pair for very large flat
    /// taxonomies while preserving the canonical subject/superclass order.
    pub(super) reachability_graph: Option<Vec<Vec<u32>>>,
}

impl GroupedJsonTaxonomy {
    /// Call `f` on every published pair `(subject, superclass)` in
    /// serialization order. With a reachability graph, `graph_edges` gives the
    /// graph's non-reflexive edges (`--json-edges`), otherwise the transitive
    /// closure one subject at a time, reflexive pairs omitted.
    pub(super) fn try_for_each_pair<E>(
        &self,
        graph_edges: bool,
        mut f: impl FnMut(&str, &str) -> Result<(), E>,
    ) -> Result<(), E> {
        if let Some(graph) = &self.reachability_graph {
            if graph_edges {
                // Same named graph as the expanded encoder. Consumers
                // take its closure; omitting self edges preserves it.
                // See TaxonomyGraphSerialization.graph_encoding_same_closure.
                for (subject, successors) in graph.iter().enumerate() {
                    for &superclass in successors {
                        if subject != superclass as usize {
                            f(self.iris[subject].as_ref(), self.iris[superclass as usize].as_ref())?;
                        }
                    }
                }
                return Ok(());
            }
            // One row per subject: `flatcore::flat_reach_row` (Aeneas-translated,
            // proved in lean-aeneas/FlatCore: the classes strictly reachable
            // from the subject other than the subject, each once). Marking the
            // source first lets a cycle emit every equivalent peer but never
            // `source ⊑ source`.
            let mut seen = vec![0u32; graph.len()];
            let mut generation = 0u32;
            let mut stack = Vec::new();
            let mut reached = Vec::new();
            for subject in 0..graph.len() {
                let (next, count) = crate::flatcore::flat_reach_row(
                    graph, subject as u32, &mut seen, generation, &mut stack, &mut reached,
                );
                generation = next;
                let row = &mut reached[..count];
                row.sort_unstable();
                for superclass in row.iter() {
                    f(self.iris[subject].as_ref(), self.iris[*superclass as usize].as_ref())?;
                }
            }
            return Ok(());
        }
        for (subject, supers) in &self.rows {
            for superclass in supers {
                f(self.iris[*subject as usize].as_ref(), self.iris[*superclass as usize].as_ref())?;
            }
        }
        Ok(())
    }
}

struct JsonIriIds<'a> {
    // Output mapping probes this table once per emitted superclass. Ordering is
    // carried by `iris`/`by_iri`, not this lookup-only index, so a hash table
    // avoids a logarithmic string-tree walk for every taxonomy pair without
    // changing the serialized order or relation.
    local_ids: HashMap<&'a str, u32>,
    by_iri: BTreeMap<Arc<str>, u32>,
    iris: Vec<Arc<str>>,
    appended_fallback: bool,
}

impl<'a> JsonIriIds<'a> {
    fn new(map: &'a BTreeMap<String, String>) -> Self {
        let distinct: std::collections::BTreeSet<&str> = map.values().map(String::as_str).collect();
        let mut by_iri = BTreeMap::new();
        let mut iris = Vec::with_capacity(distinct.len());
        for iri in distinct {
            let id = iris.len() as u32;
            let iri: Arc<str> = Arc::from(iri);
            by_iri.insert(Arc::clone(&iri), id);
            iris.push(iri);
        }
        let local_ids = map
            .iter()
            .map(|(local, full)| {
                (
                    local.as_str(),
                    *by_iri
                        .get(full.as_str())
                        .expect("frontend IRI value was indexed"),
                )
            })
            .collect();
        Self {
            local_ids,
            by_iri,
            iris,
            appended_fallback: false,
        }
    }

    fn id(&mut self, local: &str) -> u32 {
        if let Some(&id) = self.local_ids.get(&local) {
            return id;
        }
        if let Some(&id) = self.by_iri.get(local) {
            return id;
        }
        let id = self.iris.len() as u32;
        let iri: Arc<str> = Arc::from(local);
        self.by_iri.insert(Arc::clone(&iri), id);
        self.iris.push(iri);
        self.appended_fallback = true;
        id
    }

    fn finish(self, mut rows: BTreeMap<u32, Vec<u32>>) -> GroupedJsonTaxonomy {
        if !self.appended_fallback {
            for supers in rows.values_mut() {
                supers.sort_unstable();
            }
            return GroupedJsonTaxonomy {
                iris: self.iris,
                rows,
                reachability_graph: None,
            };
        }

        // Fallback names are rare and were appended after the frontend map.
        // Restore lexicographic id order once, then sort compact integer rows.
        let mut remap = vec![0u32; self.iris.len()];
        let mut iris = Vec::with_capacity(self.iris.len());
        for (new, (iri, old)) in self.by_iri.into_iter().enumerate() {
            remap[old as usize] = new as u32;
            iris.push(iri);
        }
        let mut remapped = BTreeMap::new();
        for (subject, mut supers) in rows {
            for superclass in &mut supers {
                *superclass = remap[*superclass as usize];
            }
            supers.sort_unstable();
            remapped
                .entry(remap[subject as usize])
                .or_insert_with(Vec::new)
                .extend(supers);
        }
        GroupedJsonTaxonomy {
            iris,
            rows: remapped,
            reachability_graph: None,
        }
    }
}

fn mapped_iri<'a>(map: &'a BTreeMap<String, String>, iri: &'a str) -> &'a str {
    map.get(iri).map_or(iri, String::as_str)
}

// ---------------------------------------------------------------------------
// errors (hand-rolled; no extra dependency)
// ---------------------------------------------------------------------------
#[derive(Debug)]
pub enum OrchestrateError {
    /// Source violates OWL 2 DL constraints (DL-safe rules are an extension).
    InvalidOntology(String),
    /// ofn exit 3: ontology outside the supported fragment (datatypes)
    OutOfFragment(String),
    /// The supervisor stopped a worker at its configured wall-clock deadline.
    WorkerTimeout {
        bin: String,
        stderr: String,
    },
    /// The supervisor observed a worker exceeding its configured RSS limit.
    WorkerMemoryLimit {
        bin: String,
        stderr: String,
    },
    /// a worker exited non-zero (other than the modelled elc 3/4 codes)
    Worker {
        bin: String,
        code: i32,
        stderr: String,
    },
    /// failed to spawn a worker binary
    Spawn {
        bin: String,
        source: std::io::Error,
    },
    Io(std::io::Error),
    Json(serde_json::Error),
}

impl std::fmt::Display for OrchestrateError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            OrchestrateError::InvalidOntology(m) => write!(f, "{m}"),
            OrchestrateError::OutOfFragment(m) => write!(f, "out of fragment: {m}"),
            OrchestrateError::WorkerTimeout { bin, stderr } => {
                write!(f, "worker {bin} exceeded its time limit: {stderr}")
            }
            OrchestrateError::WorkerMemoryLimit { bin, stderr } => {
                write!(f, "worker {bin} exceeded its RSS limit: {stderr}")
            }
            OrchestrateError::Worker { bin, code, stderr } => {
                if *code < 0 {
                    write!(f, "worker {bin} terminated by signal {}: {stderr}", -code)
                } else {
                    write!(f, "worker {bin} exited {code}: {stderr}")
                }
            }
            OrchestrateError::Spawn { bin, source } => write!(f, "spawn {bin}: {source}"),
            OrchestrateError::Io(e) => write!(f, "io: {e}"),
            OrchestrateError::Json(e) => write!(f, "json: {e}"),
        }
    }
}
impl std::error::Error for OrchestrateError {}
impl OrchestrateError {
    fn from_conformance(message: String) -> Self {
        if message.starts_with("OWL 2 DL validation resource limit:")
            || message.starts_with("OWL 2 DL validation unsupported:") {
            Self::OutOfFragment(message)
        } else {
            Self::InvalidOntology(message)
        }
    }
    /// Preserve an observed timeout in the command-line resource contract.
    pub fn exit_code(&self) -> i32 {
        match self {
            Self::InvalidOntology(_) => 2,
            Self::OutOfFragment(_) => 3,
            Self::WorkerTimeout { .. } => 124,
            _ => 1,
        }
    }
}
impl From<std::io::Error> for OrchestrateError {
    fn from(e: std::io::Error) -> Self {
        OrchestrateError::Io(e)
    }
}
impl From<serde_json::Error> for OrchestrateError {
    fn from(e: serde_json::Error) -> Self {
        OrchestrateError::Json(e)
    }
}

// ---------------------------------------------------------------------------
// data
// ---------------------------------------------------------------------------
/// The reasoner-output JSON shape shared by the engine and elc:
/// `{subsumptions:{A:[B,...]}, inconsistent, dropped, unresolved}`.
/// `subsumptions`, `inconsistent` and `dropped` are REQUIRED: both workers
/// always serialise them (`JOutput` / `ElcOutput`), so an empty or truncated
/// object must fail to parse and surface as a worker error instead of
/// decoding into a fail-open "consistent, nothing subsumes" answer. Only
/// `unresolved` is legitimately absent (elc skips it when empty).
#[derive(serde::Deserialize, Default)]
pub struct EngineOut {
    pub subsumptions: BTreeMap<String, Vec<String>>,
    /// Complete ELC workers may retain one copy of each concept name and use
    /// integer relation endpoints. Other workers and partial ELC answers keep
    /// the established map representation.
    #[serde(skip)]
    pub compact_subsumptions: Option<crate::json_io::CompactElcOutput>,
    pub inconsistent: bool,
    pub dropped: usize,
    /// elc exit-4 residue (named subjects the certificate could not determine)
    #[serde(default)]
    pub unresolved: Vec<String>,
    /// The answer came as a pair list (HT, bridge and tableau workers,
    /// `race::tableau_to_out`), which has no subject rows: a class without a
    /// named superclass is absent by construction, so the publication
    /// coverage guard cannot check it (docs/ROUTING.md).
    #[serde(skip)]
    pub pair_form: bool,
    #[serde(skip)]
    pub worker_model_path: Option<std::path::PathBuf>,
    #[serde(skip)]
    pub worker_model_payload: Option<Arc<model_export::WorkerModelPayload>>,
}

/// The final classification, serialised exactly like `owl_classify`'s output.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize)]
pub struct Classification {
    pub consistent: bool,
    pub subsumptions: Vec<[String; 2]>,
    pub unsatisfiable: Vec<String>,
    pub dropped: usize,
    /// Set when a forced route published this answer although it did not
    /// represent the whole input (`KM_ALLOW_APPROXIMATE=1`). The reason names
    /// the route and the dropped constructs. Absent on every exact answer, in
    /// which case the serialised shape is unchanged.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub approximate: Option<String>,
}

impl Classification {
    /// The answer as the certified audit compares it (`cbalg_audit`).
    pub fn cbalg_published(&self) -> cbalg_audit::Published {
        cbalg_audit::Published {
            consistent: self.consistent,
            pairs: self
                .subsumptions
                .iter()
                .filter(|[a, b]| a != b)
                .map(|[a, b]| (a.clone(), b.clone()))
                .collect(),
            unsatisfiable: self.unsatisfiable.iter().cloned().collect(),
        }
    }
}

/// Internal oracle provenance kept out of the stable classification shape.
pub(crate) struct ClassificationEvidence {
    pub classification: Classification,
    /// Final full-IRI rows retained in grouped form for the JSON-only CLI.
    /// Library and explanation callers keep the established flat API.
    grouped_subsumptions: Option<GroupedJsonTaxonomy>,
    /// An exact consistency mechanism covered the complete source even when a
    /// later taxonomy-only fall-through could not retain every clause.
    pub consistency_certified: bool,
}

pub(crate) fn parse_out(res: &engine_run::EngineResult) -> Result<EngineOut, OrchestrateError> {
    parse_out_path(res.stdout.path())
}

pub(crate) fn parse_out_path(path: &Path) -> Result<EngineOut, OrchestrateError> {
    let worker_model_path = model_export::worker_model_sidecar_if_exists(path);
    let mut reader = BufReader::new(File::open(path)?);
    if crate::json_io::is_elc_output_binary(reader.fill_buf()?) {
        let mut bytes = Vec::new();
        reader.read_to_end(&mut bytes)?;
        let compact = crate::json_io::decode_elc_output_binary(&bytes)?
            .ok_or_else(|| std::io::Error::other("missing compact ELC output header"))?;
        return Ok(EngineOut {
            inconsistent: compact.inconsistent,
            dropped: compact.dropped,
            subsumptions: BTreeMap::new(),
            compact_subsumptions: Some(compact),
            unresolved: Vec::new(),
            pair_form: false,
            worker_model_path,
            worker_model_payload: None,
        });
    }
    // Read the whole worker document, then parse the slice: serde_json's
    // streaming reader parses byte by byte through `IoRead` and took 1.5 s of
    // the 2.2 s output mapping on ore_ont_11085 (a 1.6 GB answer). The bytes
    // and the parsed value are the same either way.
    let mut bytes = Vec::new();
    reader.read_to_end(&mut bytes)?;
    let mut out: EngineOut = serde_json::from_slice(&bytes)?;
    drop(bytes);
    out.worker_model_path = worker_model_path;
    Ok(out)
}

/// The CB stack chosen by the production flags. Mirrors `owl_classify`'s
/// `cb_stack` closure: absorption portfolio (KM_ABSORB_PORTFOLIO + KM_ABSORB) is
/// raced against the tableau when KM_TAB_RACE, the tableau alone races the plain
/// adaptive engine when only KM_TAB_RACE, else the bare adaptive engine.
///
/// `engine_threads` is the effective `KM_THREADS` for every engine run in the
/// stack — `cfg.threads` normally, or a reduced count when the HT racer reserved
/// a core (Python achieves this by mutating the global `os.environ`; the Rust
/// port threads it explicitly).
///
/// `engine_clauses` is the plain CB engine's input: `clauses_path` itself, or
/// its copy with the inert object sorts released in nominal mode
/// (`nominal_cb_clause_input`). The tableau and the absorption portfolio keep
/// `clauses_path`.
fn cb_stack(
    cfg: &Config,
    ont: &std::path::Path,
    clauses_path: &std::path::Path,
    absorbed_clauses: &std::path::Path,
    engine_clauses: &std::path::Path,
    named: &HashSet<String>,
    engine_threads: race::ThreadBudget,
    allow_plain_ofn_probe: bool,
    suppress_ieee_thresholds: bool,
) -> Result<EngineOut, OrchestrateError> {
    if allow_plain_ofn_probe && cfg.absorb_portfolio && cfg.absorb_on {
        if cfg.tab_race {
            return race::race_cb_vs_tableau(cfg, clauses_path, named, || {
                race::race_absorbed_plain_with_ieee(
                    cfg,
                    ont,
                    absorbed_clauses,
                    &engine_threads,
                    suppress_ieee_thresholds,
                )
            });
        }
        return race::race_absorbed_plain_with_ieee(
            cfg,
            ont,
            absorbed_clauses,
            &engine_threads,
            suppress_ieee_thresholds,
        );
    }
    if cfg.tab_race {
        return race::race_cb_vs_tableau(cfg, clauses_path, named, || {
            run_adaptive(cfg, engine_clauses, engine_threads.get())
        });
    }
    run_adaptive(cfg, engine_clauses, engine_threads.get())
}

/// Whether `needle` occurs in `haystack`.
fn contains_bytes(haystack: &[u8], needle: &[u8]) -> bool {
    let Some((&first, rest)) = needle.split_first() else { return true };
    let mut from = 0;
    while let Some(offset) = haystack[from..].iter().position(|&byte| byte == first) {
        let start = from + offset;
        if haystack[start + 1..].starts_with(rest) {
            return true;
        }
        from = start + 1;
    }
    false
}

/// Why [`nominal_cb_clause_input`] made no copy.
enum CbInputError {
    /// A Lean checker rejected a certificate of the copy (or could not give a
    /// verdict outside `KM_LEAN_CHECKERS`). The arm must not answer: fail
    /// closed.
    Rejected(String),
    /// The copy could not be made (I/O, JSON). The frontend's file is exact,
    /// so the arm keeps it.
    Other(OrchestrateError),
}

impl From<OrchestrateError> for CbInputError {
    fn from(error: OrchestrateError) -> Self {
        CbInputError::Other(error)
    }
}

impl From<std::io::Error> for CbInputError {
    fn from(error: std::io::Error) -> Self {
        CbInputError::Other(error.into())
    }
}

impl From<serde_json::Error> for CbInputError {
    fn from(error: serde_json::Error) -> Self {
        CbInputError::Other(error.into())
    }
}

/// The executable of the nominal CB input checker in a `KM_LEAN_CHECKERS`
/// directory.
pub(crate) const NOMINAL_CB_INPUT_CHECKER: &str = "nominal-cb-input-check";

/// Where the nominal CB input certificate goes and which checker reads it:
/// `KM_NOMINAL_CB_INPUT_CERT` (a `.json` file or a directory) and
/// `KM_NOMINAL_CB_INPUT_LEAN_CHECKER`, or, under `KM_LEAN_CHECKERS`, a fresh
/// file in the run directory and `nominal-cb-input-check` from the checker
/// directory. `None` when nothing asks for the certificate.
fn nominal_cb_certificate_plan() -> Option<(std::path::PathBuf, Option<std::path::PathBuf>)> {
    static NONCE: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let explicit_checker = std::env::var_os("KM_NOMINAL_CB_INPUT_LEAN_CHECKER").map(std::path::PathBuf::from);
    let switch_checker = crate::lean_checkers::dir()
        .map(|dir| dir.join(NOMINAL_CB_INPUT_CHECKER))
        .filter(|path| path.is_file());
    let checker = explicit_checker.or(switch_checker);
    let file = match std::env::var_os("KM_NOMINAL_CB_INPUT_CERT") {
        Some(target) => {
            let target = std::path::PathBuf::from(target);
            if target.extension().is_some_and(|ext| ext == "json") {
                target
            } else {
                let n = NONCE.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                target.join(format!("nominal-cb-input-{}-{n}.json", std::process::id()))
            }
        }
        None if checker.is_some() => crate::lean_checkers::fresh_path("nominal_cb_input"),
        None => {
            if crate::lean_checkers::active() {
                crate::lean_checkers::record_cannot_check(
                    "cb",
                    "nominal-cb-input",
                    "no nominal-cb-input-check in the checker directory; the nominal CB input is unchecked",
                );
            }
            return None;
        }
    };
    Some((file, checker))
}

/// Write the nominal CB input certificate and run its checker. Under
/// `KM_LEAN_CHECKERS` a rejection is recorded in the run log, so `km
/// classify` publishes nothing, and `cannot_check` lets the arm answer as it
/// does without the checker. Outside it, anything but acceptance fails the
/// arm.
fn check_nominal_cb_input(
    file: &Path,
    checker: Option<&Path>,
    document: &serde_json::Value,
) -> Result<(), CbInputError> {
    if let Some(parent) = file.parent() {
        std::fs::create_dir_all(parent)?;
    }
    std::fs::write(file, serde_json::to_vec(document)?)?;
    let Some(checker) = checker else { return Ok(()) };
    match crate::lean_checkers::run("cb", checker, "nominal-cb-input", file) {
        crate::lean_checkers::Outcome::Accepted => Ok(()),
        crate::lean_checkers::Outcome::Rejected(detail) => Err(CbInputError::Rejected(format!(
            "the Lean checker rejected the nominal CB input certificate {}: {detail}",
            file.display()
        ))),
        crate::lean_checkers::Outcome::CannotCheck(detail) if !crate::lean_checkers::active() => {
            Err(CbInputError::Rejected(format!(
                "the Lean checker gave no verdict on the nominal CB input certificate {}: {detail}",
                file.display()
            )))
        }
        crate::lean_checkers::Outcome::CannotCheck(_) => Ok(()),
    }
}

/// Clause input of the nominal CB engine with the inert object sorts released
/// (`inert_sorts::release_inert_object_sorts_for_cb`, docs/NOMINALS-CB.md
/// "Inert object sorts in the nominal CB input (2026-10-30)") and the
/// universal definers eliminated (`inert_sorts::eliminate_universal_definers`).
///
/// Only in nominal mode, never for a run that must publish a CB Lean
/// certificate (its typed source must equal the clauses), and never under
/// `KM_CB_KEEP_INERT_SORTS`. `None` when nothing is released or eliminated;
/// the caller then keeps the frontend's file. The copy goes only to workers
/// that read the clauses alone; HT workers keep the frontend's file and its
/// records.
fn nominal_cb_clause_input(
    clauses_path: &Path,
    meta: &frontend_run::Meta,
) -> Result<Option<tmpfile::TempPath>, CbInputError> {
    if std::env::var_os("KM_NOMINALS").is_none()
        || std::env::var_os("KM_CB_LEAN_REQUIRED").is_some()
        || std::env::var_os("KM_CB_KEEP_INERT_SORTS").is_some()
    {
        return Ok(None);
    }
    // Both passes need a fact: the sort marker occurs only where the sort
    // encoding ran, and an eliminable definer needs a body-free fact on an
    // internal definer. A byte scan for either spares the parse of every
    // other nominal clause file (the frontend writes compact JSON).
    let bytes = std::fs::read(clauses_path)?;
    let marker = format!("\"{}\"", crate::frontend::sorts::DATA_SORT);
    if !contains_bytes(&bytes, marker.as_bytes())
        && !contains_bytes(&bytes, br#""body":[],"head":[{"kind":"concept","concept":"Q_"#)
    {
        return Ok(None);
    }
    let mut input: crate::json_io::JInput = serde_json::from_slice(&bytes)?;
    drop(bytes);
    if input.cb_typed_source.is_some() {
        return Ok(None);
    }
    let named: HashSet<&str> = meta.named.iter().map(String::as_str).collect();
    let asserted: HashSet<&str> = meta.asserted_classes.iter().map(String::as_str).collect();
    let queries: Vec<String> = std::env::var("KM_QUERIES")
        .map(|q| q.split(',').map(|name| name.trim().to_string()).collect())
        .unwrap_or_default();
    let is_source = |name: &str| {
        !cb_to_ht::is_internal(name)
            || named.contains(name)
            || meta.iri_map.contains_key(name)
            || asserted.contains(name)
            || queries.iter().any(|query| query == name)
    };
    // Two Lean certificates, both with the reservations of the CB variant
    // (`inert_sorts::reserved_concepts_for_cb`), and both fail closed:
    //
    // * KM_RULES_INERT_CERT / KM_RULES_INERT_LEAN_CHECKER: the rule
    //   checker's release certificate (`WireInertSortRelease`), for the clause
    //   set after the release and before the elimination.
    // * KM_NOMINAL_CB_INPUT_CERT / KM_NOMINAL_CB_INPUT_LEAN_CHECKER, and
    //   `nominal-cb-input-check` under KM_LEAN_CHECKERS: the whole copy, the
    //   release followed by the elimination (`WireNominalCBInput`, theorems
    //   `check_consistent`, `check_unsat`, `check_entails`).
    let release_certificate = std::env::var_os("KM_RULES_INERT_CERT");
    let input_certificate = nominal_cb_certificate_plan();
    let certified = (release_certificate.is_some() || input_certificate.is_some())
        .then(|| (input.clauses.clone(), inert_sorts::reserved_concepts_for_cb(&input, is_source)));
    let released = inert_sorts::release_inert_object_sorts_for_cb(&mut input, is_source);
    if let (Some(path), Some((original, reserved))) = (&release_certificate, &certified) {
        if !released.concepts.is_empty() {
            write_rules_inert_certificate(Path::new(path), original, &input.clauses, &released.concepts, reserved)
                .map_err(|error| CbInputError::Rejected(error.to_string()))?;
        }
    }
    let eliminated = inert_sorts::eliminate_universal_definers(&mut input, is_source);
    if released.concepts.is_empty() && eliminated.concepts.is_empty() {
        return Ok(None);
    }
    // If eliminating universal definers dropped the last clause mentioning a
    // declared class (e.g. `SubClassOf(:A ObjectMinCardinality(0 :r :B))`),
    // the CB worker would not seed that class and the publication coverage
    // guard would decline. Fall back to the exact original frontend clause
    // file (the simplified copy only saves time).
    if !meta.declared.is_empty() && eliminated.clauses > 0 {
        let remaining: HashSet<&str> = input
            .clauses
            .iter()
            .flat_map(|cl| cl.body.iter().chain(&cl.head))
            .filter_map(|atom| match atom {
                crate::json_io::JAtom::Concept { concept, .. } => Some(concept.as_str()),
                _ => None,
            })
            .collect();
        if meta.declared.iter().any(|d| !remaining.contains(d.as_str())) {
            return Ok(None);
        }
    }
    if let (Some((file, checker)), Some((original, reserved))) = (&input_certificate, &certified) {
        let document = inert_sorts::nominal_cb_input_certificate(
            original,
            &input.clauses,
            &released.concepts,
            &eliminated.concepts,
            reserved,
        );
        check_nominal_cb_input(file, checker.as_deref(), &document)?;
    }
    if std::env::var_os("KM_TIMING").is_some() {
        eprintln!(
            "KM_TIMING nominal CB input: released {} inert object sort(s): {} fact(s) unrelativized, {} sort clause(s) removed; eliminated {} universal definer(s): {} clause(s) and {} body atom(s) dropped",
            released.concepts.len(),
            released.facts,
            released.sort_clauses,
            eliminated.concepts.len(),
            eliminated.clauses,
            eliminated.body_atoms,
        );
    }
    let out = tmpfile::TempPath::new(".cb.clauses.json");
    let mut writer = std::io::BufWriter::new(File::create(out.path())?);
    serde_json::to_writer(&mut writer, &input)?;
    writer.flush()?;
    Ok(Some(out))
}

/// `nominal_cb_clause_input`, keeping the frontend's file when the copy
/// cannot be made (the copy only saves time; the frontend's file is exact).
/// A rejected certificate is an error: the arm gives no answer.
fn nominal_cb_clause_input_or_keep(
    clauses_path: &Path,
    meta: &frontend_run::Meta,
) -> Result<Option<tmpfile::TempPath>, OrchestrateError> {
    match nominal_cb_clause_input(clauses_path, meta) {
        Ok(copy) => Ok(copy),
        Err(CbInputError::Rejected(message)) => {
            eprintln!("KM nominal CB input: {message}; the CB arm gives no answer");
            Err(OrchestrateError::Worker {
                bin: NOMINAL_CB_INPUT_CHECKER.into(),
                code: crate::lean_checkers::REJECTED_EXIT,
                stderr: message,
            })
        }
        Err(CbInputError::Other(error)) => {
            if std::env::var_os("KM_TIMING").is_some() {
                eprintln!("KM_TIMING nominal CB input: kept the frontend's clauses ({error})");
            }
            Ok(None)
        }
    }
}

/// Maximum prepared source size (bytes) for which the orchestrator builds a
/// base (non-threshold) CB clause fallback file when `ieee_thresholds` rewrote
/// a small number of IEEE-754 facet intervals (`<= CB_BASE_MAX_INTERVALS`).
/// Keeping this cap at 512 KiB ensures the lazy `ofn` re-parse stays
/// sub-second (a few milliseconds on compact expressive DL ontologies) and
/// never adds a multi-second frontend pass on multi-megabyte ontologies whose
/// CB fallback runs after an HT defer. Pure CB routes already skip threshold
/// rewriting during the first frontend pass regardless of source size.
const CB_BASE_IEEE_MAX_SOURCE_BYTES: u64 = 512 << 10;

/// Shared eligibility gate for building a negation-free base cell-partition CB
/// fallback clause file when the frontend applied monotone IEEE-754 thresholds
/// (`1..=CB_BASE_MAX_INTERVALS`) for an HT/hybrid route.
fn cb_base_ieee_eligible(meta: &frontend_run::Meta) -> bool {
    meta.ieee_thresholds_intervals > 0
        && meta.ieee_thresholds_intervals
            <= crate::frontend::datatypes::ieee_thresholds::CB_BASE_MAX_INTERVALS
        && meta.profile.source.file_bytes <= CB_BASE_IEEE_MAX_SOURCE_BYTES
        && std::env::var_os("KM_NO_IEEE_THRESHOLDS").is_none()
        && std::env::var_os("KM_FORCE_IEEE_THRESHOLDS").is_none()
        && !meta.profile.inert_role_abox_probe_candidate
        && meta.separable_abox_export.is_none()
}

/// When the frontend rewrote `1..=CB_BASE_MAX_INTERVALS` IEEE-754 facet
/// intervals into monotone upper thresholds (`T_a ⊓ ¬T_b`) for an HT/hybrid
/// route, and execution runs the atomic CB mechanism on the main thread, build
/// a temporary clause file using the negation-free base cell-partition encoding.
///
/// Always returns `None` (zero work) when `ieee_thresholds` did not activate,
/// when the interval count exceeds `CB_BASE_MAX_INTERVALS` (where base cell
/// partitioning would explode), or when the user forced or disabled thresholds
/// explicitly. Must be called on the main thread.
fn cb_base_clauses_if_ieee_thresholds(
    ont: &Path,
    meta: &frontend_run::Meta,
) -> Option<tmpfile::TempPath> {
    if !cb_base_ieee_eligible(meta) {
        return None;
    }
    let trusted = is_trusted_rewrite(ont);
    let prepared = input::prepare_for_reasoning(ont).ok()?;
    let trusted = trusted && prepared.path() == ont;
    let source_path = prepared.path();
    let source_bytes = std::fs::metadata(source_path).ok()?.len();
    if source_bytes > CB_BASE_IEEE_MAX_SOURCE_BYTES {
        return None;
    }
    let text = std::fs::read_to_string(source_path).ok()?;
    let result = {
        let _guard = crate::routing::EnvironmentGuard::capture();
        let parse_base = || {
            crate::frontend::datatypes::ieee_thresholds::with_ieee_thresholds_disabled(|| {
                crate::frontend::ofn_to_clauses_for_classifier_pass(&text, false)
            })
        };
        if trusted {
            crate::frontend::with_trusted_rewrite(parse_base)
        } else {
            parse_base()
        }
    }
    .ok()?;
    // Fail closed to the existing threshold clauses if any public symbol or
    // metadata contract differs between passes.
    if result.clauses.is_empty()
        || result.ieee_thresholds_intervals != 0
        || result.iri_map != meta.iri_map
        || result.named != meta.named
        || result.declared != meta.declared
        || result.abox_inconsistent != meta.abox_inconsistent
        || result.asserted_classes != meta.asserted_classes
        || result.uncarried_data_assertions != meta.uncarried_data_assertions
        || result.dropped_source_axioms != meta.dropped_source_axioms
        || result.route_approximations != meta.route_approximations
        || result.one_sorted_data_successors != meta.one_sorted_data_successors
    {
        return None;
    }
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
    let out = tmpfile::TempPath::new(".cb_base.clauses.json");
    let file = File::create(out.path()).ok()?;
    let mut writer = std::io::BufWriter::with_capacity(1 << 20, file);
    crate::json_io::write_jinput_json(&mut writer, &input).ok()?;
    writer.flush().ok()?;
    if std::env::var_os("KM_TIMING").is_some() {
        eprintln!(
            "KM_TIMING CB base IEEE clause fallback built (intervals={}, clauses={})",
            meta.ieee_thresholds_intervals,
            input.clauses.len()
        );
    }
    Some(out)
}

/// Thread-safe, cancellable subprocess variant of
/// [`cb_base_clauses_if_ieee_thresholds`] called lazily ONLY when a CB arm
/// actually starts (after `HT-first` defers or declines), so schedules solved
/// by HT/bridge without starting CB pay zero re-parse overhead and parent
/// process environment variables are never mutated from a worker thread.
fn cb_base_clauses_via_ofn_if_ieee_thresholds(
    cfg: &Config,
    ont: &Path,
    meta: &frontend_run::Meta,
) -> Option<tmpfile::TempPath> {
    if !cb_base_ieee_eligible(meta) {
        return None;
    }
    let trusted = is_trusted_rewrite(ont);
    let prepared = input::prepare_for_reasoning(ont).ok()?;
    let trusted = trusted && prepared.path() == ont;
    let source_path = prepared.path();
    let source_bytes = std::fs::metadata(source_path).ok()?.len();
    if source_bytes > CB_BASE_IEEE_MAX_SOURCE_BYTES {
        return None;
    }
    let clauses = tmpfile::TempPath::new(".cb_base.clauses.json");
    let meta_tmp = tmpfile::TempPath::new(".cb_base.meta.json");
    let (ofn_prog, ofn_pre) = cfg.ofn_cmd();
    let mut command = std::process::Command::new(&ofn_prog);
    command
        .args(&ofn_pre)
        .arg(source_path)
        .arg("--meta")
        .arg(meta_tmp.path())
        .stdin(std::process::Stdio::null())
        .stdout(File::create(clauses.path()).ok()?)
        .stderr(std::process::Stdio::null())
        .env(crate::frontend::CLASSIFIER_EXTENDED_ATOMIC_ABOX_ENV, "1")
        .env("KM_NO_IEEE_THRESHOLDS", "1");
    if trusted {
        command.env(TRUSTED_REWRITE_ENV, source_path);
    } else {
        command.env_remove(TRUSTED_REWRITE_ENV);
    }
    crate::frontend::synthetic::attach_to_command(&mut command);
    let status = engine_run::status_cancellable(&mut command)?;
    if status.code() != Some(0) {
        return None;
    }
    let meta_bytes = std::fs::read(meta_tmp.path()).ok()?;
    let base_meta: frontend_run::Meta = serde_json::from_slice(&meta_bytes).ok()?;
    if std::fs::metadata(clauses.path()).ok()?.len() == 0
        || base_meta.ieee_thresholds_intervals != 0
        || base_meta.iri_map != meta.iri_map
        || base_meta.named != meta.named
        || base_meta.declared != meta.declared
        || base_meta.abox_inconsistent != meta.abox_inconsistent
        || base_meta.asserted_classes != meta.asserted_classes
        || base_meta.uncarried_data_assertions != meta.uncarried_data_assertions
        || base_meta.dropped_source_axioms != meta.dropped_source_axioms
        || base_meta.route_approximations != meta.route_approximations
        || base_meta.one_sorted_data_successors != meta.one_sorted_data_successors
    {
        return None;
    }
    if std::env::var_os("KM_TIMING").is_some() {
        eprintln!(
            "KM_TIMING CB base IEEE clause fallback built lazily (intervals={})",
            meta.ieee_thresholds_intervals
        );
    }
    Some(clauses)
}

/// Run a CB arm on its nominal clause input (`nominal_cb_clause_input`), made
/// when the arm starts and removed when it returns.
fn with_nominal_cb_input<T>(
    clauses_path: &Path,
    meta: &frontend_run::Meta,
    run: &dyn Fn(&Path) -> Result<T, OrchestrateError>,
) -> Result<T, OrchestrateError> {
    let copy = nominal_cb_clause_input_or_keep(clauses_path, meta)?;
    run(copy.as_ref().map_or(clauses_path, |copy| copy.path()))
}

fn run_adaptive(
    cfg: &Config,
    clauses_path: &std::path::Path,
    engine_threads: Option<usize>,
) -> Result<EngineOut, OrchestrateError> {
    let res = engine_run::run_engine_adaptive(cfg, clauses_path, None, engine_threads)?;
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

/// Map an `elc` worker exit code to an `out` (port of the `if proc is not None`
/// block in `owl_classify.classify`): exit 3 → `None` (fall through to CB), exit
/// 4 → resolve the certificate residue, exit 0 → use it, anything else → error.
fn handle_elc_result(
    cfg: &Config,
    res: engine_run::EngineResult,
    clauses_path: &Path,
) -> Result<Option<EngineOut>, OrchestrateError> {
    match res.code {
        3 => Ok(None),
        4 => Ok(Some(resolve_residue(cfg, parse_out(&res)?, clauses_path)?)),
        0 => Ok(Some(parse_out(&res)?)),
        _ => Err(res.worker_error("elc")),
    }
}

/// Execute one EL completion attempt and never resolve a residue with CB. Exit
/// 3 (not EL) and exit 4 (certificate residue) are honest fragment declines for
/// an atomic EL mechanism, not invitations to start another classifier.
fn run_atomic_elc(
    cfg: &Config,
    clauses_path: &Path,
    in_process: bool,
    cached_input: Option<crate::json_io::JInput>,
) -> Result<EngineOut, OrchestrateError> {
    if in_process {
        let input = match cached_input {
            Some(input) => input,
            None => {
                let buf = std::fs::read(clauses_path)?;
                serde_json::from_slice(&buf)?
            }
        };
        // The dictionary-coded result keeps one copy of each interned name
        // and integer row endpoints, exactly like the worker's compact
        // binary handoff; public-output mapping below consumes it through
        // the same `compact_subsumptions` branch. A partial (residue) answer
        // keeps the string map and is refused here as before.
        return match crate::elcomplete::classify_compact(input.clauses) {
            None => Err(OrchestrateError::OutOfFragment(
                "ontology is outside the selected EL completion fragment".into(),
            )),
            Some(res) if !res.unresolved.is_empty() => Err(OrchestrateError::OutOfFragment(
                "EL completeness certificate left an unresolved residue".into(),
            )),
            Some(mut res) => {
                let worker_model_payload = res
                    .exported_model
                    .take()
                    .map(|m| Arc::new(model_export::WorkerModelPayload::El(m)));
                Ok(EngineOut {
                    subsumptions: res.subsumptions,
                    compact_subsumptions: res.compact,
                    inconsistent: res.inconsistent,
                    dropped: 0,
                    unresolved: Vec::new(),
                    pair_form: false,
                    worker_model_path: None,
                    worker_model_payload,
                })
            }
        };
    }
    let (program, prefix) = cfg.elc_cmd();
    let res = engine_run::run_engine_supervised(
        cfg,
        &program,
        &prefix,
        clauses_path,
        None,
        Some(cfg.par_mem_gb),
        None,
        &[("KM_ELC_OUTPUT_BINARY", "1")],
        false,
    )?;
    match res.code {
        0 => {
            let out = parse_out(&res)?;
            if out.unresolved.is_empty() {
                Ok(out)
            } else {
                Err(OrchestrateError::OutOfFragment(
                    "EL completion returned a classification residue".into(),
                ))
            }
        }
        3 => Err(OrchestrateError::OutOfFragment(
            "ontology is outside the selected EL completion fragment".into(),
        )),
        4 => Err(OrchestrateError::OutOfFragment(
            "EL completeness certificate left an unresolved residue".into(),
        )),
        _ => Err(res.worker_error("elc")),
    }
}

/// Execute one CB configuration exactly once. In particular this bypasses the
/// adaptive central-to-legacy retry, the in-process probe, every EL/HT racer,
/// and the absorbed/plain portfolio. Thread count, central/per-function mode,
/// ordering, and frontend transformation are the selected mechanism's explicit
/// settings and are measured as such.
fn run_atomic_cb(cfg: &Config, clauses_path: &Path) -> Result<EngineOut, OrchestrateError> {
    let (program, prefix) = cfg.engine_cmd();
    let threads = cfg.threads.map(|n| n.to_string());
    let res = engine_run::run_engine_supervised(
        cfg,
        &program,
        &prefix,
        clauses_path,
        threads.as_deref(),
        Some(cfg.par_mem_gb),
        if cfg.no_central {
            None
        } else {
            Some(cfg.central_time_cap)
        },
        &[],
        false,
    )?;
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

/// Wall-clock deadline of the innermost speculative native-bridge attempt.
///
/// A speculative attempt (the bridge-first schedule in front of a nominal
/// leaf) is only a scheduling choice: the native bridge is complete-answer-or-defer, and the caller
/// always resumes the unchanged exact route after a decline. Bounding the
/// attempt therefore cannot change any published answer; it only stops an
/// expensive defer (or an expensive success) from consuming the budget the
/// exact route needs. Nested attempts keep the earlier deadline.
static BRIDGE_ATTEMPT_DEADLINE: std::sync::Mutex<Option<std::time::Instant>> =
    std::sync::Mutex::new(None);

/// Restores the enclosing deadline when a speculative attempt returns.
struct BridgeAttemptDeadline {
    previous: Option<std::time::Instant>,
}

impl BridgeAttemptDeadline {
    fn install(budget: std::time::Duration) -> Self {
        let mut slot = BRIDGE_ATTEMPT_DEADLINE.lock().unwrap();
        let previous = *slot;
        let deadline = std::time::Instant::now() + budget;
        *slot = Some(previous.map_or(deadline, |earlier| earlier.min(deadline)));
        BridgeAttemptDeadline { previous }
    }
}

impl Drop for BridgeAttemptDeadline {
    fn drop(&mut self) {
        *BRIDGE_ATTEMPT_DEADLINE.lock().unwrap() = self.previous;
    }
}

fn bridge_attempt_deadline() -> Option<std::time::Instant> {
    *BRIDGE_ATTEMPT_DEADLINE.lock().unwrap()
}

/// Default wall-clock bound of the bridge-first attempt before a nominal leaf.
const BRIDGE_FIRST_BUDGET_S: u64 = 8;

/// Default wall-clock bound of the data-free subset inconsistency attempt of
/// the ABox quotient path.
const DATA_FREE_SUBSET_BUDGET_S: u64 = 20;

/// Default wall-clock bound of the second bridge-first attempt that carries
/// data-property assertions as `DataHasValue` class assertions. It runs only
/// after the historical attempt declined, so a decline here adds at most this
/// bound to the unchanged schedule; the measured answers arrive within 12 s.
const DATA_ASSERTION_BRIDGE_BUDGET_S: u64 = 12;

/// Budget (seconds) of a speculative attempt, overridable for measurement.
/// `0` disables the bound and restores the unbounded historical schedule.
fn speculative_bridge_budget(key: &str, default_s: u64) -> Option<std::time::Duration> {
    let seconds = std::env::var(key)
        .ok()
        .and_then(|value| value.parse::<u64>().ok())
        .unwrap_or(default_s);
    (seconds > 0).then(|| std::time::Duration::from_secs(seconds))
}

/// Run the selected native bridge in an isolated worker bounded by the
/// enclosing speculative-attempt deadline. The worker, its converted input,
/// and its complete-answer-or-defer read-off are the established
/// `KM_NO_INPROC_HT` bridge path; only the wall-clock bound is new. A
/// timeout, refusal, or defer is an honest decline (no partial output can
/// escape), so the caller's exact fallback stays authoritative.
fn run_budgeted_bridge_attempt(
    cfg: &Config,
    clauses_path: &Path,
    named: &HashSet<String>,
    cached_input: &mut Option<crate::json_io::JInput>,
) -> Result<Option<EngineOut>, OrchestrateError> {
    let deadline = bridge_attempt_deadline().unwrap_or_else(std::time::Instant::now);
    if deadline <= std::time::Instant::now() {
        return Err(OrchestrateError::OutOfFragment(
            "speculative native bridge attempt exhausted its budget".into(),
        ));
    }
    match race::run_ht_only_until_with_input(
        cfg,
        clauses_path,
        named,
        deadline,
        cached_input.take(),
    )? {
        Some(out) => Ok(Some(out)),
        None => Err(OrchestrateError::OutOfFragment(
            "speculative native bridge attempt deferred or exceeded its budget".into(),
        )),
    }
}

fn reference_force_enabled() -> bool {
    std::env::var("KM_REFERENCE_FORCE").as_deref() == Ok("1")
}

/// Whether the automatic schedule runs the bounded bridge-first attempts on
/// `route` (see `classify_with_evidence_inner`). Those attempts carry
/// data-property assertions themselves and re-run the full frontend when
/// they decline, so only then may the frontend skip its `DataHasValue`
/// conversion pass. A forced route never runs them: skipping the conversion
/// there leaves the assertions uncarried and the route declines.
pub(crate) fn bounded_bridge_first_scheduled(
    automatic_requested: bool,
    route: crate::routing::Route,
    profile: &crate::frontend::profile::OntologyProfile,
) -> bool {
    automatic_requested
        && !reference_force_enabled()
        && !profile.atomic_class_abox_candidate
        && crate::routing::bounded_bridge_first_candidate(route, profile)
}

/// Dispatch an isolated top-level mechanism. `None` means the explicitly
/// requested historical portfolio; every other variant returns one worker's
/// answer or an honest out-of-fragment/error result, never a fallback answer.
fn run_atomic_mechanism(
    cfg: &Config,
    ont: &Path,
    clauses_path: &Path,
    elc_input_path: &Path,
    named: &HashSet<String>,
    selected_route: crate::routing::Route,
    meta: &frontend_run::Meta,
    cached_input: &mut Option<crate::json_io::JInput>,
) -> Result<Option<EngineOut>, OrchestrateError> {
    if !matches!(&cfg.mechanism, Mechanism::Portfolio) && reference_force_enabled() {
        return Err(OrchestrateError::OutOfFragment(
            "KM_REFERENCE_FORCE=1".into(),
        ));
    }
    let profile = &meta.profile;
    match &cfg.mechanism {
        Mechanism::Portfolio => Ok(None),
        Mechanism::Elc => {
            let in_process = use_atomic_inproc_elc(selected_route, profile)
                && std::env::var_os("KM_NO_INPROC_ELC").is_none()
                && (cached_input.is_some() || elc_input_path == clauses_path);
            run_atomic_elc(
                cfg,
                if in_process {
                    clauses_path
                } else {
                    elc_input_path
                },
                in_process,
                cached_input.take(),
            )
            .map(Some)
        }
        Mechanism::Cb => {
            drop(cached_input.take());
            let base_ieee = cb_base_clauses_if_ieee_thresholds(ont, meta);
            let cb_source = base_ieee.as_ref().map_or(clauses_path, |copy| copy.path());
            // The nominal CB input copy (`nominal_cb_clause_input`): the
            // atomic CB worker reads only the clauses.
            with_nominal_cb_input(cb_source, meta, &|path| run_atomic_cb(cfg, path)).map(Some)
        }
        // Bridge-only worker inside a bounded speculative attempt. Identify it
        // by its bridge-only specialist selection rather than by the route
        // label, which recursive attempts may freeze as `manual`.
        Mechanism::Ht
            if bridge_attempt_deadline().is_some()
                && std::env::var("KM_HT_ONLY").as_deref() == Ok("bridge") =>
        {
            run_budgeted_bridge_attempt(cfg, clauses_path, named, cached_input)
        }
        Mechanism::Ht => {
            let is_manual_bridge = selected_route == crate::routing::Route::Manual
                && std::env::var("KM_HT_ONLY").as_deref() == Ok("bridge");
            if (matches!(
                selected_route,
                crate::routing::Route::HtShoq
                    | crate::routing::Route::HtGeneral
                    | crate::routing::Route::HtBridge
            ) || is_manual_bridge)
                && std::env::var_os("KM_NO_INPROC_HT").is_none()
                && cached_input.is_some()
            {
                let input = cached_input
                    .take()
                    .ok_or_else(|| OrchestrateError::Worker {
                        bin: "frontend".into(),
                        code: 0,
                        stderr: "in-process HT route lost its typed frontend input".into(),
                    })?;
                if selected_route == crate::routing::Route::HtShoq {
                    race::run_ht_shoq_in_process(cfg, input, named).map(Some)
                } else if selected_route == crate::routing::Route::HtBridge || is_manual_bridge {
                    race::run_ht_bridge_in_process(input, named).map(Some)
                } else {
                    race::run_ht_general_in_process(input, named).map(Some)
                }
            } else {
                drop(cached_input.take());
                race::run_ht_only(cfg, clauses_path, named).map(Some)
            }
        }
        Mechanism::Tableau => {
            drop(cached_input.take());
            race::run_tableau_only(cfg, clauses_path, named).map(Some)
        }
        Mechanism::Unknown(name) => Err(OrchestrateError::OutOfFragment(format!(
            "unknown KM_MECHANISM {name:?}"
        ))),
    }
}

/// Upper size bound (bytes of the source ontology) for the in-process elc
/// fast path. Trivial ORE onts are a few hundred KB; the bound stays well
/// below the giants (whose elc peak must remain in an isolated subprocess).
const INPROC_ELC_MAX: u64 = 4 << 20;

#[inline]
fn use_atomic_inproc_elc(
    selected_route: crate::routing::Route,
    profile: &crate::frontend::profile::OntologyProfile,
) -> bool {
    if !matches!(
        selected_route,
        crate::routing::Route::Elc | crate::routing::Route::CertifiedElProduction
    ) || profile.source.logical_axioms == 0
    {
        return false;
    }
    let structured = profile.source.distinct_classes.saturating_mul(10)
        < profile.source.logical_axioms.saturating_mul(9);
    // Small role-free class hierarchies with only named intersections cannot
    // create EL completion edges. Their completion state is bounded by the
    // same class/NF2 graph that the worker would build, so keeping the
    // historical subprocess boundary only adds clause serialization,
    // fork/exec, and taxonomy reparsing. Retain that boundary for larger
    // hierarchies, where allocator high-water during public-output mapping was
    // measurable. Unused property declarations, including class/property
    // punning, create no completion edges and do not change this bound.
    let flat_small = profile.source.file_bytes < INPROC_ELC_MAX
        && profile.source.abox_axioms == 0
        && profile.source.rbox_axioms == 0
        && profile.source.unions == 0
        && profile.source.complements == 0
        && profile.source.existentials == 0
        && profile.source.universals == 0
        && profile.source.min_cardinalities == 0
        && profile.source.max_cardinalities == 0
        && profile.source.exact_cardinalities == 0
        && profile.source.nominals == 0
        && profile.source.has_values == 0
        && profile.source.has_self == 0
        && profile.source.datatype_constructors == 0;
    structured || flat_small
}

/// Opt-in to the profile-tuned context-parallel schedule of the bare EL route
/// (off by default, so published bare-EL answers come from the proved serial
/// loop).
const ELC_PAR_AUTO_ENV: &str = "KM_ELC_PAR_AUTO";

/// Context-parallel EL saturation for one classification, or `None` to keep the
/// serial engine.
///
/// The completion reaches the same least fixpoint and writes byte-identical
/// output at every worker count, so this is a schedule and never an answer.
/// Three rules keep it inside its measured basis:
///
/// * An explicit `KM_ELC_PAR_CTX` is the caller's A/B arm and always wins. It
///   is captured before route selection clears the route keys, so a requested
///   worker count (including `0`, the serial baseline) survives on every route.
/// * Without a request the serial loop runs: it is the machine-checked one
///   (`elcore::core_saturate`, docs/EL-RUST-REFINEMENT.md), and on the panel
///   the automatic schedule was tuned on it is no slower within the 120 s
///   limit (docs/EL-RUST-REFINEMENT.md section 8). [`ELC_PAR_AUTO_ENV`]`=1`
///   (`auto_opt_in`) restores the profile-tuned schedule below.
/// * Under that opt-in, only the bare EL route is scheduled. The certified
///   routes construct a repair fork in derivation order, and the EL worker
///   itself declines the parallel engine under any certificate, `KM_ELC_FIFO`
///   or `KM_ELC_PAR_NF4`; arming them here would be inert at best.
/// * The worker count comes from the source profile alone, through
///   [`crate::routing::elc_context_parallel_workers`].
fn elc_context_parallel_setting(
    selected_route: crate::routing::Route,
    profile: &crate::frontend::profile::OntologyProfile,
    request: Option<&std::ffi::OsStr>,
    auto_opt_in: bool,
    available: usize,
) -> Option<std::ffi::OsString> {
    if let Some(request) = request {
        return Some(request.to_os_string());
    }
    if !auto_opt_in || selected_route != crate::routing::Route::Elc {
        return None;
    }
    crate::routing::elc_context_parallel_workers(profile, available).map(std::ffi::OsString::from)
}

/// ELC sees normalized TBox clauses, not arbitrary singleton/ABox identity
/// metadata.  An ABox may authorize ELC publication only after one of the
/// frontend's positive-ABox separation certificates has proved that this view
/// is complete.  In particular, `A ≡ {a}, A(b), a != b` must reach the exact
/// nominal route rather than publishing the satisfiable TBox projection.
fn elc_source_publication_safe(profile: &crate::frontend::profile::OntologyProfile) -> bool {
    profile.source.abox_axioms == 0
        || profile.positive_el_abox_materializable
        || profile.positive_abox_tbox_separable
        || profile.atomic_class_abox_candidate
}

#[inline]
fn use_elc_portfolio(elc: bool, elc_portfolio: bool, is_giant: bool, tab_race: bool) -> bool {
    elc && elc_portfolio && !is_giant && !tab_race
}

/// In-process elc for small EL-safe ontologies (`KM_NO_INPROC_ELC` to opt out).
///
/// Calls `elcomplete::classify` directly — no `fork`/`exec` of the elc worker
/// and no clause-JSON stdout round-trip. Byte-identical to the worker path:
/// the worker builds `ElcOutput { subsumptions, inconsistent, unresolved }`
/// and serialises it; `parse_out` deserialises the same fields into
/// `EngineOut`. Here the same `ElResult` fields populate `EngineOut` directly
/// (the `subsumptions` BTreeMap serialises identically either way).
///
/// The exit-code contract is preserved 1:1: `classify` → `None` is the
/// worker's exit 3 (not EL ⇒ caller falls through to the portfolio/CB path);
/// a non-empty `unresolved` is exit 4 (certificate residue, resolved by the
/// same `resolve_residue`); an empty residue is exit 0 (use it).
///
/// This is the trusted bare-elc answer (identical to the non-portfolio
/// `el_rbox_safe` branch), so returning it and SKIPPING the concurrent
/// portfolio race is sound+complete for exactly the onts elc fully certifies
/// — while removing the per-ont worker forks that dominate the wall on the
/// trivial band (where km already uses less memory than Konclude but ties or
/// narrowly loses on time because of the fork/thread-startup contention).
/// In-process CB engine fast path for small NON-EL ontologies
/// (`KM_NO_INPROC_ENGINE` to opt out). Runs `Reasoner::{new,saturate,
/// subsumptions}` directly on a worker thread, skipping the fork/exec of the
/// engine worker and the clause-JSON stdin round-trip — the same
/// fork-elimination the in-process elc gave the EL band, extended to the
/// small non-EL near-tie band (km already lighter than Konclude there, tying
/// or narrowly losing on wall because of the worker-fork/thread-startup
/// contention).
///
/// Sound+complete + no-blowup gates (checked in the body): NO DL-safe rules
/// (rule onts need the KM_HT_RULES route, where plain CB over the clauses
/// alone would miss the rule-induced (in)consistency) AND no INTERNAL DEFINER
/// DISJUNCTION (`Reasoner::has_internal_definer_disjunction` — the signature
/// of the CB memory-blowup family, ore_ont_9635: 45 GB). The definer gate is
/// what makes the budgeted-detach safe: only non-blowup onts saturate here,
/// so a worker still running when the budget trips holds BOUNDED memory and
/// detaching it cannot OOM the forked fallthrough (the failure mode of the
/// first version, which regressed 9635/12698). The CB engine is otherwise the
/// trusted sound+complete path (complete since 2026-06-13; the HT/portfolio
/// arms are speed fallbacks, preferred-CB-when-it-finishes), and onts that
/// decline or overrun take that forked adaptive/HT path unchanged (keeping HT
/// recovery for e.g. 5303). A completed in-process run is byte-identical to
/// the forked engine worker, minus the fork/stdin overhead.
fn try_inproc_engine(
    clauses_path: &Path,
    budget: std::time::Duration,
    ht_first_probe: Option<&dyn Fn() -> Option<race::HtFirstProbe>>,
    cb_only_ok: bool,
) -> Result<Option<EngineOut>, OrchestrateError> {
    use crate::json_io::JInput;
    let recent = frontend_run::take_recent_input(clauses_path);
    let from_frontend = recent.is_some();
    let input: JInput = match recent {
        Some(input) => input,
        None => {
            let buf = std::fs::read(clauses_path)?;
            // The raw JSON bytes are dead once parsed; they are freed here
            // instead of being held across the in-process saturation below.
            serde_json::from_slice(&buf)?
        }
    };
    // An input this function declines goes back for the worker conversion.
    let decline = |input: JInput| {
        if from_frontend {
            frontend_run::restore_recent_input(clauses_path, input);
        }
        Ok(None)
    };
    if !input.rules.is_empty() {
        return decline(input); // rule ontologies need the HT-rules route
    }
    // The engine thread's own decline test (`has_internal_definer_disjunction`),
    // read off the clauses as they arrive: such an input is declined here,
    // before the reasoner is built for nothing. The thread keeps its test for
    // the clause forms the reasoner derives itself.
    let internal_disjunction = input.clauses.iter().any(|clause| {
        let mut concepts = 0usize;
        let mut internal = false;
        for atom in &clause.head {
            if let crate::json_io::JAtom::Concept { concept, .. } = atom {
                concepts += 1;
                internal |= crate::calc::is_internal_concept(concept);
            }
        }
        concepts >= 2 && internal
    });
    if internal_disjunction && std::env::var_os("KM_INPROC_NO_EARLY_DECLINE").is_none() {
        return decline(input);
    }
    let export_active = std::env::var_os("KM_EXPORT_MODEL_ACTIVE").is_some();
    // Worker sends `None` (decline) fast if the clause set carries an INTERNAL
    // DEFINER DISJUNCTION — the signature of the CB memory-blowup family
    // (ore_ont_9635: 45 GB). Only NON-blowup onts saturate here, so a worker
    // still running when the budget trips holds BOUNDED memory: detaching it
    // and falling through to the forked path cannot OOM (the failure mode of
    // the first budgeted-detach version, which regressed 9635/12698). Onts
    // that decline OR overrun take the forked adaptive/HT path unchanged
    // (keeping HT recovery for e.g. 5303). A completed run is byte-identical
    // to the forked engine worker, minus the fork/stdin overhead.
    let (tx, rx) = std::sync::mpsc::channel();
    let cancel = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
    let worker_cancel = cancel.clone();
    // Set once the in-process engine is past its early decline and starts to
    // saturate: only then is a worker beside it worth starting.
    let saturating = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
    let worker_saturating = saturating.clone();
    let parent_synth = crate::frontend::synthetic::current();
    std::thread::Builder::new()
        .name("inproc-cb".into())
        .stack_size(256 << 20)
        .spawn(move || {
            let _synth = crate::frontend::synthetic::enter_exact(parent_synth);
            use crate::reasoner::Reasoner;
            let t0 = std::time::Instant::now();
            crate::engine::set_thread_cancel_flag(worker_cancel.clone());
            let mut r = Reasoner::new(&input.clauses);
            r.enable_anytime_snapshots(&input);
            // The String-owning `JClause` block is fully interned into the
            // Reasoner; free it before saturation rather than holding it (it
            // is several times the raw JSON size) across the peak.
            let export_input = if export_active {
                Some(input)
            } else {
                drop(input);
                None
            };
            if r.has_internal_definer_disjunction() {
                let _ = tx.send(None); // blow-up-prone ⇒ decline, use forked path
                return;
            }
            worker_saturating.store(true, std::sync::atomic::Ordering::Release);
            r.saturate();
            if worker_cancel.load(std::sync::atomic::Ordering::Relaxed) {
                // The supervisor stopped waiting; skip output assembly.
                return;
            }
            let classify_secs = t0.elapsed().as_secs_f64();
            let mut out = inproc_engine_out(&mut r);
            if let (Some(ref mut out), Some(ref input)) = (&mut out, &export_input) {
                let budget_secs = std::env::var("KM_EXPORT_MODEL_BUDGET_S")
                    .ok()
                    .and_then(|s| s.parse::<f64>().ok())
                    .unwrap_or(classify_secs + 2.0);
                let deadline = std::time::Instant::now()
                    + std::time::Duration::from_secs_f64(budget_secs.max(0.1));
                let model_res = r.export_cb_model(input, Some(deadline));
                out.worker_model_payload =
                    Some(Arc::new(model_export::WorkerModelPayload::Cb(model_res)));
            }
            // Contexts, arenas, and indexes are dead once the answer is out.
            drop(r);
            let _ = tx.send(out);
        })
        .map_err(|e| OrchestrateError::Spawn {
            bin: "inproc-cb".into(),
            source: e,
        })?;
    let timing = std::env::var_os("KM_TIMING").is_some();
    let started = std::time::Instant::now();
    let deadline = started + budget;
    // After a short head start, run the race's HT-first worker beside the
    // in-process engine (see `race::HtFirstProbe`). The race accepts that
    // worker's answer at once whenever the in-process engine overruns, so
    // holding a millisecond bridge answer behind the full budget only adds
    // the budget to the wall. KM_INPROC_HT_PROBE_S sets the head start; a
    // negative value disables the probe.
    let probe_after = std::env::var("KM_INPROC_HT_PROBE_S")
        .ok()
        .and_then(|s| s.parse::<f64>().ok())
        .unwrap_or(0.25);
    // The worker starts at once (KM_INPROC_HT_SPAWN_S, at most the head
    // start) and the two engines run side by side until the head start is
    // over; only then is the in-process engine stopped. Both are complete,
    // so the first answer is taken.
    let spawn_after = std::env::var("KM_INPROC_HT_SPAWN_S")
        .ok()
        .and_then(|s| s.parse::<f64>().ok())
        .unwrap_or(0.0)
        .clamp(0.0, probe_after.max(0.0));
    let yield_at = std::time::Duration::from_secs_f64(probe_after.max(0.0)).min(budget);
    let first_wait = if ht_first_probe.is_some() && probe_after >= 0.0 {
        std::time::Duration::from_secs_f64(spawn_after).min(budget)
    } else {
        budget
    };
    let stop_inproc = |why: &str| {
        // Stop the abandoned saturation so it no longer competes with the
        // fallback for CPU. KM_INPROC_NO_CANCEL keeps the old detached
        // behaviour for A/B.
        if std::env::var_os("KM_INPROC_NO_CANCEL").is_none() {
            cancel.store(true, std::sync::atomic::Ordering::Relaxed);
        }
        if timing {
            eprintln!("KM_TIMING in-process engine {why}; cancelled");
        }
    };
    use std::sync::mpsc::RecvTimeoutError;
    loop {
        // Until the worker's start time, and past it until the engine has
        // either declined or begun to saturate.
        let elapsed = started.elapsed();
        let wait = if elapsed < first_wait {
            first_wait - elapsed
        } else if first_wait < budget
            && elapsed < yield_at
            && std::env::var_os("KM_INPROC_NO_EARLY_DECLINE").is_some()
            && !saturating.load(std::sync::atomic::Ordering::Acquire)
        {
            std::time::Duration::from_micros(200)
        } else {
            break;
        };
        match rx.recv_timeout(wait) {
            Ok(out) => return Ok(out), // answer, or declined (definer disjunction / incomplete closure)
            Err(RecvTimeoutError::Disconnected) => return Ok(None),
            Err(RecvTimeoutError::Timeout) => {}
        }
    }
    let mut probe = if first_wait < budget {
        ht_first_probe.and_then(|spawn| spawn())
    } else {
        None
    };
    if probe.is_some() {
        if timing {
            eprintln!(
                "KM_TIMING in-process engine: HT-first probe started @ {:.2}s",
                started.elapsed().as_secs_f64()
            );
        }
    } else if !cb_only_ok {
        // No worker for this input: the in-process engine keeps the rest of
        // its head start, as before.
        if first_wait < budget {
            match rx.recv_timeout(yield_at.saturating_sub(started.elapsed())) {
                Ok(out) => return Ok(out),
                Err(RecvTimeoutError::Disconnected) => return Ok(None),
                Err(RecvTimeoutError::Timeout) => {}
            }
        }
        stop_inproc("no HT-first probe on large/nominal route");
        return Ok(None);
    }
    let mut yielded = false;
    let export_ext_deadline = deadline + budget + std::time::Duration::from_secs(3);
    loop {
        let now = std::time::Instant::now();
        if !yielded && probe.is_some() && now >= started + yield_at {
            yielded = true;
            stop_inproc("yielded to HT-first probe");
        }
        let active_deadline =
            if export_active && probe.as_ref().is_some_and(|p| p.bridge_answered()) {
                export_ext_deadline
            } else {
                deadline
            };
        if now >= active_deadline {
            drop(probe);
            stop_inproc(&format!("overran its {:.1}s budget", budget.as_secs_f64()));
            return Ok(None);
        }
        let wait = if probe.is_some() {
            std::time::Duration::from_millis(2).min(active_deadline - now)
        } else {
            active_deadline - now
        };
        match rx.recv_timeout(wait) {
            Ok(out) => return Ok(out), // the probe (if any) is killed on drop
            Err(RecvTimeoutError::Disconnected) => {
                if probe.is_none() {
                    return Ok(None);
                }
                std::thread::sleep(wait);
            }
            Err(RecvTimeoutError::Timeout) => {}
        }
        if let Some(p) = probe.as_mut() {
            match p.poll() {
                race::HtFirstProbeState::Running => {}
                race::HtFirstProbeState::NoAnswer => {
                    if timing {
                        eprintln!(
                            "KM_TIMING in-process engine: HT-first probe gave no accepted answer @ {:.2}s",
                            started.elapsed().as_secs_f64()
                        );
                    }
                    probe = None;
                    if !yielded {
                        // As when the worker started after the head start:
                        // without its answer the general path takes over.
                        stop_inproc("HT-first probe ended without an answer");
                        return Ok(None);
                    }
                }
                race::HtFirstProbeState::Accepted(out) => {
                    stop_inproc(&format!(
                        "superseded by the HT-first answer @ {:.2}s",
                        started.elapsed().as_secs_f64()
                    ));
                    return Ok(Some(out));
                }
            }
        }
    }
}

/// The in-process CB publish gate. A saturated reasoner's output may be
/// published only when no resource backstop fired: `incomplete()` means the
/// accumulated closure is sound but PARTIAL, and the forked engine worker
/// declines exactly that state with exit 4 (`cli.rs`). The in-process fast
/// path must hold the same line — decline (fall through to the forked path)
/// rather than publish a silently incomplete taxonomy as a complete one.
/// A published result carries the reasoner's real `dropped_unsupported()`
/// count, keeping it byte-identical to the forked worker's output.
fn inproc_engine_out(r: &mut crate::reasoner::Reasoner) -> Option<EngineOut> {
    if r.incomplete() {
        return None;
    }
    Some(EngineOut {
        subsumptions: r
            .take_subsumptions()
            .into_iter()
            .map(|(k, v)| (k, v.into_iter().collect::<Vec<_>>()))
            .collect(),
        compact_subsumptions: None,
        inconsistent: r.inconsistent(),
        dropped: r.dropped_unsupported(),
        unresolved: Vec::new(),
        pair_form: false,
        worker_model_path: None,
        worker_model_payload: None,
    })
}

fn try_inproc_elc(
    cfg: &Config,
    clauses_path: &Path,
    cached_input: Option<crate::json_io::JInput>,
) -> Result<Option<EngineOut>, OrchestrateError> {
    let input = match cached_input {
        Some(input) => input,
        None => {
            let buf = std::fs::read(clauses_path)?;
            serde_json::from_slice(&buf)?
        }
    };
    match crate::elcomplete::classify(input.clauses) {
        None => Ok(None), // not EL ⇒ exit-3 equivalent, fall through
        Some(mut res) => {
            let worker_model_payload = res
                .exported_model
                .take()
                .map(|m| Arc::new(model_export::WorkerModelPayload::El(m)));
            let out = EngineOut {
                subsumptions: res.subsumptions,
                compact_subsumptions: None,
                inconsistent: res.inconsistent,
                dropped: 0,
                unresolved: res.unresolved,
                pair_form: false,
                worker_model_path: None,
                worker_model_payload,
            };
            if out.unresolved.is_empty() {
                Ok(Some(out))
            } else {
                Ok(Some(resolve_residue(cfg, out, clauses_path)?))
            }
        }
    }
}

// ---------------------------------------------------------------------------
// the conductor
// ---------------------------------------------------------------------------
/// Classify `ont` returning exact absolute IRIs together with the validated
/// `--iris source` inverse abbreviation table.
pub fn classify_with_abbrev(
    initial_cfg: &Config,
    ont: &Path,
) -> Result<(Classification, output_names::SourceAbbrev), OrchestrateError> {
    let (mut abbrev, prepared) = validate_user_input_and_prepare(ont)?;
    let _conv_guard = prepared.converted_path().map(|p| {
        PreparedConversionGuard::register(p, prepared.dropped_annotations(), prepared.source_format())
    });
    let _trusted_strict = (!crate::frontend::lenient::enabled())
        .then(|| prepared.converted_path().map(TrustedRewrite::register))
        .flatten();
    let effective_ont = prepared.path();
    let evidence =
        classify_with_evidence_and_retries(initial_cfg, effective_ont, false, Some(&mut abbrev))?;
    Ok((evidence.classification, abbrev))
}

/// Shared classification retry ladder used by `classify_with_abbrev`,
/// `classify_json_with_abbrev`, and `explain`:
/// 1. Run `classify_with_evidence_mode`.
/// 2. In lenient full-repair mode, if an optional step-6b rewrite caused
///    `OutOfFragment`, retry with `KM_LENIENT_SKIP_OPT_REWRITES=1` so every
///    strict-valid ontology takes the exact strict path and succeeds with the
///    same answer.
/// 3. If rules with SWRL built-in / data-property atoms were refused by every
///    route, retry once with `DROP_BUILTIN_RULES_ENV`.
pub(crate) fn classify_with_evidence_and_retries(
    initial_cfg: &Config,
    ont: &Path,
    retain_grouped_output: bool,
    abbrev: Option<&mut output_names::SourceAbbrev>,
) -> Result<ClassificationEvidence, OrchestrateError> {
    classify_with_evidence_and_retries_detailed(initial_cfg, ont, retain_grouped_output, abbrev)
        .map(|(evidence, _)| evidence)
}

/// Same retry ladder as [`classify_with_evidence_and_retries`], also returning
/// whether the second-attempt built-in rule drop (`DROP_BUILTIN_RULES_ENV`) was
/// needed to succeed.
pub(crate) fn classify_with_evidence_and_retries_detailed(
    initial_cfg: &Config,
    ont: &Path,
    retain_grouped_output: bool,
    mut abbrev: Option<&mut output_names::SourceAbbrev>,
) -> Result<(ClassificationEvidence, bool), OrchestrateError> {
    let _opt_scope = crate::frontend::lenient::OptRewriteScope::enter();
    let first = classify_with_evidence_mode(initial_cfg, ont, retain_grouped_output);
    let err = match first {
        Ok(evidence) => return Ok((evidence, false)),
        Err(error) => error,
    };
    if is_trusted_rewrite(ont) {
        return Err(err);
    }
    let err = if retry_without_lenient_opt_rewrites(&err) {
        let _skip_opt = LenientOptRewritesSkipped::set();
        if let Some(slot) = abbrev.as_deref_mut() {
            *slot = validate_user_input(ont)?;
        }
        match classify_with_evidence_mode(initial_cfg, ont, retain_grouped_output) {
            Ok(evidence) => return Ok((evidence, false)),
            Err(retry_err) => retry_err,
        }
    } else {
        err
    };
    if retry_without_builtin_rules(&err, ont) {
        let _flag = BuiltinRulesDropped::set();
        if let Some(slot) = abbrev.as_deref_mut() {
            *slot = validate_user_input(ont)?;
        }
        return classify_with_evidence_mode(initial_cfg, ont, retain_grouped_output)
            .map(|evidence| (evidence, true));
    }
    Err(err)
}

fn retry_without_lenient_opt_rewrites(error: &OrchestrateError) -> bool {
    crate::frontend::conformance::tolerate::full_repair()
        && crate::frontend::lenient::enabled()
        && crate::frontend::lenient::opt_rewrites_applied_in_scope()
        && matches!(error, OrchestrateError::OutOfFragment(_))
        && std::env::var_os(crate::frontend::lenient::SKIP_OPT_REWRITES_ENV).is_none()
}

pub fn classify(initial_cfg: &Config, ont: &Path) -> Result<Classification, OrchestrateError> {
    let (mut classification, abbrev) = classify_with_abbrev(initial_cfg, ont)?;
    if !classification_check::enabled() && !finite_cover_check::enabled() {
        abbrev.classification(&mut classification);
    }
    Ok(classification)
}

/// Returns `true` iff `text` is an OWL 2 functional-syntax ontology containing
/// a top-level `DLSafeRule` whose `Body` or `Head` contains a `BuiltInAtom`
/// or `DataPropertyAtom` (ignoring annotations, comments, string literals, and
/// IRIs).
fn has_builtin_or_data_rule_atom(text: &str) -> bool {
    if !text.contains("DLSafeRule")
        || (!text.contains("BuiltInAtom") && !text.contains("DataPropertyAtom"))
    {
        return false;
    }
    use crate::frontend::sexpr::{Node, Parser};
    let mut parser = Parser::new(text.trim_start_matches('\u{feff}'));
    while parser.peek() == Some("Prefix") {
        if parser.parse().is_err() {
            return false;
        }
    }
    if parser.next_tok() != Some("Ontology") || parser.next_tok() != Some("(") {
        return false;
    }
    while let Some(tok) = parser.peek() {
        if tok == ")" {
            break;
        }
        let Ok(node) = parser.parse() else {
            return false;
        };
        if let Node::List("DLSafeRule", args) = &node {
            if args.iter().any(|part| {
                matches!(
                    part,
                    Node::List("Body" | "Head", atoms)
                        if atoms.iter().any(|atom| matches!(
                            atom,
                            Node::List("BuiltInAtom" | "DataPropertyAtom", _)
                        ))
                )
            }) {
                return true;
            }
        }
    }
    false
}

/// Tolerant mode: the rules of `ont` were refused by every route and some of
/// them have SWRL built-in or data-property atoms. The caller then classifies
/// once more with those rules left out (a warning and a note in the answer say
/// so).
fn retry_without_builtin_rules(error: &OrchestrateError, ont: &Path) -> bool {
    let env = crate::frontend::conformance::tolerate::DROP_BUILTIN_RULES_ENV;
    if !(crate::frontend::conformance::tolerate::full_repair()
        && matches!(error, OrchestrateError::OutOfFragment(reason) if reason.contains("rule"))
        && crate::frontend::lenient::enabled()
        && std::env::var_os(env).is_none())
    {
        return false;
    }
    if std::fs::read_to_string(ont).is_ok_and(|text| has_builtin_or_data_rule_atom(&text)) {
        return true;
    }
    // Non-OFN syntaxes (RDF/XML, Turtle, OWL/XML) use XML/RDF SWRL tags rather
    // than functional-syntax atom names; inspect the prepared OFN conversion.
    input::prepare(ont).is_ok_and(|prepared| {
        std::fs::read_to_string(prepared.path())
            .is_ok_and(|text| has_builtin_or_data_rule_atom(&text))
    })
}

/// Ask for the full repair of tolerant mode: undeclared names are declared,
/// and rules with built-in atoms that no route processes are left out on a
/// second attempt. The `classify` and `explain` commands ask for it; sessions
/// and the incremental protocol do not, so a revision with an undeclared name
/// or such a rule is refused there as before. Worker processes inherit it.
pub fn request_full_repair() {
    std::env::set_var(crate::frontend::conformance::tolerate::FULL_REPAIR_ENV, "1");
}

/// Ask tolerant mode to inject missing `Declaration(...)` axioms (which
/// exclude no model) without enabling the class-taxonomy-only step-6b
/// rewrites (`idle_data_properties`, `closed_enumerations`, `free_datatypes`,
/// `drop_top_object_property_tautologies`). Used by extended `classify` modes
/// (`--realize`, `--properties`, `--top`, `--data-properties`, `--values`,
/// `--different`).
pub fn request_missing_declarations() {
    std::env::set_var(
        crate::frontend::conformance::tolerate::DECLARE_MISSING_ENV,
        "1",
    );
}

/// Sets the flag for skipping optional lenient step-6b rewrites and removes it
/// on drop.
struct LenientOptRewritesSkipped;

impl LenientOptRewritesSkipped {
    fn set() -> Self {
        std::env::set_var(crate::frontend::lenient::SKIP_OPT_REWRITES_ENV, "1");
        LenientOptRewritesSkipped
    }
}

impl Drop for LenientOptRewritesSkipped {
    fn drop(&mut self) {
        std::env::remove_var(crate::frontend::lenient::SKIP_OPT_REWRITES_ENV);
    }
}

/// Sets the flag for the attempt without built-in rules and removes it again.
pub(super) struct BuiltinRulesDropped;

impl BuiltinRulesDropped {
    pub(super) fn set() -> Self {
        std::env::set_var(crate::frontend::conformance::tolerate::DROP_BUILTIN_RULES_ENV, "1");
        BuiltinRulesDropped
    }
}

impl Drop for BuiltinRulesDropped {
    fn drop(&mut self) {
        std::env::remove_var(crate::frontend::conformance::tolerate::DROP_BUILTIN_RULES_ENV);
    }
}

/// A JSON-only classification result that may retain taxonomy rows in grouped
/// form until serialization. This keeps the public [`Classification`] shape
/// unchanged while avoiding one cloned subject `String` per pair in the CLI.
pub struct JsonClassification {
    classification: Classification,
    grouped_subsumptions: Option<GroupedJsonTaxonomy>,
}

impl JsonClassification {
    /// The answer as the certified audit compares it (`cbalg_audit`).
    pub fn cbalg_published(&self) -> cbalg_audit::Published {
        let mut published = self.classification.cbalg_published();
        if let Some(grouped) = &self.grouped_subsumptions {
            let _ = grouped.try_for_each_pair(false, |s, o| {
                if s != o {
                    published.pairs.insert((s.to_string(), o.to_string()));
                }
                Ok::<(), std::convert::Infallible>(())
            });
        }
        published
    }

    /// The reason a forced route published this answer as approximate
    /// (`KM_ALLOW_APPROXIMATE=1`); `None` on every exact answer.
    pub fn approximate(&self) -> Option<&str> {
        self.classification.approximate.as_deref()
    }

    pub fn write_json<W: Write>(&self, writer: W) -> serde_json::Result<()> {
        let mut ser = serde_json::Serializer::with_formatter(writer, PyFmt);
        serde::Serialize::serialize(self, &mut ser)
    }

    /// Stream the dependency-free line format (`--lines`, used by the CLI and
    /// Protégé plugin) directly from grouped or graph-backed rows without
    /// materializing every pair in memory first.
    pub fn write_lines<W: Write>(&self, writer: &mut W) -> std::io::Result<()> {
        let c = &self.classification;
        writeln!(writer, "CONSISTENT {}", if c.consistent { 1 } else { 0 })?;
        writeln!(writer, "DROPPED {}", c.dropped)?;
        if let Some(reason) = &c.approximate {
            writeln!(writer, "APPROXIMATE\t{}", reason.replace(['\t', '\n'], " "))?;
        }
        for note in crate::frontend::lenient::published_notes() {
            writeln!(writer, "LENIENT\t{}", note.replace(['\t', '\n'], " "))?;
        }
        if let Some(grouped) = &self.grouped_subsumptions {
            grouped.try_for_each_pair(false, |subject, superclass| {
                writeln!(writer, "SUB\t{subject}\t{superclass}")
            })?;
        } else {
            for p in &c.subsumptions {
                writeln!(writer, "SUB\t{}\t{}", p[0], p[1])?;
            }
        }
        for u in &c.unsatisfiable {
            writeln!(writer, "UNSAT\t{u}")?;
        }
        Ok(())
    }

    /// `KM_FRONTEND_CHECK=1` on this answer ([`frontend_check::gate`]):
    /// `Err(message)` when the OWL reference procedure disagrees, in which
    /// case the caller publishes nothing. Returns at once when the check is
    /// off.
    pub fn frontend_check_gate(&self, ontology: &Path) -> Result<(), String> {
        if !frontend_check::enabled() {
            return Ok(());
        }
        let Some(grouped) = &self.grouped_subsumptions else {
            return self.classification.frontend_check_gate(ontology);
        };
        let pairs = |f: &mut dyn FnMut(&str, &str)| {
            let _ = grouped.try_for_each_pair(false, |subject, superclass| {
                f(subject, superclass);
                Ok::<(), std::convert::Infallible>(())
            });
        };
        let c = &self.classification;
        frontend_check::gate(
            ontology,
            &frontend_check::KmAnswer {
                consistent: c.consistent,
                dropped: c.dropped,
                approximate: c.approximate.as_deref(),
                unsatisfiable: &c.unsatisfiable,
                pairs: &pairs,
            },
        )
    }
}

/// Per-subject taxonomy rows (the retained source session's representation).
/// `rows` holds the exact expanded relation the JSON encoder emits: every
/// subject's non-reflexive named superclasses.
pub struct TaxonomyRows {
    pub consistent: bool,
    pub dropped: usize,
    pub unsatisfiable: Vec<String>,
    pub iris: Vec<Arc<str>>,
    pub rows: Vec<(u32, Vec<u32>)>,
}

impl JsonClassification {
    /// The same relation as [`JsonClassification::write_json`], grouped by
    /// subject id instead of serialised.
    pub fn into_rows(self) -> TaxonomyRows {
        let c = self.classification;
        let Some(g) = self.grouped_subsumptions else {
            let mut ids: HashMap<Arc<str>, u32> = HashMap::new();
            let mut iris: Vec<Arc<str>> = Vec::new();
            let mut grouped: BTreeMap<u32, Vec<u32>> = BTreeMap::new();
            let mut id = |name: &str, iris: &mut Vec<Arc<str>>| -> u32 {
                if let Some(&i) = ids.get(name) {
                    return i;
                }
                let key: Arc<str> = name.into();
                let i = iris.len() as u32;
                iris.push(key.clone());
                ids.insert(key, i);
                i
            };
            for [a, b] in &c.subsumptions {
                let (a, b) = (id(a, &mut iris), id(b, &mut iris));
                grouped.entry(a).or_default().push(b);
            }
            return TaxonomyRows {
                consistent: c.consistent,
                dropped: c.dropped,
                unsatisfiable: c.unsatisfiable,
                iris,
                rows: grouped.into_iter().collect(),
            };
        };
        let rows = if let Some(graph) = &g.reachability_graph {
            // Same rows as `try_for_each_pair`, through the proved search.
            let mut seen = vec![0u32; graph.len()];
            let mut generation = 0u32;
            let mut out = Vec::new();
            let mut stack = Vec::new();
            let mut reached = Vec::new();
            for subject in 0..graph.len() {
                let (next, count) = crate::flatcore::flat_reach_row(
                    graph, subject as u32, &mut seen, generation, &mut stack, &mut reached,
                );
                generation = next;
                if count > 0 {
                    let mut row = reached[..count].to_vec();
                    row.sort_unstable();
                    out.push((subject as u32, row));
                }
            }
            out
        } else {
            g.rows.into_iter().filter(|(_, v)| !v.is_empty()).collect()
        };
        TaxonomyRows {
            consistent: c.consistent,
            dropped: c.dropped,
            unsatisfiable: c.unsatisfiable,
            iris: g.iris,
            rows,
        }
    }
}

impl JsonClassification {
    /// Emit a graph whose transitive closure is the usual taxonomy. This is an
    /// explicit alternate representation; the normal JSON API stays expanded.
    pub fn write_graph_json<W: Write>(&self, writer: W) -> serde_json::Result<()> {
        let mut ser = serde_json::Serializer::with_formatter(writer, PyFmt);
        serde::Serialize::serialize(&JsonClassificationEncoding {
            result: self, graph_edges: true,
        }, &mut ser)
    }
}

struct JsonClassificationEncoding<'a> {
    result: &'a JsonClassification,
    graph_edges: bool,
}

impl serde::Serialize for JsonClassification {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serde::Serialize::serialize(&JsonClassificationEncoding {
            result: self, graph_edges: false,
        }, serializer)
    }
}

impl serde::Serialize for JsonClassificationEncoding<'_> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeStruct;

        struct GroupedPairs<'a>(&'a GroupedJsonTaxonomy, bool);
        impl serde::Serialize for GroupedPairs<'_> {
            fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
                use serde::ser::SerializeSeq;
                let len = if self.0.reachability_graph.is_some() {
                    None
                } else {
                    Some(self.0.rows.values().map(Vec::len).sum())
                };
                let mut seq = serializer.serialize_seq(len)?;
                self.0
                    .try_for_each_pair(self.1, |subject, superclass| {
                        seq.serialize_element(&(subject, superclass))
                    })?;
                seq.end()
            }
        }

        let notes = crate::frontend::lenient::published_notes();
        let extra = usize::from(self.graph_edges)
            + usize::from(self.result.classification.approximate.is_some())
            + usize::from(!notes.is_empty());
        let mut state = serializer.serialize_struct("Classification", 4 + extra)?;
        state.serialize_field("consistent", &self.result.classification.consistent)?;
        if let Some(grouped) = &self.result.grouped_subsumptions {
            state.serialize_field("subsumptions", &GroupedPairs(grouped, self.graph_edges))?;
        } else {
            state.serialize_field("subsumptions", &self.result.classification.subsumptions)?;
        }
        state.serialize_field("unsatisfiable", &self.result.classification.unsatisfiable)?;
        state.serialize_field("dropped", &self.result.classification.dropped)?;
        if let Some(reason) = &self.result.classification.approximate {
            state.serialize_field("approximate", reason)?;
        }
        if !notes.is_empty() {
            state.serialize_field("lenient", &notes)?;
        }
        if self.graph_edges {
            state.serialize_field("subsumptions_are_graph_edges", &true)?;
        }
        state.end()
    }
}

/// Classify for the normal JSON CLI without forcing grouped taxonomy rows into
/// the flat public representation first, returning exact absolute IRIs together
/// with the validated `--iris source` inverse abbreviation table.
pub fn classify_json_with_abbrev(
    initial_cfg: &Config,
    ont: &Path,
) -> Result<(JsonClassification, output_names::SourceAbbrev), OrchestrateError> {
    // A registered rewrite names a document whose validation the caller already
    // established (`TrustedRewrite`); unregistered input is always validated.
    let trusted = is_trusted_rewrite(ont);
    let (mut abbrev, prepared_opt) = if !trusted {
        let (abbrev, prepared) = validate_user_input_and_prepare(ont)?;
        (abbrev, Some(prepared))
    } else {
        let raw = std::fs::read_to_string(ont)?;
        (output_names::SourceAbbrev::from_functional_source(&raw)?, None)
    };
    timing_mark("validate_user_input done");
    let _conv_guard = prepared_opt.as_ref().and_then(|p| {
        p.converted_path()
            .map(|cp| PreparedConversionGuard::register(cp, p.dropped_annotations(), p.source_format()))
    });
    let _trusted_strict = (!trusted && !crate::frontend::lenient::enabled())
        .then(|| {
            prepared_opt
                .as_ref()
                .and_then(|p| p.converted_path().map(TrustedRewrite::register))
        })
        .flatten();
    let effective_ont = prepared_opt.as_ref().map_or(ont, |p| p.path());
    let result = if trusted || _trusted_strict.is_some() {
        classify_with_evidence_mode(initial_cfg, effective_ont, true)
    } else {
        classify_with_evidence_and_retries(initial_cfg, effective_ont, true, Some(&mut abbrev))
    };
    result.map(|evidence| {
        (
            JsonClassification {
                classification: evidence.classification,
                grouped_subsumptions: evidence.grouped_subsumptions,
            },
            abbrev,
        )
    })
}

/// Classify for the normal JSON CLI, formatting entity names in `--iris source`
/// spellings (except under strict classification checking, which emits full IRIs).
pub fn classify_json(
    initial_cfg: &Config,
    ont: &Path,
) -> Result<JsonClassification, OrchestrateError> {
    let (mut result, abbrev) = classify_json_with_abbrev(initial_cfg, ont)?;
    let use_source = output_names::IriMode::from_env().unwrap_or(output_names::IriMode::Source)
        == output_names::IriMode::Source;
    if use_source && !classification_check::enabled() && !finite_cover_check::enabled() {
        abbrev.json(&mut result);
    }
    Ok(result)
}

/// `KM_TIMING` diagnostic marker; output only, no behavior.
/// Paths of documents this process wrote itself as a conformance-preserving
/// rewrite of a source that already passed validation earlier in the same
/// classification (see `TrustedRewrite`).
static TRUSTED_REWRITES: std::sync::Mutex<Vec<std::path::PathBuf>> =
    std::sync::Mutex::new(Vec::new());

/// Explicit proof, held by the orchestrator, that `path` is its own rewrite of
/// a validated source. Only the rewrite producers below register a path, right
/// after writing a fresh temporary file and only from a classification whose
/// own input has already passed `check_source` (or `check_user_source`); each
/// producer's module documents why it emits only constructs taken verbatim
/// from that source plus trivially conformant constructs of its own. The
/// trust ends with the guard. Nothing is inferred from document content: an
/// unregistered path, including any user input, is always validated.
pub(crate) struct TrustedRewrite(std::path::PathBuf);

impl TrustedRewrite {
    pub(crate) fn register(path: &Path) -> TrustedRewrite {
        TRUSTED_REWRITES
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .push(path.to_path_buf());
        TrustedRewrite(path.to_path_buf())
    }
}

impl Drop for TrustedRewrite {
    fn drop(&mut self) {
        let mut paths = TRUSTED_REWRITES.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(index) = paths.iter().position(|path| *path == self.0) {
            paths.swap_remove(index);
        }
    }
}

/// Whether `path` is a registered rewrite (see `TrustedRewrite`).
/// Every registered producer writes Functional Syntax: positive/ABox quotient,
/// its TBox/data-free subsets, and canonical builtin rewrites. This format fact
/// survives KM_NO_TRUSTED_REWRITES, which disables validation bypass only.
/// No user path or environment marker can register this internal format proof.
pub(crate) fn is_registered_functional_rewrite(path: &Path) -> bool {
    TRUSTED_REWRITES
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .iter()
        .any(|registered| registered == path)
}

pub(crate) fn is_trusted_rewrite(path: &Path) -> bool {
    std::env::var_os("KM_NO_TRUSTED_REWRITES").is_none()
        && is_registered_functional_rewrite(path)
}

/// Environment variable naming the one document an `ofn` worker may read
/// without re-validating it, set by the orchestrator on that child's command
/// only, for a registered rewrite.
pub const TRUSTED_REWRITE_ENV: &str = "KM_TRUSTED_REWRITE_SOURCE";

pub(crate) fn timing_mark(label: &str) {
    static START: std::sync::OnceLock<std::time::Instant> = std::sync::OnceLock::new();
    let start = START.get_or_init(std::time::Instant::now);
    if std::env::var_os("KM_TIMING").is_some() {
        eprintln!("KM_TIMING mark: {label} @ {:.3}s", start.elapsed().as_secs_f64());
    }
}

/// Temporary functional-syntax files produced during `validate_user_input`
/// for non-OFN inputs (`.owx`, `.rdf`, `.ttl`) so downstream reasoning and
/// lenient retries reuse the single conversion instead of parsing XML/RDF twice.
static PREPARED_CONVERSIONS: std::sync::Mutex<Vec<(std::path::PathBuf, usize, input::InputFormat)>> =
    std::sync::Mutex::new(Vec::new());

pub(crate) struct PreparedConversionGuard(std::path::PathBuf);

impl PreparedConversionGuard {
    pub(crate) fn register(
        path: &Path,
        dropped_annotations: usize,
        source_format: input::InputFormat,
    ) -> Self {
        PREPARED_CONVERSIONS
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .push((path.to_path_buf(), dropped_annotations, source_format));
        Self(path.to_path_buf())
    }
}

impl Drop for PreparedConversionGuard {
    fn drop(&mut self) {
        let mut entries = PREPARED_CONVERSIONS
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        if let Some(index) = entries.iter().position(|(p, _, _)| *p == self.0) {
            entries.swap_remove(index);
        }
    }
}

pub(crate) fn lookup_prepared_conversion(path: &Path) -> Option<(usize, input::InputFormat)> {
    PREPARED_CONVERSIONS
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .iter()
        .find(|(p, _, _)| p.as_path() == path)
        .map(|(_, dropped, fmt)| (*dropped, *fmt))
}

// Public source validation is separate from generated projections and
// explanation candidates, which can intentionally omit entity declarations.
fn validate_user_input(ont: &Path) -> Result<output_names::SourceAbbrev, OrchestrateError> {
    validate_user_input_impl(ont, false).map(|(abbrev, _, _)| abbrev)
}

pub(super) fn validate_user_input_and_prepare(
    ont: &Path,
) -> Result<(output_names::SourceAbbrev, input::PreparedInput<'_>), OrchestrateError> {
    validate_user_input_impl(ont, false).map(|(abbrev, _, prepared)| (abbrev, prepared))
}

pub(super) fn prepare_and_validate_user_source(
    ont: &Path,
) -> Result<(output_names::SourceAbbrev, String), OrchestrateError> {
    validate_user_input_impl(ont, true).map(|(abbrev, source, _)| {
        (
            abbrev,
            source.expect("validate_user_input_impl(true) always returns effective source"),
        )
    })
}

fn validate_user_input_impl(
    ont: &Path,
    retain_source: bool,
) -> Result<(output_names::SourceAbbrev, Option<String>, input::PreparedInput<'_>), OrchestrateError> {
    timing_mark("validation starts");
    let _synth_validation = crate::frontend::synthetic::enter_fresh();
    let prepared = if lookup_prepared_conversion(ont).is_some() {
        input::prepare_for_reasoning(ont)?
    } else {
        input::prepare(ont)?
    };
    let source = std::fs::read_to_string(prepared.path())?;
    timing_mark("source read");
    crate::frontend::lenient::clear_published_notes();
    let source = if crate::frontend::lenient::enabled() {
        let _env_guard = crate::routing::EnvironmentGuard::capture();
        let (rewritten, mut notes) = crate::frontend::lenient::rewrite_source(&source)
            .map_err(OrchestrateError::from_conformance)?;
        if prepared.dropped_annotations() > 0 {
            notes.insert(
                0,
                format!(
                    "ignored {} annotation(s) with invalid IRI, language tag, or blank-node ID during OWL conversion",
                    prepared.dropped_annotations()
                ),
            );
        }
        // Parts of the input that were ignored are also a warning on standard
        // error, once per run (the notes go into the answer as well).
        static WARNED: std::sync::Mutex<Vec<String>> = std::sync::Mutex::new(Vec::new());
        let mut warned = WARNED.lock().unwrap_or_else(|e| e.into_inner());
        for note in notes.iter().filter(|note| note.starts_with("ignored ")) {
            if !warned.contains(note) {
                eprintln!("warning: {note}");
                warned.push(note.clone());
            }
        }
        drop(warned);
        crate::frontend::lenient::set_published_notes(notes);
        rewritten
    } else {
        std::borrow::Cow::Borrowed(source.as_str())
    };
    timing_mark("lenient rewrite done");
    // has_imports, check_source, check_iri_prefixes, check_declarations: same
    // order and messages, one shared parse (see check_user_source).
    match crate::frontend::conformance::check_user_source(&source) {
        Ok(()) => {
            let abbrev = if !prepared.source_was_functional() {
                output_names::SourceAbbrev::identity()
            } else {
                output_names::SourceAbbrev::from_functional_source(&source)?
            };
            let effective = retain_source.then(|| source.into_owned());
            Ok((abbrev, effective, prepared))
        }
        Err(crate::frontend::conformance::UserSourceError::Imports) => Err(OrchestrateError::OutOfFragment(
            "cannot validate or reason over unresolved owl:imports; provide a self-contained ontology with its complete import closure".into())),
        Err(crate::frontend::conformance::UserSourceError::Invalid(message)) =>
            Err(OrchestrateError::from_conformance(message)),
    }
}

fn composite_layout(profile: &crate::frontend::profile::OntologyProfile) -> Option<u32> {
    // The nominal calculus allocates fresh nominals above every source
    // individual (engine `nom_first`), up to its budget. The packed `f(o)`
    // field must cover those identifiers too; sizing it for the source
    // individuals alone exhausts the field on small inputs whose Nom rule
    // fires.
    let nominal_budget: u64 = std::env::var("KM_NOM_BUDGET")
        .ok()
        .and_then(|value| value.parse().ok())
        .unwrap_or(4096);
    let source_individuals = profile
        .clauses
        .individual_term_symbols
        .max(profile.source.distinct_individuals);
    // Reserve room for the budget whenever that still fits the established
    // layout; very large ABoxes keep the narrowest lossless field, and the
    // engine then marks a run truncated if fresh nominals overflow it.
    let with_budget = source_individuals
        .saturating_add(nominal_budget)
        .saturating_add(1);
    let individuals = if with_budget < crate::calc::comp_individual_capacity(crate::calc::COMP_FN_BITS) {
        with_budget
    } else {
        source_individuals
    };
    if profile.clauses.function_term_symbols == 0 {
        crate::calc::choose_comp_fn_bits_unknown_functions(individuals)
    } else {
        crate::calc::choose_comp_fn_bits(profile.clauses.function_term_symbols, individuals)
    }
}

pub(crate) fn classify_with_evidence(
    initial_cfg: &Config,
    ont: &Path,
) -> Result<ClassificationEvidence, OrchestrateError> {
    classify_with_evidence_mode(initial_cfg, ont, false)
}

thread_local! {
    /// Data-property assertions the last frontend run of this classification
    /// did not carry (`frontend_run::run_ofn_split_cached`). Published as
    /// dropped axioms by the outermost classification call on this thread.
    pub(crate) static UNCARRIED_DATA_ASSERTIONS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// Non-neutral source axioms the last frontend run of this classification
    /// did not represent (keys, unsupported data axioms, unread rules, unknown
    /// axiom kinds). Published like `UNCARRIED_DATA_ASSERTIONS`.
    pub(crate) static DROPPED_SOURCE_AXIOMS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// DL-safe rules a rule-route taxonomy did not apply although a nominal
    /// lets their conclusions reach class queries (see the `ht_rules`
    /// fall-through). Published like `UNCARRIED_DATA_ASSERTIONS`.
    static RULES_OUTSIDE_TAXONOMY: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// The per-kind breakdown behind `DROPPED_SOURCE_AXIOMS`, for the
    /// fail-closed message of a forced route.
    pub(crate) static DROPPED_SOURCE_DETAIL: std::cell::RefCell<BTreeMap<String, u64>> =
        const { std::cell::RefCell::new(BTreeMap::new()) };
    /// Constructs the last frontend run represented only approximately for
    /// the selected mechanism (`FrontendResult::route_approximations`). Read
    /// only when the caller forced the route.
    pub(crate) static ROUTE_APPROXIMATIONS: std::cell::RefCell<BTreeMap<String, u64>> =
        const { std::cell::RefCell::new(BTreeMap::new()) };
    /// Some frontend run of this classification produced a one-sorted clause
    /// stream on an input the sort encoding would cover
    /// (`FrontendResult::one_sorted_data_successors`). Sticky across nested
    /// runs; read only when the caller forced the route.
    pub(crate) static ONE_SORTED_DATA_SUCCESSORS: std::cell::Cell<bool> =
        const { std::cell::Cell::new(false) };
    /// Nesting depth of `classify_with_evidence_mode` (fallback and probe
    /// routes recurse into it); only the outermost call publishes.
    static CLASSIFY_DEPTH: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    /// Open [`InternalRoute`] scopes: an outermost classification inside one
    /// runs a route the reasoner selected itself, not one the caller forced.
    static INTERNAL_ROUTE: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Marks a classification whose `KM_ROUTE` the reasoner set itself (a
/// route-specific backend of the source-incremental session, for example), so
/// the forced-route rule below does not treat it as a caller's request.
pub(crate) struct InternalRoute(());

impl InternalRoute {
    pub(crate) fn enter() -> Self {
        INTERNAL_ROUTE.with(|n| n.set(n.get() + 1));
        InternalRoute(())
    }
}

impl Drop for InternalRoute {
    fn drop(&mut self) {
        INTERNAL_ROUTE.with(|n| n.set(n.get() - 1));
    }
}

/// The route the caller forced through `KM_ROUTE` (or `--route`), if any:
/// every named route and `manual`, which keeps individually supplied `KM_*`
/// options. `auto` is the production gate, which selects a mechanism that
/// represents the input, and an unset variable keeps the library default.
/// Read once, by the outermost classification, before any route selection or
/// fallback rewrites `KM_ROUTE`; nested classifications are never forced.
fn forced_route_request() -> Option<String> {
    if INTERNAL_ROUTE.with(|n| n.get()) > 0 {
        return None;
    }
    let name = std::env::var("KM_ROUTE").ok()?;
    match name.parse::<crate::routing::Route>() {
        Ok(crate::routing::Route::Auto) | Err(_) => None,
        Ok(route) => Some(route.as_str().to_string()),
    }
}

/// Whether `KM_ALLOW_APPROXIMATE` lets a forced route publish an
/// approximate answer.
pub fn approximate_answers_allowed() -> bool {
    std::env::var_os("KM_ALLOW_APPROXIMATE").is_some_and(|v| !v.is_empty() && v != "0")
}

fn plural(n: u64, one: &str, many: &str) -> String {
    format!("{n} {}", if n == 1 { one } else { many })
}

/// "route `default` drops 3 ABox assertions (ClassAssertion) and 1 nominal".
fn approximation_reason(
    route: &str,
    source: &BTreeMap<String, u64>,
    uncarried_data: u64,
    unapplied_rules: u64,
    worker: u64,
) -> String {
    let mut parts: Vec<String> = Vec::new();
    for (kind, &n) in source {
        parts.push(match kind.as_str() {
            "ClassAssertion" | "ObjectPropertyAssertion" | "SameIndividual"
            | "DifferentIndividuals" | "NegativeObjectPropertyAssertion" => {
                format!("{} ({kind})", plural(n, "ABox assertion", "ABox assertions"))
            }
            "ABox assertion" => plural(n, "ABox assertion", "ABox assertions"),
            "Nominal" => plural(n, "nominal", "nominals"),
            "DLSafeRule" => plural(n, "DL-safe rule", "DL-safe rules"),
            other => plural(n, &format!("{other} axiom"), &format!("{other} axioms")),
        });
    }
    if uncarried_data > 0 {
        parts.push(plural(uncarried_data, "data-property assertion", "data-property assertions"));
    }
    if unapplied_rules > 0 {
        parts.push(format!(
            "{} outside the taxonomy",
            plural(unapplied_rules, "DL-safe rule", "DL-safe rules")
        ));
    }
    if worker > 0 {
        parts.push(format!("{} outside the worker's fragment", plural(worker, "clause", "clauses")));
    }
    let list = match parts.split_last() {
        Some((last, rest)) if !rest.is_empty() => format!("{} and {last}", rest.join(", ")),
        Some((last, _)) => last.clone(),
        None => "input it does not represent".to_string(),
    };
    format!("route `{route}` drops {list}")
}

/// The publication counters of the last frontend run (the thread-locals
/// above), saved before a speculative attempt and restored when it declines,
/// so that an abandoned attempt's frontend run (for example the object guard
/// rewrite, which does not represent a `SameIndividual`) never counts against
/// the answer of the route that publishes.
struct PublicationCounters {
    uncarried: u64,
    dropped: u64,
    detail: BTreeMap<String, u64>,
    approximations: BTreeMap<String, u64>,
    rules: u64,
}

impl PublicationCounters {
    fn capture() -> Self {
        PublicationCounters {
            uncarried: UNCARRIED_DATA_ASSERTIONS.with(|u| u.get()),
            dropped: DROPPED_SOURCE_AXIOMS.with(|u| u.get()),
            detail: DROPPED_SOURCE_DETAIL.with(|d| d.borrow().clone()),
            approximations: ROUTE_APPROXIMATIONS.with(|d| d.borrow().clone()),
            rules: RULES_OUTSIDE_TAXONOMY.with(|u| u.get()),
        }
    }

    fn omitted(&self) -> u64 {
        self.uncarried + self.dropped + self.rules
    }

    fn restore(self) {
        UNCARRIED_DATA_ASSERTIONS.with(|u| u.set(self.uncarried));
        DROPPED_SOURCE_AXIOMS.with(|u| u.set(self.dropped));
        DROPPED_SOURCE_DETAIL.with(|d| *d.borrow_mut() = self.detail);
        ROUTE_APPROXIMATIONS.with(|d| *d.borrow_mut() = self.approximations);
        RULES_OUTSIDE_TAXONOMY.with(|u| u.set(self.rules));
    }
}

fn classify_with_evidence_mode(
    initial_cfg: &Config,
    ont: &Path,
    retain_grouped_output: bool,
) -> Result<ClassificationEvidence, OrchestrateError> {
    // One unified synthetic-entity scope per top-level classification; nested
    // rewrite/probe calls inherit the caller's active scope automatically and
    // stay alive through `unescape_classification_evidence`.
    let _synth_root = crate::frontend::synthetic::enter_root_if_needed();
    // Capture the original source before any producer transformation. Keep
    // the snapshot alive until the final result has passed its independent check.
    let checked_source = if CLASSIFY_DEPTH.with(|d| d.get()) == 0 && classification_check::enabled() {
        Some(classification_check::Snapshot::prepare(ont)?)
    } else { None };
    let supervised_cfg = checked_source.as_ref().map(|_| {
        let mut cfg = initial_cfg.clone();
        cfg.checked_source_parent = true;
        cfg
    });
    let initial_cfg = supervised_cfg.as_ref().unwrap_or(initial_cfg);
    let ont = checked_source.as_ref().map_or(ont, |source| source.producer_path());
    let retain_grouped_output = retain_grouped_output && checked_source.is_none();
    let depth = CLASSIFY_DEPTH.with(|d| { let v = d.get(); d.set(v + 1); v });
    if depth == 0 {
        UNCARRIED_DATA_ASSERTIONS.with(|u| u.set(0));
        DROPPED_SOURCE_AXIOMS.with(|u| u.set(0));
        DROPPED_SOURCE_DETAIL.with(|d| d.borrow_mut().clear());
        ROUTE_APPROXIMATIONS.with(|d| d.borrow_mut().clear());
        ONE_SORTED_DATA_SUCCESSORS.with(|u| u.set(false));
        RULES_OUTSIDE_TAXONOMY.with(|u| u.set(0));
    }
    // The route the caller asked for, read before any internal rewrite of
    // KM_ROUTE. Only the outermost call can be forced.
    let forced_route = if depth == 0 { forced_route_request() } else { None };
    let checked_cover = depth == 0 && finite_cover_check::enabled();
    let mut result = if checked_cover {
        if forced_route.is_some() {
            Err(OrchestrateError::OutOfFragment(
                "KM_FINITE_COVER_CHECK requires the automatic route; no answer published".into()))
        } else {
            finite_cover_check::classify(ont)
        }
    } else {
        classify_with_evidence_inner(initial_cfg, ont, retain_grouped_output)
    };
    // Any race inside the completed (or declined) inner classification has
    // already joined its worker threads. Clear the global cancel flag so an
    // outer classification that falls through after a declined probe can spawn
    // its own workers.
    engine_run::reset_cancel();
    CLASSIFY_DEPTH.with(|d| d.set(depth));
    if depth == 0
        && !checked_cover
        && forced_route.is_none()
        && result.is_err()
        && std::env::var("KM_REFERENCE_STAGE").as_deref() != Ok("0")
    {
        if let Some(ref_result) = try_reference_stage(initial_cfg, ont, retain_grouped_output) {
            result = ref_result;
        }
    }
    if depth == 0 {
        // A data-property assertion the clause set does not carry is an
        // omitted axiom of the published answer: count it with the worker's
        // dropped clauses so the taxonomy is never published as complete.
        // An inconsistency proved without it stays exact (entailment is
        // monotone), so only a consistent answer carries the count.
        let uncarried = UNCARRIED_DATA_ASSERTIONS.with(|u| u.replace(0));
        let unrepresented = DROPPED_SOURCE_AXIOMS.with(|u| u.replace(0));
        let unapplied_rules = RULES_OUTSIDE_TAXONOMY.with(|u| u.replace(0));
        let mut detail = DROPPED_SOURCE_DETAIL.with(|d| std::mem::take(&mut *d.borrow_mut()));
        let route_only = ROUTE_APPROXIMATIONS.with(|d| std::mem::take(&mut *d.borrow_mut()));
        let one_sorted = ONE_SORTED_DATA_SUCCESSORS.with(|u| u.replace(false));
        // Certified CB classification with the frontend half required
        // (`--cbalg-checker`, `KM_CB_CBALG_FRONT_REQUIRED`): the checker
        // reads the class and role assertions from the DL source record and
        // publishes only when it proves them consistent with the TBox
        // (`FrontCheckA`), so the answer is exact for the source with its
        // ABox and these assertions are not dropped axioms of the answer.
        // Any other ABox kind makes the checker refuse.  Nominals as well
        // (`FrontNom`: exact for the source with the nominal semantics).

        let mut route_only = route_only;
        let mut unrepresented = unrepresented;
        if std::env::var_os("KM_CB_CBALG_CHECKER").is_some()
            && std::env::var_os("KM_CB_CBALG_FRONT_REQUIRED").is_some()
        {
            // Nominals likewise: the checker reads `{o}` with the nominal
            // semantics (`FrontNom`) and refuses whatever it cannot prove.
            // The identity and negative assertions of a source with nominals
            // become nominal axioms (`cbalg_source::abox_as_nominals`);
            // without nominals the checker refuses them.
            for kind in ["ClassAssertion", "ObjectPropertyAssertion", "Nominal", "SameIndividual",
                "DifferentIndividuals", "NegativeObjectPropertyAssertion"] {
                if let Some(n) = detail.remove(kind) {
                    unrepresented = unrepresented.saturating_sub(n as _);
                }
                route_only.remove(kind);
            }
        }
        let route_only_count: u64 = route_only.values().sum();
        if let Ok(evidence) = &mut result {
            if evidence.classification.consistent {
                let worker = evidence.classification.dropped as u64;
                evidence.classification.dropped +=
                    (uncarried + unrepresented + unapplied_rules) as usize;
                // A forced route bypasses the gate that keeps every input on
                // a mechanism that represents it. Every drop only weakens the
                // ontology, so an inconsistency stays exact, but a consistent
                // answer over a weakened input is not the answer for the
                // input: fail closed, or publish it marked approximate.
                if let Some(route) = &forced_route {
                    let route_only_total: u64 = route_only.values().sum();
                    if evidence.classification.dropped > 0 || route_only_total > 0 {
                        for (kind, n) in route_only {
                            *detail.entry(kind).or_default() += n;
                        }
                        let reason =
                            approximation_reason(route, &detail, uncarried, unapplied_rules, worker);
                        if !approximate_answers_allowed() {
                            return Err(OrchestrateError::OutOfFragment(format!(
                                "{reason}; the answer would be approximate; use the automatic \
                                 route (--route auto) or set KM_ALLOW_APPROXIMATE=1"
                            )));
                        }
                        evidence.classification.dropped += route_only_total as usize;
                        evidence.classification.approximate = Some(reason);
                    }
                } else if evidence.classification.dropped > 0 && !approximate_answers_allowed() {
                    // The automatic route found no mechanism for part of the
                    // input: the answer would be incomplete.
                    let reason = approximation_reason("auto", &detail, uncarried, unapplied_rules, worker);
                    return Err(OrchestrateError::OutOfFragment(format!(
                        "{reason}; the answer would be incomplete; set KM_ALLOW_APPROXIMATE=1 \
                         to publish it with its DROPPED count"
                    )));
                }
            } else {
                evidence.classification.subsumptions.clear();
                evidence.grouped_subsumptions = None;
                if !checked_cover {
                    if let Ok(classes) = inconsistent_unsatisfiable_classes(ont) {
                        evidence.classification.unsatisfiable = classes;
                    }
                }
            }
            if std::env::var_os("KM_EXPORT_MODEL_ACTIVE").is_some() {
                if !evidence.classification.consistent {
                    model_export::record_inconsistent();
                } else if evidence.classification.dropped > 0 {
                    model_export::record_declined(
                        "source ontology has dropped or uncarried axioms".into(),
                    );
                }
            }
        }
        // A one-sorted clause stream on an input with a TBox nominal and data
        // properties is stronger than the ontology (its data successors fall
        // under `⊤ ⊑ C`, m2197), so not even an inconsistency found on it is
        // exact: a forced route publishes neither verdict. A consistent answer
        // already refused or marked above keeps that message.
        if let (Some(route), Ok(evidence)) = (&forced_route, &mut result) {
            if one_sorted && evidence.classification.approximate.is_none() {
                let reason = format!(
                    "route `{route}` reads data successors as objects (data properties \
                     beside a nominal outside nominal clausification)"
                );
                if !approximate_answers_allowed() {
                    return Err(OrchestrateError::OutOfFragment(format!(
                        "{reason}; neither verdict would be exact; use the automatic \
                         route (--route auto) or set KM_ALLOW_APPROXIMATE=1"
                    )));
                }
                evidence.classification.dropped += route_only_count.max(1) as usize;
                evidence.classification.approximate = Some(reason);
            }
        }
        if !crate::frontend::lenient::enabled() {
            crate::frontend::lenient::clear_published_notes();
        }
        if let Ok(evidence) = &mut result {
            consistency_guard::check_no_asserted_unsat(ont, evidence)?;
            drop_unsatisfiable_rows(evidence);
            record_answer_for_export(evidence);
        }
    }
    if let (Some(source), Ok(evidence)) = (&checked_source, &mut result) {
        source.verify(evidence)?;
    }
    result
}

/// `--export-model`: hand the exact published answer (consistent, nothing
/// dropped, not approximate) to the export, whose fallback for a declined
/// route structure separates classes as this answer does.
fn record_answer_for_export(evidence: &ClassificationEvidence) {
    let c = &evidence.classification;
    if std::env::var_os("KM_EXPORT_MODEL_ACTIVE").is_none()
        || !c.consistent
        || c.dropped > 0
        || c.approximate.is_some()
    {
        return;
    }
    let mut pairs = c.subsumptions.clone();
    if let Some(grouped) = &evidence.grouped_subsumptions {
        let _ = grouped.try_for_each_pair(false, |a, b| -> Result<(), ()> {
            pairs.push([a.to_string(), b.to_string()]);
            Ok(())
        });
    }
    model_export::record_answer(pairs, c.unsatisfiable.clone());
}

/// The publication convention of every route: an unsatisfiable class is
/// listed under `unsatisfiable` and has no `SUB` row.  Such a row is entailed
/// (the class is below every class), but which of them a route derives
/// depends on the route (EL lists every derived superclass, CB the units of
/// its root context, the tableau none), so plain `classify` would differ by
/// route; the extended outputs already drop them (docs/V1.7.0-SPEED.md
/// 4(c3)), and so does the checked publication (`classification_check`).
/// Applied once, to the outermost answer, whatever route produced it.
fn drop_unsatisfiable_rows(evidence: &mut ClassificationEvidence) {
    let c = &mut evidence.classification;
    if !c.consistent || c.unsatisfiable.is_empty() {
        return;
    }
    let unsat: std::collections::HashSet<&str> = c.unsatisfiable.iter().map(String::as_str).collect();
    c.subsumptions.retain(|[a, _]| !unsat.contains(a.as_str()));
    if let Some(grouped) = &mut evidence.grouped_subsumptions {
        let dropped: std::collections::HashSet<u32> = grouped
            .iris
            .iter()
            .enumerate()
            .filter(|(_, iri)| unsat.contains(iri.as_ref()))
            .map(|(i, _)| i as u32)
            .collect();
        if dropped.is_empty() {
            return;
        }
        grouped.rows.retain(|subject, _| !dropped.contains(subject));
        // A class with a path to an unsatisfiable class is unsatisfiable
        // itself, so clearing the edges of the unsatisfiable subjects removes
        // exactly their pairs from the closure.
        if let Some(graph) = &mut grouped.reachability_graph {
            for &subject in &dropped {
                if let Some(edges) = graph.get_mut(subject as usize) {
                    edges.clear();
                }
            }
        }
    }
}

/// Remove internal fresh classes from `classification` while preserving the
/// exact transitive closure over all remaining public classes.
///
/// `classify_with_evidence_mode(..., false)` returns transitively closed
/// subsumptions today, so on closed inputs no edge is added (fast path).
/// Contracting paths `a -> f_1 -> ... -> f_k -> b` through fresh nodes `f_i`
/// before stripping them makes closure preservation explicit and independent of
/// whether the underlying classifier emitted closed or direct edges.
fn strip_fresh_classes(
    classification: &mut Classification,
    is_fresh: impl Fn(&str) -> bool,
) {
    const OWL_THING: &str = "http://www.w3.org/2002/07/owl#Thing";
    if !classification.consistent {
        classification
            .subsumptions
            .retain(|[a, b]| !is_fresh(a) && !is_fresh(b));
        classification.unsatisfiable.retain(|a| !is_fresh(a));
        return;
    }

    let mut fresh_succ: HashMap<&str, Vec<&str>> = HashMap::new();
    let mut non_fresh_preds: HashMap<&str, Vec<&str>> = HashMap::new();
    let mut touches_fresh = false;
    for [a, b] in &classification.subsumptions {
        let af = is_fresh(a);
        let bf = is_fresh(b);
        if af {
            touches_fresh = true;
            fresh_succ.entry(a.as_str()).or_default().push(b.as_str());
        } else if bf {
            touches_fresh = true;
            non_fresh_preds.entry(b.as_str()).or_default().push(a.as_str());
        }
    }

    if !touches_fresh {
        classification.unsatisfiable.retain(|a| !is_fresh(a));
        return;
    }

    let mut extra_edges: Vec<[String; 2]> = Vec::new();
    let mut extra_unsat: Vec<String> = Vec::new();
    if !non_fresh_preds.is_empty() {
        let all_preds: HashSet<&str> = non_fresh_preds
            .values()
            .flat_map(|ps| ps.iter().copied())
            .collect();
        let mut existing: HashMap<&str, HashSet<&str>> = HashMap::new();
        for [a, b] in &classification.subsumptions {
            if !is_fresh(a) && !is_fresh(b) && all_preds.contains(a.as_str()) {
                existing.entry(a.as_str()).or_default().insert(b.as_str());
            }
        }
        let fresh_unsat: HashSet<&str> = classification
            .unsatisfiable
            .iter()
            .map(String::as_str)
            .filter(|c| is_fresh(c))
            .collect();
        let existing_unsat: HashSet<&str> = classification
            .unsatisfiable
            .iter()
            .map(String::as_str)
            .filter(|c| !is_fresh(c))
            .collect();
        let mut inserted_edges: HashSet<(&str, &str)> = HashSet::new();
        let mut inserted_unsat: HashSet<&str> = HashSet::new();

        for (&fresh_start, preds) in &non_fresh_preds {
            let mut visited_fresh: HashSet<&str> = HashSet::new();
            let mut stack: Vec<&str> = vec![fresh_start];
            visited_fresh.insert(fresh_start);
            let mut non_fresh_targets: Vec<&str> = Vec::new();
            let mut reaches_unsat = fresh_unsat.contains(fresh_start);
            while let Some(f) = stack.pop() {
                if let Some(nexts) = fresh_succ.get(f) {
                    for &next in nexts {
                        if is_fresh(next) {
                            if visited_fresh.insert(next) {
                                reaches_unsat |= fresh_unsat.contains(next);
                                stack.push(next);
                            }
                        } else if next != OWL_THING {
                            non_fresh_targets.push(next);
                        }
                    }
                }
            }
            non_fresh_targets.sort_unstable();
            non_fresh_targets.dedup();
            if reaches_unsat {
                for &pred in preds {
                    if !existing_unsat.contains(pred) && inserted_unsat.insert(pred) {
                        extra_unsat.push(pred.to_string());
                    }
                }
                continue;
            }
            for &pred in preds {
                if existing_unsat.contains(pred) {
                    continue;
                }
                let known = existing.get(pred);
                for &tgt in &non_fresh_targets {
                    if tgt != pred
                        && !known.is_some_and(|set| set.contains(tgt))
                        && inserted_edges.insert((pred, tgt))
                    {
                        extra_edges.push([pred.to_string(), tgt.to_string()]);
                    }
                }
            }
        }
    }

    classification
        .subsumptions
        .retain(|[a, b]| !is_fresh(a) && !is_fresh(b));
    if !extra_edges.is_empty() {
        classification.subsumptions.extend(extra_edges);
        classification.subsumptions.sort_unstable();
        classification.subsumptions.dedup();
    }
    classification.unsatisfiable.retain(|a| !is_fresh(a));
    if !extra_unsat.is_empty() {
        // Propagate newly discovered unsatisfiability backwards along remaining
        // non-fresh edges in case the input graph was unclosed.
        let mut unsat_set: HashSet<String> =
            classification.unsatisfiable.iter().cloned().collect();
        let mut queue: Vec<String> = Vec::new();
        for u in extra_unsat {
            if unsat_set.insert(u.clone()) {
                queue.push(u);
            }
        }
        let mut rev: HashMap<String, Vec<String>> = HashMap::new();
        for [a, b] in &classification.subsumptions {
            rev.entry(b.clone()).or_default().push(a.clone());
        }
        while let Some(u) = queue.pop() {
            if let Some(preds) = rev.get(&u) {
                for p in preds {
                    if unsat_set.insert(p.clone()) {
                        queue.push(p.clone());
                    }
                }
            }
        }
        classification.unsatisfiable = unsat_set.into_iter().collect();
        classification.unsatisfiable.sort_unstable();
    }
}

/// Single-run exactness certificate for `idle_rules::encode_with_closed_enums_tracked`
/// composed with `closed_enumerations::encode_tracked` and/or
/// `idle_rules::leaf_nominal_subclasses` on `S`:
///
/// Preconditions (enforced by callers):
/// - Prior in-memory passes (`existence_only`, `idle_object_properties`) are
///   model-conservative on all remaining symbols (`N_I(O) = N_I(O_0)` and
///   `N_C(O) = N_C(O_0)` modulo tracked fresh classes `F_ex`), so the ontology
///   `O` reaching this stage has the exact same consistency, unsatisfiable
///   classes, and named-class hierarchy as `O_0`.
/// - `O` has no `SameIndividual`, `owl:topObjectProperty`, `HasKey`, or
///   `Import`; every `ObjectOneOf` / `ObjectHasValue` in `S` is either a closed
///   enumeration `X_k == {a_{k,1}, ...}` replaced in `S' = closed_enumerations(S)`
///   or occurs exclusively on the RHS `E` of `SubClassOf(Y_m, E)` for a pure
///   leaf named class `Y_m` (`idle_rules::leaf_nominal_subclasses`); and `S'`
///   is consistent and exact (with `N` stripped).
/// - All entity names in `cls` and in `guarded_told_supers` (the union of
///   closed-enumeration classes `{X_k}` and leaf nominal classes `{Y_m}`, each
///   mapped to its direct told named superclasses) are exact full IRIs.
///
/// Proof of exactness (let `Z = {X_k} union {Y_m}`):
/// 1. `Mod(S) <= Mod(O)` (proven in `idle_rules`) and `closed_enumerations` is
///    exact on rule-free `S`, so `S'` is consistent => `O` is consistent, and
///    every class entailment of `O` holds in `S'`.
/// 2. For any source class `C` outside `Z`, any model `I |= O` witnessing
///    `d in C^I \ D^I` (including `D = bot` or `D in Z`) combines with any
///    model `J |= S` into the disjoint union `U = J uplus I'` (interpreting all
///    individuals, `N`, and every `Z_i in Z` inside `J` only — i.e., `Z_i^U`
///    and `N^U` are empty on `Delta^I` — and every other class and role as the
///    disjoint union). Since every `X_k` and `Y_m` occurs only as the whole LHS
///    of `SubClassOf` (or `EquivalentClasses(X_k ObjectOneOf(...))`) and in
///    simple `ClassAssertion(Z_i, a)`, and no other axiom of `S` mentions `Z`,
///    `N`, nominals, keys, `SameIndividual`, or `owl:topObjectProperty`, every
///    axiom of `S` holds in `U` (trivially on `Delta^I` for `Z`/`N` axioms, and
///    identically to `J` on `Delta^J` and `I` on `Delta^I` for all others) and
///    `d in C^U \ D^U`. Thus for every `C notin Z` and every `D`,
///    `O |= C <= D  <=>  S |= C <= D  <=>  S' |= C <= D`.
/// 3. For each guarded class `Z_i in Z`, if `Z_i` is satisfiable in `S'`,
///    no satisfiable `C != Z_i` is subsumed by `Z_i` in `S'`, and every inferred
///    superclass `D != Z_i, top` of `Z_i` in `S'` is reachable in `S'` from a
///    direct told named superclass `P` of `Z_i` in `O \ R` (`P notin {N, top,
///    bot} union Z` and `P` satisfiable in `S'`), then `O |= Z_i <= P` and
///    by (2) `O |= P <= D`, hence `O |= Z_i <= D`. (If `existence_only` fresh
///    classes were stripped from `cls`, `allowed` can only shrink, failing
///    closed.)
///
/// Therefore `S' \ {N}` has the exact unsatisfiable classes and class hierarchy
/// of `O` in a single classification run. Otherwise we fail closed and fall
/// through to the two-run `idle_rules` sandwich.
fn closed_enumerations_exact_in_strong(
    cls: &Classification,
    closed_told_supers: &std::collections::BTreeMap<String, Vec<String>>,
    fresh_class: Option<&str>,
) -> bool {
    const OWL_THING: &str = "http://www.w3.org/2002/07/owl#Thing";
    const OWL_NOTHING: &str = "http://www.w3.org/2002/07/owl#Nothing";
    let unsat: HashSet<&str> = cls.unsatisfiable.iter().map(String::as_str).collect();
    if closed_told_supers
        .keys()
        .any(|enum_cls| unsat.contains(enum_cls.as_str()))
    {
        return false;
    }
    let mut adj: HashMap<&str, Vec<&str>> = HashMap::new();
    for [a, b] in &cls.subsumptions {
        let a_full = a.as_str();
        let b_full = b.as_str();
        if a_full == b_full || b_full == OWL_THING || unsat.contains(a_full) {
            continue;
        }
        if closed_told_supers.contains_key(b_full) {
            // A satisfiable class other than `b` is subsumed by a closed
            // enumeration class: fail closed to the two-run sandwich.
            return false;
        }
        adj.entry(a_full).or_default().push(b_full);
    }
    fn reachable<'a>(adj: &HashMap<&'a str, Vec<&'a str>>, starts: &[&'a str]) -> HashSet<&'a str> {
        let mut seen: HashSet<&'a str> = HashSet::new();
        let mut stack: Vec<&'a str> = Vec::new();
        for &s in starts {
            if seen.insert(s) {
                stack.push(s);
            }
        }
        while let Some(u) = stack.pop() {
            if let Some(nexts) = adj.get(u) {
                for &v in nexts {
                    if seen.insert(v) {
                        stack.push(v);
                    }
                }
            }
        }
        seen
    }
    for (enum_cls, told_supers) in closed_told_supers {
        let mut inferred = reachable(&adj, &[enum_cls.as_str()]);
        inferred.remove(enum_cls.as_str());
        if inferred.is_empty() {
            continue;
        }
        let valid_told: Vec<&str> = told_supers
            .iter()
            .map(String::as_str)
            .filter(|&p| {
                Some(p) != fresh_class
                    && p != OWL_THING
                    && p != OWL_NOTHING
                    && !closed_told_supers.contains_key(p)
                    && !unsat.contains(p)
            })
            .collect();
        let allowed = reachable(&adj, &valid_told);
        if !inferred.is_subset(&allowed) {
            return false;
        }
    }
    true
}

/// Exact preorder equivalence of two consistent classifications (ignoring
/// reflexive pairs, trivial `C <= owl:Thing` pairs, and pairs whose subject is
/// unsatisfiable, while preserving top-equivalent pairs `owl:Thing <= C`).
fn same_taxonomy_closure<'a>(weak: &'a Classification, strong: &'a Classification) -> bool {
    const OWL_THING: &str = "http://www.w3.org/2002/07/owl#Thing";
    fn collect_edges<'a>(
        cls: &'a Classification,
        unsat: &HashSet<&str>,
    ) -> HashSet<(&'a str, &'a str)> {
        cls.subsumptions
            .iter()
            .filter_map(|[a, b]| {
                let (a, b) = (a.as_str(), b.as_str());
                if a == b || b == OWL_THING || unsat.contains(a) {
                    None
                } else {
                    Some((a, b))
                }
            })
            .collect()
    }
    fn build_adj<'a>(edges: &HashSet<(&'a str, &'a str)>) -> HashMap<&'a str, Vec<&'a str>> {
        let mut adj: HashMap<&'a str, Vec<&'a str>> = HashMap::new();
        for &(a, b) in edges {
            adj.entry(a).or_default().push(b);
        }
        adj
    }
    fn subset_of_closure<'a>(
        missing: Vec<(&'a str, &'a str)>,
        adj: &HashMap<&'a str, Vec<&'a str>>,
    ) -> bool {
        let mut by_src: HashMap<&'a str, Vec<&'a str>> = HashMap::new();
        for (a, b) in missing {
            by_src.entry(a).or_default().push(b);
        }
        for (src, targets) in by_src {
            let mut visited: HashSet<&'a str> = HashSet::new();
            let mut stack: Vec<&'a str> = vec![src];
            visited.insert(src);
            while let Some(u) = stack.pop() {
                if let Some(nexts) = adj.get(u) {
                    for &v in nexts {
                        if visited.insert(v) {
                            stack.push(v);
                        }
                    }
                }
            }
            if !targets.iter().all(|t| visited.contains(t)) {
                return false;
            }
        }
        true
    }

    if !weak.consistent || !strong.consistent {
        return false;
    }
    let unsat_w: HashSet<&str> = weak.unsatisfiable.iter().map(String::as_str).collect();
    let unsat_s: HashSet<&str> = strong.unsatisfiable.iter().map(String::as_str).collect();
    if unsat_w != unsat_s {
        return false;
    }
    let edges_w = collect_edges(weak, &unsat_w);
    let edges_s = collect_edges(strong, &unsat_s);
    if edges_w == edges_s {
        return true;
    }
    let only_s: Vec<(&str, &str)> = edges_s.difference(&edges_w).copied().collect();
    if !only_s.is_empty() && !subset_of_closure(only_s, &build_adj(&edges_w)) {
        return false;
    }
    let only_w: Vec<(&str, &str)> = edges_w.difference(&edges_s).copied().collect();
    if !only_w.is_empty() && !subset_of_closure(only_w, &build_adj(&edges_s)) {
        return false;
    }
    true
}

thread_local! {
    /// Set while a classification runs on the output of
    /// `strict_source_rewrites`, so nested calls do not scan it again.
    static STRICT_REWRITES_DONE: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
}

struct StrictRewritesDone;

impl StrictRewritesDone {
    fn enter() -> Self {
        STRICT_REWRITES_DONE.with(|depth| depth.set(depth.get() + 1));
        StrictRewritesDone
    }
}

impl Drop for StrictRewritesDone {
    fn drop(&mut self) {
        STRICT_REWRITES_DONE.with(|depth| depth.set(depth.get().saturating_sub(1)));
    }
}

/// The exact source rewrites of `classify` and `explain` without `--lenient`
/// (issue #14): value-blind data property assertions and, under
/// `--unknown-datatypes=free`, datatypes outside the OWL 2 datatype map.
/// `None` when nothing applies or the rewrites are not requested.
fn strict_source_rewrites(source: &str) -> Option<(String, Vec<String>)> {
    // `classify` and `explain` ask for the full repair and get both
    // rewrites. The modes that print more than the class taxonomy
    // (`--realize`, `--values`, ...) ask for missing declarations only: they
    // keep every assertion and every OWL 2 range, and get the one rewrite
    // that keeps every model-level answer, an unknown datatype in weakening
    // positions read as `rdfs:Literal` (`free_datatypes::encode_ranges`).
    // Sessions ask for neither and get none.
    let full = crate::frontend::conformance::tolerate::full_repair();
    if !(full || crate::frontend::conformance::tolerate::declare_missing())
        || crate::frontend::lenient::enabled()
        || std::env::var_os("KM_NO_STRICT_SOURCE_REWRITES").is_some()
        || std::env::var_os("KM_EXPORT_MODEL_ACTIVE").is_some()
        || STRICT_REWRITES_DONE.with(|depth| depth.get() > 0)
        || crate::tableau::ht_lean_certification_requested()
        || rules_route_first_requested(|key| std::env::var_os(key))
        || std::env::var_os("KM_NATIVE_BRIDGE_RULES").is_some()
    {
        return None;
    }
    let mut text: Option<String> = None;
    let mut notes = Vec::new();
    // The assertions are rewritten for the automatic schedule and for the
    // named hypertableau routes, which otherwise decline them. Another named
    // route keeps the assertions as written, as in 2.1.4: the consequence-based
    // routes answer a class taxonomy with data property assertions but decline
    // the class assertions the rewrite would put in their place.
    let rewrite_assertions = match std::env::var("KM_ROUTE")
        .ok()
        .and_then(|name| name.parse::<crate::routing::Route>().ok())
    {
        None
        | Some(crate::routing::Route::Auto)
        | Some(crate::routing::Route::HtBridge)
        | Some(crate::routing::Route::CertifiedNominals) => true,
        Some(_) => false,
    };
    if full && rewrite_assertions {
        if let Some(rewritten) = crate::frontend::idle_data_properties::value_blind(source) {
            text = Some(rewritten);
        }
    }
    if crate::frontend::conformance::unknown_datatypes_free() {
        let freed = if full {
            crate::frontend::free_datatypes::encode(text.as_deref().unwrap_or(source), &mut notes)
        } else {
            crate::frontend::free_datatypes::encode_ranges(source, &mut notes)
        };
        if freed.is_some() {
            text = freed;
        }
    }
    text.map(|text| (text, notes))
}

fn classify_with_evidence_inner(
    initial_cfg: &Config,
    ont: &Path,
    retain_grouped_output: bool,
) -> Result<ClassificationEvidence, OrchestrateError> {
    // One unified synthetic-entity scope per top-level classification; nested
    // rewrite/probe calls inherit the caller's active scope automatically.
    let _synth_root = crate::frontend::synthetic::enter_root_if_needed();
    // Previous race arms have joined before their classification returns.
    // Sequential library calls (including explanation deletion) must not inherit
    // the winning race's cancellation of its losing workers.
    engine_run::reset_cancel();
    // Validate the original source before any rule compilation, projection,
    // route selection, or consistency shortcut can erase invalid literals.
    // A registered rewrite (`TrustedRewrite`) is the orchestrator's own
    // conformance-preserving rewrite of a source this classification already
    // validated; re-validating it only repeats that check.
    {
        let prepared_input = input::prepare_for_reasoning(ont)?;
        let source = std::fs::read_to_string(prepared_input.path())?;
        if !is_trusted_rewrite(ont) && crate::frontend::lenient::enabled() {
            let _lenient_env_guard = crate::routing::EnvironmentGuard::capture();
            let (rewritten_text, mut notes) = crate::frontend::lenient::rewrite_source(&source)
                .map_err(OrchestrateError::from_conformance)?;
            if prepared_input.dropped_annotations() > 0 {
                notes.insert(
                    0,
                    format!(
                        "ignored {} annotation(s) with invalid IRI, language tag, or blank-node ID during OWL conversion",
                        prepared_input.dropped_annotations()
                    ),
                );
            }
            crate::frontend::lenient::record_published_notes(notes);
            if let std::borrow::Cow::Owned(rewritten_text) = rewritten_text {
                if crate::frontend::conformance::has_imports(&rewritten_text)
                    .map_err(OrchestrateError::from_conformance)?
                {
                    return Err(OrchestrateError::OutOfFragment(
                        "cannot validate or reason over unresolved owl:imports; provide a self-contained ontology with its complete import closure".into(),
                    ));
                }
                crate::frontend::conformance::check_source(&rewritten_text)
                    .map_err(OrchestrateError::from_conformance)?;
                let rewritten = tmpfile::TempPath::new("-lenient.ofn");
                std::fs::write(rewritten.path(), rewritten_text)?;
                let _trusted = TrustedRewrite::register(rewritten.path());
                timing_mark("lenient source rewritten");
                return classify_with_evidence_mode(
                    initial_cfg,
                    rewritten.path(),
                    retain_grouped_output,
                );
            }
        }
        if is_trusted_rewrite(ont) {
            timing_mark("trusted rewrite: source re-validation skipped");
        } else {
            if crate::frontend::conformance::has_imports(&source).map_err(OrchestrateError::from_conformance)? {
                return Err(OrchestrateError::OutOfFragment(
                    "cannot validate or reason over unresolved owl:imports; provide a self-contained ontology with its complete import closure".into()));
            }
            crate::frontend::conformance::check_source(
                &source,
            ).map_err(OrchestrateError::from_conformance)?;
        }
        // The `classify` and `explain` commands without `--lenient`
        // (issue #14). Two exact rewrites of the class taxonomy that the
        // tolerant mode applies in its step 6b ran only there, so the same
        // ontology took another route, or none, without the flag:
        // * data property assertions whose value cannot matter
        //   (`idle_data_properties::value_blind`) kept an ontology whose
        //   only assertions are such metadata on the nominal routes, where
        //   the hypertableau declined it;
        // * under `--unknown-datatypes=free`, a datatype outside the
        //   OWL 2 datatype map in positions where a larger datatype
        //   weakens the axiom is `rdfs:Literal` (`free_datatypes`), and
        //   was left as a symbol no tableau gate admits.
        // Both keep consistency, unsatisfiable classes and subsumptions
        // (proofs at the two functions). They run here, on the validated
        // source and before any route is chosen, so the named hypertableau
        // routes see the same ontology as the automatic schedule (see
        // `strict_source_rewrites` for the other named routes). The extended modes (`--realize`, `--values`, ...)
        // do not ask for the full repair and keep every assertion; a model
        // export and a certificate request keep the exact source.
        // `KM_NO_STRICT_SOURCE_REWRITES` restores 2.1.4.
        if let Some((rewritten_text, notes)) = strict_source_rewrites(&source) {
            crate::frontend::lenient::record_published_notes(notes);
            let rewritten = tmpfile::TempPath::new("-strict-rewrites.ofn");
            std::fs::write(rewritten.path(), rewritten_text)?;
            let _trusted = TrustedRewrite::register(rewritten.path());
            let _done = StrictRewritesDone::enter();
            timing_mark("strict source rewritten (value-blind assertions, free datatypes)");
            return classify_with_evidence_mode(initial_cfg, rewritten.path(), retain_grouped_output);
        }
        // OWL/XML, RDF/XML and Turtle input was converted to functional
        // syntax above, and that conversion has just been validated. Every
        // later source decision (rule reductions, the data-source and
        // symbolic candidates, the ABox quotients) reads its input file as
        // functional syntax, so continue with the converted copy: the same
        // ontology then takes the same route whatever its syntax (issue #7).
        // Re-enter at this depth, so depth-gated decisions see no difference.
        if let Some(converted) = prepared_input.converted_path() {
            let _trusted = TrustedRewrite::register(converted);
            timing_mark("converted input continues as functional syntax");
            return classify_with_evidence_inner(initial_cfg, converted, retain_grouped_output);
        }
        // Every input, including independently generated trusted rewrites,
        // reaches probes only after semantic builtin aliases are canonical.
        // The registration proves a rewrite of the validated original source;
        // it never authorizes trusting a user-controlled marker or path.
        if let std::borrow::Cow::Owned(canonical) =
            crate::frontend::builtin_aliases::canonicalize(&source)
                .map_err(OrchestrateError::from_conformance)?
        {
            let rewritten = tmpfile::TempPath::new("-builtin-iris.ofn");
            std::fs::write(rewritten.path(), canonical)?;
            let _trusted = TrustedRewrite::register(rewritten.path());
            timing_mark("builtin IRI aliases canonicalized");
            return classify_with_evidence_mode(initial_cfg, rewritten.path(), retain_grouped_output);
        }
        // An OWL 2 key is the DL-safe rule it denotes (`frontend::has_key`).
        // Rewrite it before any source gate, so the rule reductions, the
        // router and the rule routes all see one rule, exactly as if the
        // source had spelled it. The rewrite copies source expressions
        // verbatim and adds only rule variables in a reserved namespace.
        if let std::borrow::Cow::Owned(keyed) = crate::frontend::has_key::encode(&source)
            .map_err(OrchestrateError::OutOfFragment)?
        {
            let rewritten = tmpfile::TempPath::new("-has-key-rules.ofn");
            std::fs::write(rewritten.path(), keyed)?;
            let _trusted = TrustedRewrite::register(rewritten.path());
            timing_mark("keys rewritten as DL-safe rules");
            let export_was_active = std::env::var_os("KM_EXPORT_MODEL_ACTIVE").is_some();
            if export_was_active {
                std::env::remove_var("KM_EXPORT_MODEL_ACTIVE");
            }
            let res = classify_with_evidence_mode(initial_cfg, rewritten.path(), retain_grouped_output);
            if export_was_active {
                std::env::set_var("KM_EXPORT_MODEL_ACTIVE", "1");
                if let Ok(ref ev) = res {
                    if !ev.classification.consistent {
                        model_export::record_inconsistent();
                    } else {
                        model_export::record_declined("HasKey axioms are outside the model export fragment".into());
                    }
                }
            }
            return res;
        }
        // Rules over data values become their instances over the asserted
        // values where no axiom can force another value
        // (`frontend::data_rule_tables`). The result has ordinary rules only.
        if let std::borrow::Cow::Owned(rules) = crate::frontend::data_rule_tables::encode(&source)
            .map_err(OrchestrateError::OutOfFragment)?
        {
            let rewritten = tmpfile::TempPath::new("-data-rule-tables.ofn");
            std::fs::write(rewritten.path(), rules)?;
            let _trusted = TrustedRewrite::register(rewritten.path());
            timing_mark("rules over data values rewritten as instances");
            let export_was_active = std::env::var_os("KM_EXPORT_MODEL_ACTIVE").is_some();
            if export_was_active {
                std::env::remove_var("KM_EXPORT_MODEL_ACTIVE");
            }
            let evidence = classify_with_evidence_mode(initial_cfg, rewritten.path(), retain_grouped_output)?;
            if export_was_active {
                std::env::set_var("KM_EXPORT_MODEL_ACTIVE", "1");
                if !evidence.classification.consistent {
                    model_export::record_inconsistent();
                } else {
                    model_export::record_declined("DL-safe SWRL rules are outside the model export fragment".into());
                }
            }
            return Ok(evidence);
        }
        // Independent parts of a rule body become rules of their own
        // (`frontend::rule_components`).
        // Only on the automatic schedule: a named route gets the rules as
        // written.
        let schedule_is_automatic = std::env::var("KM_ROUTE")
            .map(|route| route.is_empty() || route == crate::routing::Route::Auto.as_str())
            .unwrap_or(true);
        let skip_idle_rewrites_pre = crate::tableau::ht_lean_certification_requested()
            || rules_route_first_requested(|key| std::env::var_os(key));
        let parts = if schedule_is_automatic {
            crate::frontend::rule_components::encode_tracked(&source)
                .map_err(OrchestrateError::OutOfFragment)?
        } else {
            None
        };
        if let Some(encoded) = parts {
            // Splitting an independent body part into its own rule `part -> F(a0)`
            // can separate an inhabited component from an uninhabited sibling that
            // made the unsplit rule idle. Before splitting, check whether
            // `idle_rules` already proves every unsplit rule idle.
            if !skip_idle_rewrites_pre {
                let mut tried_pre: Option<String> = None;
                for prefer_classes in [false, true] {
                    let Some((rule_free, fresh_class)) =
                        crate::frontend::idle_rules::encode_with_tracked(&source, prefer_classes)
                    else {
                        break;
                    };
                    if tried_pre.as_deref() == Some(rule_free.as_str()) {
                        break;
                    }
                    tried_pre = Some(rule_free.clone());
                    let rewritten = tmpfile::TempPath::new("-idle-rules-pre.ofn");
                    if let Some(copy) = std::env::var_os("KM_IDLE_RULE_DUMP") {
                        std::fs::write(copy, &rule_free)?;
                    }
                    std::fs::write(rewritten.path(), rule_free)?;
                    let _trusted = TrustedRewrite::register(rewritten.path());
                    let _fresh_guard =
                        crate::frontend::synthetic::enter_fresh_classes(fresh_class.iter());
                    let export_was_active = std::env::var_os("KM_EXPORT_MODEL_ACTIVE").is_some();
                    let counters = PublicationCounters::capture();
                    let attempt = {
                        let _probe_environment = crate::routing::EnvironmentGuard::capture();
                        if export_was_active {
                            std::env::remove_var("KM_EXPORT_MODEL_ACTIVE");
                        }
                        std::env::set_var("KM_NO_INERT_ROLE_ABOX_PROBES", "1");
                        classify_with_evidence_mode(initial_cfg, rewritten.path(), false)
                    };
                    match attempt {
                        Ok(mut evidence)
                            if evidence.classification.consistent
                                && evidence.classification.dropped == 0
                                && evidence.classification.approximate.is_none()
                                && PublicationCounters::capture().omitted() == counters.omitted() =>
                        {
                            timing_mark("idle rules: rule-free source classified before rule parts");
                            if export_was_active {
                                model_export::record_declined(
                                    "DL-safe SWRL rules are outside the model export fragment"
                                        .into(),
                                );
                            }
                            debug_assert!(evidence.grouped_subsumptions.is_none());
                            let fresh = |name: &str| fresh_class.as_deref() == Some(name);
                            strip_fresh_classes(&mut evidence.classification, fresh);
                            evidence.grouped_subsumptions = None;
                            return Ok(evidence);
                        }
                        Ok(evidence) if !evidence.classification.consistent => counters.restore(),
                        _ => {
                            counters.restore();
                            break;
                        }
                    }
                }
            }
            let rewritten = tmpfile::TempPath::new("-rule-parts.ofn");
            std::fs::write(rewritten.path(), encoded.text)?;
            let _trusted = TrustedRewrite::register(rewritten.path());
            let _part_guard =
                crate::frontend::synthetic::enter_rule_part_classes(&encoded.fresh_classes);
            timing_mark("independent rule body parts split");
            let export_was_active = std::env::var_os("KM_EXPORT_MODEL_ACTIVE").is_some();
            if export_was_active {
                std::env::remove_var("KM_EXPORT_MODEL_ACTIVE");
            }
            // The flat answer: only the exact fresh classes introduced in this
            // run are contracted and filtered from it below.
            let mut evidence = classify_with_evidence_mode(initial_cfg, rewritten.path(), false)?;
            if export_was_active {
                std::env::set_var("KM_EXPORT_MODEL_ACTIVE", "1");
                if !evidence.classification.consistent {
                    model_export::record_inconsistent();
                } else {
                    model_export::record_declined("DL-safe SWRL rules are outside the model export fragment".into());
                }
            }
            debug_assert!(evidence.grouped_subsumptions.is_none());
            let fresh = |name: &str| encoded.fresh_classes.contains(name);
            strip_fresh_classes(&mut evidence.classification, fresh);
            evidence.grouped_subsumptions = None;
            return Ok(evidence);
        }
        // W8: a lone data variable of a rule body is a data restriction
        // (`frontend::rule_data_atoms`), rewritten before the rule gates too.
        if let Some(encoded) = crate::frontend::rule_data_atoms::encode_tracked(&source)
            .map_err(OrchestrateError::OutOfFragment)?
        {
            let rewritten = tmpfile::TempPath::new("-rule-data-atoms.ofn");
            std::fs::write(rewritten.path(), encoded.text)?;
            let _trusted = TrustedRewrite::register(rewritten.path());
            let _fresh_guard =
                crate::frontend::synthetic::enter_fresh_classes(&encoded.fresh_classes);
            timing_mark("rule data variables rewritten as data restrictions");
            let export_was_active = std::env::var_os("KM_EXPORT_MODEL_ACTIVE").is_some();
            if export_was_active {
                std::env::remove_var("KM_EXPORT_MODEL_ACTIVE");
            }
            // The flat answer: only the exact fresh classes introduced in this
            // run are contracted and stripped below.
            let mut evidence = classify_with_evidence_mode(initial_cfg, rewritten.path(), false)?;
            if export_was_active {
                std::env::set_var("KM_EXPORT_MODEL_ACTIVE", "1");
                if !evidence.classification.consistent {
                    model_export::record_inconsistent();
                } else {
                    model_export::record_declined("DL-safe SWRL rules are outside the model export fragment".into());
                }
            }
            debug_assert!(evidence.grouped_subsumptions.is_none());
            let fresh = |name: &str| encoded.fresh_classes.contains(name);
            strip_fresh_classes(&mut evidence.classification, fresh);
            // The grouped form would still name the fresh classes.
            evidence.grouped_subsumptions = None;
            return Ok(evidence);
        }
        // Skip idle property/data rewrites and idle-rule shortcuts when HT
        // certification or the certified rules route (`KM_RULES_ROUTE_FIRST`,
        // `KM_RULES_LEAN_CERT`, `KM_RULES_INERT_CERT`, etc.) is requested so
        // the rules worker and any certificate checker see the exact source
        // axioms unchanged.
        let skip_idle_rewrites = crate::tableau::ht_lean_certification_requested()
            || rules_route_first_requested(|key| std::env::var_os(key))
            || std::env::var_os("KM_NATIVE_BRIDGE_RULES").is_some();
        // Unconstrained `rdfs:Literal`-only data properties (`existence_only`)
        // and positive-only object properties (`idle_object_properties`) run
        // in memory before `idle_rules`, removing inert data/object roles
        // without intermediate disk round-trips or redundant full-file scans.
        let mut source = source;
        let mut existence_fresh_classes: std::collections::BTreeSet<String> = Default::default();
        let mut source_rewritten = false;
        if schedule_is_automatic
            && std::env::var_os("KM_EXPORT_MODEL_ACTIVE").is_none()
            && !skip_idle_rewrites
        {
            if let Some(rewritten_src) =
                crate::frontend::idle_data_properties::encode_vacuous(&source)
            {
                source = rewritten_src;
                source_rewritten = true;
                timing_mark("idle data properties removed");
            }
            if let Some((rewritten_src, fresh_classes)) =
                crate::frontend::idle_data_properties::existence_only_tracked(&source)
            {
                source = rewritten_src;
                existence_fresh_classes.extend(fresh_classes);
                source_rewritten = true;
                timing_mark("existence-only data properties rewritten as classes");
            }
            if let Some((rewritten_src, fresh_classes)) =
                crate::frontend::idle_data_properties::isolated_cardinality_tracked(&source)
            {
                source = rewritten_src;
                existence_fresh_classes.extend(fresh_classes);
                source_rewritten = true;
                timing_mark("isolated-cardinality data properties rewritten as threshold classes");
            }
            if let Some((rewritten_src, fresh_classes)) =
                crate::frontend::private_data_expr::encode_tracked(&source)
            {
                source = rewritten_src;
                existence_fresh_classes.extend(fresh_classes);
                source_rewritten = true;
                timing_mark("private unknown-datatype expressions rewritten as classes");
            }
            while let Some((rewritten_src, removed_class_axiom)) =
                crate::frontend::idle_object_properties::encode_report(&source)
            {
                source = rewritten_src;
                source_rewritten = true;
                timing_mark("idle object properties removed");
                if !removed_class_axiom {
                    break;
                }
                if let Some((edp_src, fresh_classes)) =
                    crate::frontend::idle_data_properties::existence_only_tracked(&source)
                {
                    source = edp_src;
                    existence_fresh_classes.extend(fresh_classes);
                    timing_mark("existence-only data properties rewritten as classes");
                }
                if let Some((ic_src, fresh_classes)) =
                    crate::frontend::idle_data_properties::isolated_cardinality_tracked(&source)
                {
                    source = ic_src;
                    existence_fresh_classes.extend(fresh_classes);
                    timing_mark("isolated-cardinality data properties rewritten as threshold classes");
                }
                if let Some((pde_src, fresh_classes)) =
                    crate::frontend::private_data_expr::encode_tracked(&source)
                {
                    source = pde_src;
                    existence_fresh_classes.extend(fresh_classes);
                    timing_mark("private unknown-datatype expressions rewritten as classes");
                }
            }
        }
        let _existence_fresh_guard = if !existence_fresh_classes.is_empty() {
            Some(crate::frontend::synthetic::enter_fresh_classes(
                &existence_fresh_classes,
            ))
        } else {
            None
        };
        let finish_with_existence_strip =
            |mut evidence: ClassificationEvidence| -> ClassificationEvidence {
                if !existence_fresh_classes.is_empty() {
                    debug_assert!(evidence.grouped_subsumptions.is_none());
                    let fresh = |name: &str| existence_fresh_classes.contains(name);
                    strip_fresh_classes(&mut evidence.classification, fresh);
                    evidence.grouped_subsumptions = None;
                }
                evidence
            };
        // If rules read data values, give `data_rule_tables` a second chance
        // on the rewritten source (removing an `ObjectHasValue` or rewriting an
        // unrelated existence-only data property can make `data_rule_tables`
        // applicable).
        if source_rewritten && has_builtin_or_data_rule_atom(&source) {
            let rewritten = tmpfile::TempPath::new("-idle-props.ofn");
            std::fs::write(rewritten.path(), &source)?;
            let _trusted = TrustedRewrite::register(rewritten.path());
            let evidence = classify_with_evidence_mode(
                initial_cfg,
                rewritten.path(),
                retain_grouped_output && existence_fresh_classes.is_empty(),
            )?;
            return Ok(finish_with_existence_strip(evidence));
        }
        // Rules that cannot fire (`frontend::idle_rules`). Only a consistent
        // answer with every axiom is one of the source.
        // An inconsistent rewrite says nothing; the second choice of atoms
        // (class atoms first) is then tried once.
        // Skip all idle-rule shortcuts when HT certification or the certified
        // rules route (`KM_RULES_ROUTE_FIRST`, `KM_RULES_LEAN_CERT`,
        // `KM_RULES_INERT_CERT`, etc.) is requested so the rules worker and
        // its certificates are not bypassed.
        let skip_idle_rules = skip_idle_rewrites;
        // When rules contain data/built-in atoms (or lenient step 6b did not
        // run), `free_datatypes::encode` had to leave unknown-datatype
        // assertions alone while rules were present. Once `idle_rules` strips
        // all rules to build a rule-free ontology (`S` or `O \ R`), applying
        // exact W7 free-datatype rewriting preserves satisfiability and class
        // taxonomy on that rule-free ontology without adding overhead to
        // ontologies that have no data/built-in rule atoms.
        let apply_rule_free_datatypes = crate::frontend::conformance::unknown_datatypes_free()
            && crate::frontend::conformance::tolerate::full_repair()
            && std::env::var_os("KM_NO_FREE_DATATYPE_REWRITE").is_none()
            && (!crate::frontend::lenient::enabled()
                || source.contains("DataPropertyAtom")
                || source.contains("BuiltInAtom"));
        let mut tried: Option<String> = None;
        let mut single_run_idle_attempted = false;
        for prefer_classes in [false, true] {
            if !schedule_is_automatic || skip_idle_rules {
                break;
            }
            let Some((rule_free, fresh_class)) =
                crate::frontend::idle_rules::encode_with_tracked(&source, prefer_classes)
            else {
                break;
            };
            single_run_idle_attempted = true;
            if tried.as_deref() == Some(rule_free.as_str()) {
                break;
            }
            tried = Some(rule_free.clone());
            let export_was_active = std::env::var_os("KM_EXPORT_MODEL_ACTIVE").is_some();
            let mut free_notes = Vec::new();
            let rule_free = if apply_rule_free_datatypes && !export_was_active {
                crate::frontend::free_datatypes::encode(&rule_free, &mut free_notes)
                    .unwrap_or(rule_free)
            } else {
                rule_free
            };
            let rewritten = tmpfile::TempPath::new("-idle-rules.ofn");
            if let Some(copy) = std::env::var_os("KM_IDLE_RULE_DUMP") {
                std::fs::write(copy, &rule_free)?;
            }
            std::fs::write(rewritten.path(), rule_free)?;
            let _trusted = TrustedRewrite::register(rewritten.path());
            let _fresh_guard = crate::frontend::synthetic::enter_fresh_classes(fresh_class.iter());
            let counters = PublicationCounters::capture();
            let attempt = {
                let _probe_environment = crate::routing::EnvironmentGuard::capture();
                if export_was_active {
                    std::env::remove_var("KM_EXPORT_MODEL_ACTIVE");
                }
                std::env::set_var("KM_NO_INERT_ROLE_ABOX_PROBES", "1");
                classify_with_evidence_mode(initial_cfg, rewritten.path(), false)
            };
            match attempt {
                Ok(mut evidence)
                    if evidence.classification.consistent
                        && evidence.classification.dropped == 0
                        && evidence.classification.approximate.is_none()
                        && PublicationCounters::capture().omitted() == counters.omitted() =>
                {
                    timing_mark("idle rules: rule-free source classified");
                    crate::frontend::lenient::record_published_notes(free_notes);
                    if export_was_active {
                        model_export::record_declined("DL-safe SWRL rules are outside the model export fragment".into());
                    }
                    debug_assert!(evidence.grouped_subsumptions.is_none());
                    let fresh = |name: &str| fresh_class.as_deref() == Some(name);
                    strip_fresh_classes(&mut evidence.classification, fresh);
                    evidence.grouped_subsumptions = None;
                    return Ok(finish_with_existence_strip(evidence));
                }
                Ok(evidence) if !evidence.classification.consistent => counters.restore(),
                _ => {
                    counters.restore();
                    break;
                }
            }
        }
        // Single-run exactness when every nominal in `source` is either a
        // closed enumeration eliminated from rule-free `S` under lenient full
        // repair or occurs exclusively on the RHS of `SubClassOf(Y, E)` for a
        // pure leaf class `Y` (verified by `closed_enumerations_exact_in_strong`;
        // fails closed to the two-run sandwich while caching the exact strong
        // classification so falling through never repeats `S`).
        let mut cached_strong_classifications: Vec<(String, bool, Classification)> = Vec::new();
        if schedule_is_automatic
            && !single_run_idle_attempted
            && !skip_idle_rules
            && (source.contains("ObjectOneOf") || source.contains("ObjectHasValue"))
        {
            let apply_closed_enums = crate::frontend::lenient::enabled()
                && crate::frontend::conformance::tolerate::full_repair();
            let mut tried_closed: Option<String> = None;
            for prefer_classes in [false, true] {
                let Some((strong_src, fresh_class)) =
                    crate::frontend::idle_rules::encode_with_closed_enums_tracked(
                        &source,
                        prefer_classes,
                    )
                else {
                    break;
                };
                if tried_closed.as_deref() == Some(strong_src.as_str()) {
                    break;
                }
                tried_closed = Some(strong_src.clone());
                let export_was_active = std::env::var_os("KM_EXPORT_MODEL_ACTIVE").is_some();
                let mut free_notes = Vec::new();
                let strong_src = if apply_rule_free_datatypes && !export_was_active {
                    crate::frontend::free_datatypes::encode(&strong_src, &mut free_notes)
                        .unwrap_or(strong_src)
                } else {
                    strong_src
                };
                let (candidate_src, mut guarded_told_supers, closed_removed, all_closed) =
                    if apply_closed_enums && strong_src.contains("ObjectOneOf") {
                        match crate::frontend::closed_enumerations::encode_tracked(&strong_src) {
                            Some(closed) => (
                                closed.text,
                                closed.closed_told_supers,
                                true,
                                closed.all_enumerations_closed,
                            ),
                            None => (strong_src.clone(), BTreeMap::new(), false, false),
                        }
                    } else {
                        (strong_src.clone(), BTreeMap::new(), false, false)
                    };
                if !all_closed || candidate_src.contains("ObjectHasValue") {
                    let Some(leaf_told_supers) =
                        crate::frontend::idle_rules::leaf_nominal_subclasses(&candidate_src)
                    else {
                        break;
                    };
                    for (cls, supers) in leaf_told_supers {
                        let entry = guarded_told_supers.entry(cls).or_default();
                        for sup in supers {
                            if !entry.contains(&sup) {
                                entry.push(sup);
                            }
                        }
                    }
                }
                let rewritten = tmpfile::TempPath::new("-idle-rules-closed.ofn");
                std::fs::write(rewritten.path(), &candidate_src)?;
                let _trusted = TrustedRewrite::register(rewritten.path());
                let _fresh_guard =
                    crate::frontend::synthetic::enter_fresh_classes(fresh_class.iter());
                let counters = PublicationCounters::capture();
                let attempt = {
                    let _probe_environment = crate::routing::EnvironmentGuard::capture();
                    if export_was_active {
                        std::env::remove_var("KM_EXPORT_MODEL_ACTIVE");
                    }
                    std::env::set_var("KM_NO_INERT_ROLE_ABOX_PROBES", "1");
                    if closed_removed {
                        std::env::set_var("KM_SOURCE_DATA_OR_ENUMERATIONS_REMOVED", "1");
                    }
                    classify_with_evidence_mode(initial_cfg, rewritten.path(), false)
                };
                match attempt {
                    Ok(mut evidence)
                        if evidence.classification.consistent
                            && evidence.classification.dropped == 0
                            && evidence.classification.approximate.is_none()
                            && PublicationCounters::capture().omitted() == counters.omitted() =>
                    {
                        debug_assert!(evidence.grouped_subsumptions.is_none());
                        let fresh = |name: &str| fresh_class.as_deref() == Some(name);
                        strip_fresh_classes(&mut evidence.classification, fresh);
                        evidence.grouped_subsumptions = None;
                        if (fresh_class.is_none() && !closed_removed)
                            || closed_enumerations_exact_in_strong(
                                &evidence.classification,
                                &guarded_told_supers,
                                fresh_class.as_deref(),
                            )
                        {
                            timing_mark(
                                "idle rules (closed-enums): single-run exact taxonomy verified",
                            );
                            crate::frontend::lenient::record_published_notes(free_notes);
                            if export_was_active {
                                model_export::record_declined(
                                    "DL-safe SWRL rules are outside the model export fragment"
                                        .into(),
                                );
                            }
                            return Ok(finish_with_existence_strip(evidence));
                        }
                        cached_strong_classifications.push((
                            candidate_src,
                            closed_removed,
                            evidence.classification,
                        ));
                        counters.restore();
                        break;
                    }
                    Ok(evidence) if !evidence.classification.consistent => counters.restore(),
                    _ => {
                        counters.restore();
                        break;
                    }
                }
            }
        }
        // Nominal / `SameIndividual` / `topObjectProperty` sandwich check for
        // idle rules (`frontend::idle_rules::encode_sandwich`):
        //   Mod(S) <= Mod(O) <= Mod(O \ R).
        // If `O \ R` is inconsistent then `O` is inconsistent. Otherwise, when
        // both `O \ R` and `S` are consistent and exact and agree on every
        // unsatisfiable class and subsumption closure (after removing N), the
        // taxonomy of `O \ R` is provably the exact taxonomy of `O`.
        if schedule_is_automatic
            && !single_run_idle_attempted
            && !skip_idle_rules
        {
            if let Some((weak_src, strong0_src, fresh0_class)) =
                crate::frontend::idle_rules::encode_sandwich_tracked(&source, false)
            {
                let export_was_active = std::env::var_os("KM_EXPORT_MODEL_ACTIVE").is_some();
                let zero_named_individuals = weak_src == strong0_src;
                let apply_closed_enums = crate::frontend::lenient::enabled()
                    && crate::frontend::conformance::tolerate::full_repair();
                let mut weak_free_notes = Vec::new();
                let weak_src = if apply_rule_free_datatypes && !export_was_active {
                    crate::frontend::free_datatypes::encode(&weak_src, &mut weak_free_notes)
                        .unwrap_or(weak_src)
                } else {
                    weak_src
                };
                let (weak_src, weak_closed_removed) = if apply_closed_enums {
                    match crate::frontend::closed_enumerations::encode(&weak_src) {
                        Some(plain) => (plain, true),
                        None => (weak_src, false),
                    }
                } else {
                    (weak_src, false)
                };
                let weak_counters = PublicationCounters::capture();
                let weak_file = tmpfile::TempPath::new("-idle-rules-weak.ofn");
                std::fs::write(weak_file.path(), &weak_src)?;
                let _trusted_weak = TrustedRewrite::register(weak_file.path());
                let weak_attempt = {
                    let _probe_environment = crate::routing::EnvironmentGuard::capture();
                    if export_was_active {
                        std::env::remove_var("KM_EXPORT_MODEL_ACTIVE");
                    }
                    std::env::set_var("KM_NO_INERT_ROLE_ABOX_PROBES", "1");
                    if weak_closed_removed {
                        std::env::set_var("KM_SOURCE_DATA_OR_ENUMERATIONS_REMOVED", "1");
                    }
                    classify_with_evidence_mode(initial_cfg, weak_file.path(), false)
                };
                match weak_attempt {
                    Ok(weak_evidence)
                        if weak_evidence.classification.dropped == 0
                            && weak_evidence.classification.approximate.is_none()
                            && PublicationCounters::capture().omitted()
                                == weak_counters.omitted() =>
                    {
                        if !weak_evidence.classification.consistent {
                            timing_mark("idle rules sandwich: rule-free subset inconsistent");
                            crate::frontend::lenient::record_published_notes(weak_free_notes);
                            if export_was_active {
                                model_export::record_inconsistent();
                            }
                            return Ok(finish_with_existence_strip(weak_evidence));
                        }
                        if zero_named_individuals {
                            timing_mark("idle rules sandwich: zero named individuals");
                            crate::frontend::lenient::record_published_notes(weak_free_notes);
                            if export_was_active {
                                model_export::record_declined(
                                    "DL-safe SWRL rules are outside the model export fragment"
                                        .into(),
                                );
                            }
                            return Ok(finish_with_existence_strip(weak_evidence));
                        }
                        let mut tried_strong: Option<String> = None;
                        for prefer_classes in [false, true] {
                            let (strong_src, fresh_class) = if !prefer_classes {
                                (strong0_src.clone(), fresh0_class.clone())
                            } else {
                                match crate::frontend::idle_rules::encode_sandwich_tracked(&source, true) {
                                    Some((_, s, f)) => (s, f),
                                    None => break,
                                }
                            };
                            if tried_strong.as_deref() == Some(strong_src.as_str()) {
                                break;
                            }
                            tried_strong = Some(strong_src.clone());
                            let strong_src = if apply_rule_free_datatypes && !export_was_active {
                                crate::frontend::free_datatypes::encode(&strong_src, &mut Vec::new())
                                    .unwrap_or(strong_src)
                            } else {
                                strong_src
                            };
                            let (strong_src, strong_closed_removed) = if apply_closed_enums {
                                match crate::frontend::closed_enumerations::encode(&strong_src) {
                                    Some(plain) => (plain, true),
                                    None => (strong_src, false),
                                }
                            } else {
                                (strong_src, false)
                            };
                            if let Some((_, _, cached_cls)) = cached_strong_classifications
                                .iter()
                                .find(|(src, closed_flag, _)| {
                                    *closed_flag == strong_closed_removed && *src == strong_src
                                })
                            {
                                if same_taxonomy_closure(&weak_evidence.classification, cached_cls)
                                {
                                    timing_mark("idle rules sandwich: exact taxonomy verified (cached strong)");
                                    crate::frontend::lenient::record_published_notes(weak_free_notes);
                                    if export_was_active {
                                        model_export::record_declined(
                                            "DL-safe SWRL rules are outside the model export fragment"
                                                .into(),
                                        );
                                    }
                                    return Ok(finish_with_existence_strip(weak_evidence));
                                }
                                continue;
                            }
                            let strong_file = tmpfile::TempPath::new("-idle-rules-strong.ofn");
                            std::fs::write(strong_file.path(), &strong_src)?;
                            let _trusted_strong = TrustedRewrite::register(strong_file.path());
                            let _fresh_guard =
                                crate::frontend::synthetic::enter_fresh_classes(fresh_class.iter());
                            let strong_counters = PublicationCounters::capture();
                            let strong_attempt = {
                                let _probe_environment =
                                    crate::routing::EnvironmentGuard::capture();
                                if export_was_active {
                                    std::env::remove_var("KM_EXPORT_MODEL_ACTIVE");
                                }
                                std::env::set_var("KM_NO_INERT_ROLE_ABOX_PROBES", "1");
                                if strong_closed_removed {
                                    std::env::set_var("KM_SOURCE_DATA_OR_ENUMERATIONS_REMOVED", "1");
                                }
                                classify_with_evidence_mode(
                                    initial_cfg,
                                    strong_file.path(),
                                    false,
                                )
                            };
                            match strong_attempt {
                                Ok(mut strong_evidence)
                                    if strong_evidence.classification.consistent
                                        && strong_evidence.classification.dropped == 0
                                        && strong_evidence.classification.approximate.is_none()
                                        && PublicationCounters::capture().omitted()
                                            == strong_counters.omitted() =>
                                {
                                    debug_assert!(strong_evidence.grouped_subsumptions.is_none());
                                    let fresh = |name: &str| fresh_class.as_deref() == Some(name);
                                    strip_fresh_classes(&mut strong_evidence.classification, fresh);
                                    if same_taxonomy_closure(
                                        &weak_evidence.classification,
                                        &strong_evidence.classification,
                                    ) {
                                        timing_mark(
                                            "idle rules sandwich: exact taxonomy verified",
                                        );
                                        crate::frontend::lenient::record_published_notes(weak_free_notes);
                                        if export_was_active {
                                            model_export::record_declined(
                                                "DL-safe SWRL rules are outside the model export fragment"
                                                    .into(),
                                            );
                                        }
                                        return Ok(finish_with_existence_strip(weak_evidence));
                                    }
                                    strong_counters.restore();
                                }
                                Ok(strong_evidence) if !strong_evidence.classification.consistent => {
                                    strong_counters.restore();
                                }
                                _ => {
                                    strong_counters.restore();
                                    break;
                                }
                            }
                        }
                        weak_counters.restore();
                    }
                    _ => weak_counters.restore(),
                }
            }
        }
        if source_rewritten {
            let rewritten = tmpfile::TempPath::new("-idle-props.ofn");
            std::fs::write(rewritten.path(), source)?;
            let _trusted = TrustedRewrite::register(rewritten.path());
            let evidence = classify_after_source_rewrites(
                initial_cfg,
                rewritten.path(),
                retain_grouped_output && existence_fresh_classes.is_empty(),
            )?;
            return Ok(finish_with_existence_strip(evidence));
        }
    }
    classify_after_source_rewrites(initial_cfg, ont, retain_grouped_output)
}

fn classify_after_source_rewrites(
    initial_cfg: &Config,
    ont: &Path,
    retain_grouped_output: bool,
) -> Result<ClassificationEvidence, OrchestrateError> {
    timing_mark("second source check done");
    if let Some(evidence) = horn_contexts::attempt(initial_cfg, ont)? {
        return Ok(evidence);
    }
    // Capture whether the caller explicitly disabled DL-safe rules BEFORE any
    // in-process frontend parse (`run_ofn_in_process` calls `route.apply_environment()`,
    // which sets `KM_NO_HT_RULES=1` for `Route::HtBridge`).
    let user_no_ht_rules = std::env::var_os("KM_NO_HT_RULES").is_some();
    let automatic_requested = std::env::var("KM_ROUTE")
        .map(|route| route == crate::routing::Route::Auto.as_str())
        .unwrap_or(false);
    let quotient_active = std::env::var_os("KM_POSITIVE_ABOX_QUOTIENT_ACTIVE").is_some();
    // Route selection changes process-wide KM_* keys because the frontend and
    // worker subprocesses share the established environment contract. Restore
    // them on every return path so repeated library calls route independently.
    let _environment_guard = crate::routing::EnvironmentGuard::capture();
    let project_data_abox = std::env::var_os("KM_DATA_ABOX_PROJECT").is_some();
    if std::env::var_os("KM_GROUND_RULE_SOURCE").is_some() || project_data_abox {
        if reference_force_enabled() {
            return Err(OrchestrateError::OutOfFragment("KM_REFERENCE_FORCE=1".into()));
        }
        if crate::tableau::ht_lean_certification_requested() {
            return Err(OrchestrateError::OutOfFragment(
                "ground-rule source cannot bypass requested runtime certification".into()));
        }
        let grounded = if let Some(cached) = data_source::take_cached_grounded(ont, project_data_abox) {
            cached
        } else {
            let source = std::fs::read_to_string(ont)?;
            if project_data_abox {
                crate::frontend::data_abox_projection::project(&source)
                    .map(|text| crate::frontend::ground_rule_source::GroundedRuleSource {
                        text,
                        source_rules: 0,
                        instances: 0,
                        private_classes: Default::default(),
                        private_individuals: Default::default(),
                        private_roles: Default::default(),
                    })
                    .map_err(OrchestrateError::OutOfFragment)?
            } else {
                crate::frontend::ground_rule_source::compile(&source, 100_000)
                    .map_err(OrchestrateError::OutOfFragment)?
            }
        };
        if std::env::var_os("KM_TIMING").is_some() {
            eprintln!("KM_TIMING ground-rule source: rules={} instances={}",
                grounded.source_rules, grounded.instances);
        }
        let decline_rules = !project_data_abox
            && grounded.source_rules > 0
            && std::env::var_os("KM_EXPORT_MODEL_ACTIVE").is_some();
        if decline_rules {
            std::env::remove_var("KM_EXPORT_MODEL_ACTIVE");
        }
        // Reparse the transformed source, including its generated assertions,
        // under the ordinary ABox coverage checks. No original counts are forged.
        let input = tmpfile::TempPath::new("-ground-rules.ofn");
        if let Some(copy) = std::env::var_os("KM_GROUND_RULE_DUMP") {
            std::fs::write(copy, &grounded.text)?;
        }
        std::fs::write(input.path(), grounded.text)?;
        let _trusted = TrustedRewrite::register(input.path());
        std::env::remove_var("KM_GROUND_RULE_SOURCE");
        std::env::remove_var("KM_DATA_ABOX_PROJECT");
        crate::routing::Route::HtBridge.apply_environment();
        // Freeze this explicit native bundle so frontend route normalization
        // does not clear its required nominal mode.
        std::env::set_var("KM_ROUTE", "manual");
        std::env::set_var("KM_NOMINALS", "1");
        // Native bridge selection retains the complete SameIndividual payload
        // and its complete-answer-or-defer admission checks.
        std::env::set_var("KM_HT_ONLY", "bridge");
        // Keep every compiled axiom and the active concept set. Restrict only
        // subject probes through the bridge's existing query adapter, and track
        // all generated ground-rule entities through the unified synthetic registry.
        let _ground_synth = crate::frontend::synthetic::enter_ground_rule(
            &grounded.private_classes,
            &grounded.private_individuals,
            &grounded.private_roles,
        );
        std::env::set_var("KM_GROUND_RULE_COMPILED", "1");
        if grounded.source_rules > 0 {
            std::env::set_var("KM_GROUND_RULE_HAS_RULES", "1");
        } else {
            std::env::remove_var("KM_GROUND_RULE_HAS_RULES");
        }
        // Consistency of the complete compiled ABox needs the benchmark's
        // native budget; the external supervisor still enforces its wall cap.
        std::env::set_var("KM_BRIDGE_PROBE_BUDGET_S", "180");
        let counters = PublicationCounters::capture();
        let mut evidence = match classify_with_evidence_mode(&initial_cfg.refresh_from_env(), input.path(), false) {
            Ok(evidence) => evidence,
            Err(_) if grounded.source_rules > 0
                && std::env::var_os("KM_NO_BRIDGE_OBJECT_GUARD").is_none()
                && std::env::var_os(crate::frontend::object_guard::ENV).is_none() =>
            {
                counters.restore();
                std::env::set_var(crate::frontend::object_guard::ENV, "1");
                // A second refusal is final. Handing the compiled source to
                // the automatic schedule instead was tried for 2.0.1 and
                // withdrawn: the schedule then runs the consequence-based
                // engine on a nominal-heavy source that the tableau does not
                // take, and small inputs ran without end.
                classify_with_evidence_mode(&initial_cfg.refresh_from_env(), input.path(), false)?
            }
            Err(error) => return Err(error),
        };
        if evidence.classification.dropped != 0 {
            return Err(OrchestrateError::OutOfFragment("ground-rule native bridge omitted axioms".into()));
        }
        if decline_rules {
            if !evidence.classification.consistent {
                model_export::record_inconsistent();
            } else {
                model_export::record_declined("DL-safe SWRL rules are outside the model export fragment".into());
            }
        }
        debug_assert!(evidence.grouped_subsumptions.is_none());
        strip_fresh_classes(&mut evidence.classification, |name| {
            grounded.private_classes.contains(name)
        });
        return Ok(evidence);
    }
    // Each attempt uses an exact source reduction and the native bridge's
    // complete-answer-or-defer gate. Restore all route flags on refusal and
    // continue with the unchanged input. Runtime certificate requests retain
    // their existing path; source reduction must not bypass them.
    if automatic_requested
        && !reference_force_enabled()
        && !crate::tableau::ht_lean_certification_requested()
        && std::env::var_os("KM_NATIVE_BRIDGE_RULES").is_none()
    {
        let candidate = data_source::automatic_candidate(ont)?;
        // A rule ontology under a certificate request takes the certified
        // rules route (`ht_rules` and its certificate) first, as at v1.6.5;
        // the ground-rule reduction answers only when that route declines.
        let ground_rules = candidate == Some("KM_GROUND_RULE_SOURCE")
            && data_source::cached_grounded_has_rules(ont);
        let rules_first = ground_rules && rules_route_first_requested(|key| std::env::var_os(key));
        let mut rules_event_recorded = false;
        let candidate = if rules_first && std::env::var_os(GROUND_RULE_SOURCE_DEFERRED_ENV).is_some() {
            // The nested classification below: skip the reduction here.
            None
        } else if rules_first {
            let counters = PublicationCounters::capture();
            let budget = rules_first_budget();
            let attempt = || {
                let _probe_environment = crate::routing::EnvironmentGuard::capture();
                std::env::set_var(GROUND_RULE_SOURCE_DEFERRED_ENV, "1");
                classify_with_evidence_mode(initial_cfg, ont, retain_grouped_output)
            };
            let (rules_route, expired) = match budget {
                Some(budget) => attempt_budget::run(budget, attempt),
                None => (attempt(), false),
            };
            // Past its budget the attempt's workers were killed, so whatever
            // it returned is a decline of the certified route. A rejection
            // recorded on the way still fails the run: the checker log keeps
            // it and `finish_classify` publishes nothing.
            let rules_route = match rules_route {
                Err(_) if expired && !crate::lean_checkers::rejected_in_process() => {
                    Err(OrchestrateError::WorkerTimeout {
                        bin: format!("rules route ({}s budget)", budget.map_or(0, |b| b.as_secs())),
                        stderr: String::new(),
                    })
                }
                other => other,
            };
            match rules_route {
                Ok(evidence) => return Ok(evidence),
                // A decline or a worker past its time or memory limit: the
                // schedule cannot answer. A failed or rejected worker can.
                Err(error @ (OrchestrateError::OutOfFragment(_)
                    | OrchestrateError::WorkerTimeout { .. }
                    | OrchestrateError::WorkerMemoryLimit { .. })) => {
                    counters.restore();
                    let reason = match &error {
                        OrchestrateError::OutOfFragment(reason) => reason.clone(),
                        OrchestrateError::WorkerTimeout { bin, .. } => format!("worker {bin} exceeded its time limit"),
                        OrchestrateError::WorkerMemoryLimit { bin, .. } => format!("worker {bin} exceeded its RSS limit"),
                        _ => unreachable!(),
                    };
                    let detail = format!(
                        "the rules route declined ({reason}); the ground-rule bridge answer has no rules certificate"
                    );
                    crate::lean_checkers::record_cannot_check("rules", "ground-rule-source", &detail);
                    rules_event_recorded = true;
                    if std::env::var_os("KM_TIMING").is_some() || !crate::lean_checkers::active() {
                        eprintln!("KM rules route: {detail}");
                    }
                    candidate
                }
                Err(error) => return Err(error),
            }
        } else {
            candidate
        };
        if let Some(mode) = candidate {
            if std::env::var_os("KM_TIMING").is_some() {
                eprintln!("KM_TIMING automatic data source attempt: {mode}");
            }
            let counters = PublicationCounters::capture();
            let attempt = {
                let _probe_environment = crate::routing::EnvironmentGuard::capture();
                if mode == "native" {
                    crate::routing::Route::HtBridge.apply_environment();
                    std::env::set_var("KM_ROUTE", "manual");
                    classify_with_evidence_mode(&initial_cfg.refresh_from_env(), ont, retain_grouped_output)
                } else {
                    std::env::set_var(mode, "1");
                    classify_with_evidence_mode(initial_cfg, ont, retain_grouped_output)
                }
            };
            match attempt {
                Ok(evidence) => {
                    if std::env::var_os("KM_TIMING").is_some() {
                        eprintln!("KM_TIMING automatic data source accepted: {mode}");
                    }
                    // Under KM_LEAN_CHECKERS the rule ontology's answer comes
                    // from the reduction, which has no checker: say so.
                    if ground_rules && !rules_event_recorded && crate::lean_checkers::active() {
                        crate::lean_checkers::record_cannot_check(
                            "rules",
                            "ground-rule-source",
                            "the ground-rule bridge answer has no rules certificate (KM_LEAN_CHECKERS \
                             does not run rules-cert-check; request it with KM_RULES_LEAN_CERT)",
                        );
                    }
                    return Ok(evidence);
                }
                Err(error) => {
                    counters.restore();
                    if std::env::var_os("KM_TIMING").is_some() {
                        eprintln!("KM_TIMING automatic data source declined ({mode}): {error}");
                    }
                }
            }
        }
    }
    timing_mark("data source candidate done");
    if std::env::var_os("KM_SYMBOLIC_SOURCE_BRIDGE").is_some() {
        if reference_force_enabled() {
            return Err(OrchestrateError::OutOfFragment("KM_REFERENCE_FORCE=1".into()));
        }
        return symbolic_source::classify(ont);
    }
    if automatic_requested
        && !reference_force_enabled()
        && std::env::var_os("KM_NO_SYMBOLIC_SOURCE_BRIDGE").is_none()
    {
        if let Some(source) = symbolic_source::automatic_candidate(ont)? {
            let runtime_certificate = crate::tableau::ht_lean_certification_requested();
            let attempt = {
                let _probe_environment = crate::routing::EnvironmentGuard::capture();
                symbolic_source::classify_text(source)
            };
            match attempt {
                Ok(evidence) => return Ok(evidence),
                Err(error) if runtime_certificate => return Err(error),
                Err(error) => {
                    if std::env::var_os("KM_TIMING").is_some() {
                        eprintln!("KM_TIMING symbolic source probe declined: {error}");
                    }
                }
            }
        }
    }
    timing_mark("symbolic candidate done");
    // Preserve an explicit HT worker-count measurement across both the outer
    // route selection and any complete HT probe selected by that route.
    let ht_par_request = std::env::var_os("KM_HT_PAR");
    let t_start = std::time::Instant::now();
    let timing = std::env::var_os("KM_TIMING").is_some();
    // Large positive ABoxes can spend more time parsing repeated assertions
    // than classifying their TBox.  A strict source transformer identifies all
    // individuals, checks equality/difference consistency, and maps the
    // positive ABox homomorphically to one representative.  The ordinary
    // frontend below must independently certify the transformed source as the
    // positive-EL-ABox fragment before its answer can escape.  A refusal,
    // quotient clash, or worker error leaves the unchanged ontology as the
    // authoritative fallback.
    if automatic_requested
        && !reference_force_enabled()
        && !quotient_active
        && std::env::var_os("KM_NO_POSITIVE_ABOX_QUOTIENT").is_none()
    {
        if let Some(quotient) = positive_abox_quotient::try_build(ont)? {
            // The quotient ABox is stronger than the source: nothing derived
            // on it may be harvested by the anytime supervisor.
            anytime::poison("positive ABox quotient");
            let attempt = {
                let _trusted = TrustedRewrite::register(quotient.path());
                let mut q_synth = crate::frontend::synthetic::SyntheticEntities::default();
                q_synth.add_individuals([positive_abox_quotient::MERGED_IRI]);
                let _synth = crate::frontend::synthetic::enter(&q_synth);
                let _probe_environment = crate::routing::EnvironmentGuard::capture();
                std::env::set_var("KM_POSITIVE_ABOX_QUOTIENT_ACTIVE", "1");
                classify_with_evidence_mode(initial_cfg, quotient.path(), retain_grouped_output)
            };
            if let Ok(evidence) = attempt {
                if evidence.classification.consistent {
                    if timing {
                        eprintln!(
                            "KM_TIMING positive ABox quotient accepted @ {:.2}s",
                            t_start.elapsed().as_secs_f64()
                        );
                    }
                    return Ok(evidence);
                }
            }
            model_export::clear_positive_abox_quotient();
            if timing {
                eprintln!(
                    "KM_TIMING positive ABox quotient declined @ {:.2}s",
                    t_start.elapsed().as_secs_f64()
                );
            }
        }
    }
    // Large ABox over a TBox closed under disjoint unions (no nominals,
    // universal role, keys, or rules). The quotient Q of the ABox satisfies
    // T ∪ Q consistent ⇒ T ∪ A consistent (see `abox_quotient`), and for a
    // consistent ABox the named taxonomy equals the TBox taxonomy
    // (HypertableauDisjointUnionABoxProjection). The ordinary certified
    // pipeline classifies T ∪ Q; only a certified consistent, complete answer
    // is published. A quotient clash or decline falls through unchanged.
    if automatic_requested
        && !reference_force_enabled()
        && !quotient_active
        && std::env::var_os("KM_ABOX_QUOTIENT_ACTIVE").is_none()
        && std::env::var_os("KM_NO_ABOX_QUOTIENT").is_none()
        && !crate::tableau::ht_lean_certification_requested()
    {
        if let Some(quotient) = abox_quotient::try_build(ont)? {
            anytime::poison("ABox quotient");
            if timing {
                eprintln!(
                    "KM_TIMING ABox quotient built @ {:.2}s: individuals={} blocks={} assertions={} -> {}",
                    t_start.elapsed().as_secs_f64(),
                    quotient.individuals,
                    quotient.blocks,
                    quotient.assertions,
                    quotient.quotient_assertions,
                );
            }
            // With TBox nominals the taxonomy is published only when the
            // TBox-only taxonomy (a lower bound by monotonicity) equals the
            // quotient taxonomy (an upper bound: every model of T ∪ Q is a
            // model of T ∪ A on the same domain). Compare flat rows.
            let sandwich = quotient.tbox.is_some();
            let certified = |evidence: &ClassificationEvidence| {
                evidence.classification.consistent
                    && evidence.classification.dropped == 0
                    && evidence.consistency_certified
            };
            let run = |path: &Path, grouped: bool| {
                let _trusted = TrustedRewrite::register(path);
                let _probe_environment = crate::routing::EnvironmentGuard::capture();
                std::env::set_var("KM_ABOX_QUOTIENT_ACTIVE", "1");
                let attempt = classify_with_evidence_mode(initial_cfg, path, grouped);
                std::env::remove_var("KM_ABOX_QUOTIENT_ACTIVE");
                attempt
            };
            // A quotient that only repeats source assertions is a subset of
            // the source, and so is its data-free part. When the native
            // bridge certifies that data-free part inconsistent within a
            // bounded attempt, the source is inconsistent: publish the fixed
            // inconsistent answer (Lean `ABoxBooleanInclusion.inconsistent_subset`,
            // audited by the routing gate). The datatype admission of the
            // bridge otherwise defers such inputs to the full quotient run.
            if quotient.subset_of_source && quotient.atomic_classes.is_none() {
                if let Some(data_free) = abox_quotient::data_free_subset(quotient.path.path())? {
                    if let Some(budget) = speculative_bridge_budget(
                        "KM_DATA_FREE_SUBSET_BUDGET_S",
                        DATA_FREE_SUBSET_BUDGET_S,
                    ) {
                        // Consistency only: an empty public-subject list makes
                        // the bridge decide consistency (native nominal
                        // consistency, or owl:Thing) and test no class.
                        let no_subjects = tmpfile::TempPath::new("-no-subjects.json");
                        std::fs::write(no_subjects.path(), b"[]")?;
                        let probe = {
                            let _trusted = TrustedRewrite::register(data_free.path());
                            let _probe_environment = crate::routing::EnvironmentGuard::capture();
                            std::env::remove_var("KM_EXPORT_MODEL_ACTIVE");
                            let _deadline = BridgeAttemptDeadline::install(budget);
                            std::env::set_var("KM_ABOX_QUOTIENT_ACTIVE", "1");
                            crate::routing::Route::HtBridge.apply_environment();
                            std::env::set_var("KM_ROUTE", crate::routing::Route::HtBridge.as_str());
                            std::env::remove_var("KM_PUBLIC_SUBJECT_IRIS_FILE");
                            std::env::set_var("KM_BRIDGE_PUBLIC_SUBJECT_FILE", no_subjects.path());
                            let bridge_cfg = initial_cfg.refresh_from_env();
                            let attempt = classify_with_evidence_mode(&bridge_cfg, data_free.path(), false);
                            std::env::remove_var("KM_ABOX_QUOTIENT_ACTIVE");
                            attempt
                        };
                        let inconsistent = matches!(&probe, Ok(evidence)
                            if !evidence.classification.consistent
                                && evidence.classification.dropped == 0
                                && evidence.consistency_certified);
                        if timing {
                            eprintln!(
                                "KM_TIMING ABox quotient data-free subset @ {:.2}s: inconsistent={inconsistent}",
                                t_start.elapsed().as_secs_f64()
                            );
                        }
                        if inconsistent {
                            return Ok(ClassificationEvidence {
                                classification: Classification {
                                    approximate: None,
                                    consistent: false,
                                    subsumptions: vec![],
                                    unsatisfiable: vec![],
                                    dropped: 0,
                                },
                                grouped_subsumptions: None,
                                consistency_certified: true,
                            });
                        }
                    }
                }
            }
            let mut attempt = run(quotient.path.path(), retain_grouped_output && !sandwich);
            if let (Ok(evidence), Some(classes)) = (&attempt, &quotient.atomic_classes) {
                if let Some(class) = classes
                    .iter()
                    .find(|class| abox_quotient::marks_unsatisfiable(evidence, class))
                {
                    attempt = Err(OrchestrateError::OutOfFragment(format!(
                        "ABox quotient asserts the unsatisfiable class {class}"
                    )));
                }
            }
            // A quotient that only repeats source assertions is a subset of
            // the source ontology: its certified inconsistency is the
            // source's inconsistency, and the classification of an
            // inconsistent ontology is the fixed inconsistent answer. This
            // replaces a decline that would classify the full source again.
            if let Ok(evidence) = &attempt {
                if quotient.subset_of_source
                    && quotient.atomic_classes.is_none()
                    && !evidence.classification.consistent
                    && evidence.classification.dropped == 0
                    && evidence.consistency_certified
                {
                    if timing {
                        eprintln!(
                            "KM_TIMING ABox quotient (source subset) inconsistent @ {:.2}s",
                            t_start.elapsed().as_secs_f64()
                        );
                    }
                    return Ok(ClassificationEvidence {
                        classification: Classification {
                            approximate: None,
                            consistent: false,
                            subsumptions: vec![],
                            unsatisfiable: vec![],
                            dropped: 0,
                        },
                        grouped_subsumptions: None,
                        consistency_certified: true,
                    });
                }
            }
            if let (Ok(evidence), Some(tbox)) = (&attempt, &quotient.tbox) {
                if certified(evidence) {
                    let agrees = match {
                        let _probe_environment = crate::routing::EnvironmentGuard::capture();
                        std::env::remove_var("KM_EXPORT_MODEL_ACTIVE");
                        run(tbox.path(), false)
                    } {
                        Ok(lower) => {
                            certified(&lower)
                                && abox_quotient::same_taxonomy(
                                    &lower.classification,
                                    &evidence.classification,
                                )
                        }
                        Err(_) => false,
                    };
                    if timing {
                        eprintln!(
                            "KM_TIMING ABox quotient TBox sandwich @ {:.2}s: agrees={agrees}",
                            t_start.elapsed().as_secs_f64()
                        );
                    }
                    if !agrees {
                        attempt = Err(OrchestrateError::OutOfFragment(
                            "ABox quotient taxonomy exceeds the TBox taxonomy".into(),
                        ));
                    }
                }
            }
            match attempt {
                Ok(evidence) if certified(&evidence) => {
                    if timing {
                        eprintln!(
                            "KM_TIMING ABox quotient accepted @ {:.2}s",
                            t_start.elapsed().as_secs_f64()
                        );
                    }
                    return Ok(evidence);
                }
                _ => {
                    model_export::clear_abox_quotient();
                    if timing {
                        eprintln!(
                            "KM_TIMING ABox quotient declined @ {:.2}s",
                            t_start.elapsed().as_secs_f64()
                        );
                    }
                }
            }
        }
    }
    // The normal JSON CLI can retain grouped taxonomy rows. For a large source
    // whose class-producing projection is an acyclic graph of named NF1 edges,
    // scan and close that graph directly. The strict source contract may also
    // contain existential leaves and a positive role-only RBox: Lean's
    // edge-safety theorem proves that neither can feed a named conclusion in
    // the absence of NF4/NF5 consumers. The scanner otherwise returns None
    // before any answer exists, preserving the complete frontend as fallback.
    // Public/library classification keeps its established flat result contract
    // and therefore does not enter this path.
    let automatic_route = std::env::var("KM_ROUTE").as_deref() == Ok("auto");
    if retain_grouped_output && automatic_route && !reference_force_enabled() {
        if let Some(grouped_subsumptions) = flat_nf1::try_classify(ont)? {
            if timing {
                eprintln!(
                    "KM_TIMING frontend done @ {:.2}s route=flat_nf1",
                    t_start.elapsed().as_secs_f64()
                );
            }
            return Ok(ClassificationEvidence {
                classification: Classification {
                    approximate: None,
                    consistent: true,
                    subsumptions: Vec::new(),
                    unsatisfiable: Vec::new(),
                    dropped: 0,
                },
                grouped_subsumptions: Some(grouped_subsumptions),
                consistency_certified: true,
            });
        }
    }
    // Certified private negative-existential mirror route: a family of private
    // `N ≡ ¬∃R.F` definitions is a family of top-level disjunctions the CB
    // calculus cannot absorb, but removing them leaves a positive fragment that
    // classifies in seconds and reconstructs the original taxonomy exactly.
    // Preprocessing only — it classifies ordinary projections through this same
    // pipeline and fails closed (returns None) unless every premise holds.
    if !reference_force_enabled() {
        if let Some(classification) = mirror::try_classify(initial_cfg, ont)? {
            if timing {
                eprintln!(
                    "KM_TIMING frontend done @ {:.2}s route=mirror_private",
                    t_start.elapsed().as_secs_f64()
                );
            }
            return Ok(ClassificationEvidence {
                classification,
                grouped_subsumptions: None,
                consistency_certified: true,
            });
        }
    }
    let (mut clauses_path, mut meta, mut cached_input, mut elc_binary) =
        frontend_run::run_ofn_split_cached(initial_cfg, ont)?;
    if let Some(evidence) =
        finite_cover_evidence(ont, &meta, retain_grouped_output, timing, t_start)?
    {
        return Ok(evidence);
    }
    // Owned here so it is released with this classification on every path.
    let mut positive_el_input = frontend_run::take_positive_el_input(clauses_path.path());
    let (_public_subject_file, _private_short_guard) =
        if std::env::var_os("KM_GROUND_RULE_COMPILED").is_some() {
            let private = crate::frontend::synthetic::current().ground_private_classes;
            let wanted = std::env::var_os("KM_PUBLIC_SUBJECT_IRIS_FILE")
                .map(|path| -> Result<std::collections::BTreeSet<String>, OrchestrateError> {
                    serde_json::from_slice(&std::fs::read(path)?)
                        .map_err(|e| OrchestrateError::OutOfFragment(e.to_string()))
                })
                .transpose()?;
            let mut names = public_subjects::select_restricted(
                &meta.named,
                &meta.iri_map,
                &private,
                wanted.as_ref(),
            )
            .map_err(OrchestrateError::OutOfFragment)?;
            // An unsatisfiable class with an asserted member is how the output
            // mapping finds an inconsistent ABox (`unsat_asserted`).
            public_subjects::append_unique(&mut names, &meta.asserted_classes);
            let file = tmpfile::TempPath::new("-public-subjects.json");
            std::fs::write(
                file.path(),
                serde_json::to_vec(&names)
                    .map_err(|e| OrchestrateError::OutOfFragment(e.to_string()))?,
            )?;
            std::env::set_var("KM_BRIDGE_PUBLIC_SUBJECT_FILE", file.path());
            let priv_guard = if !meta.ground_private_classes.is_empty() {
                Some(crate::frontend::synthetic::enter_ground_private_shorts(
                    &meta.ground_private_classes,
                ))
            } else {
                None
            };
            (Some(file), priv_guard)
        } else if let Some(path) = std::env::var_os("KM_PUBLIC_SUBJECT_IRIS_FILE") {
            // Retained-session subject restriction: the complete revision is
            // classified; only the bridge's subject probes are restricted.
            let wanted: std::collections::BTreeSet<String> =
                serde_json::from_slice(&std::fs::read(path)?)
                    .map_err(|e| OrchestrateError::OutOfFragment(e.to_string()))?;
            let mut names = public_subjects::select_iris(&meta.named, &meta.iri_map, &wanted);
            // An unsatisfiable class with an asserted member is how the output
            // mapping finds an inconsistent ABox (`unsat_asserted`).
            public_subjects::append_unique(&mut names, &meta.asserted_classes);
            let file = tmpfile::TempPath::new("-public-subjects.json");
            std::fs::write(
                file.path(),
                serde_json::to_vec(&names)
                    .map_err(|e| OrchestrateError::OutOfFragment(e.to_string()))?,
            )?;
            std::env::set_var("KM_BRIDGE_PUBLIC_SUBJECT_FILE", file.path());
            (Some(file), None)
        } else if !meta.asserted_classes.is_empty() {
            // Direct caller-provided `KM_BRIDGE_PUBLIC_SUBJECT_FILE`: likewise
            // keep every asserted class beside the caller's subject list.
            if let Some(path) = std::env::var_os("KM_BRIDGE_PUBLIC_SUBJECT_FILE") {
                let mut names: Vec<String> = serde_json::from_slice(&std::fs::read(path)?)
                    .map_err(|e| OrchestrateError::OutOfFragment(e.to_string()))?;
                public_subjects::append_unique(&mut names, &meta.asserted_classes);
                let file = tmpfile::TempPath::new("-public-subjects.json");
                std::fs::write(
                    file.path(),
                    serde_json::to_vec(&names)
                        .map_err(|e| OrchestrateError::OutOfFragment(e.to_string()))?,
                )?;
                std::env::set_var("KM_BRIDGE_PUBLIC_SUBJECT_FILE", file.path());
                (Some(file), None)
            } else {
                (None, None)
            }
        } else {
            (None, None)
        };

    // Source-checked publication path: the source admission gate permits an
    // isolated fresh object for every Boolean class valuation. A verified
    // model of the COMPLETE source is also required; successful grounding or
    // satisfiability of the class projection alone cannot authorize this.
    if std::env::var_os("KM_NO_FINITE_RULE_TAXONOMY").is_none() {
        if let Some(source) = meta.profile.finite_rule_class_projection.as_ref() {
            if reference_force_enabled() {
                return Err(OrchestrateError::OutOfFragment("KM_REFERENCE_FORCE=1".into()));
            }
            match rules_consistency(initial_cfg, clauses_path.path(), &meta, true, RuleTaxonomyRequest::default())?.map(|v| v.consistent) {
                Some(true) => {},
                // Not exact on a one-sorted stream beside a nominal (see the
                // rule-consistency step below).
                Some(false) if meta.one_sorted_data_successors => return Err(OrchestrateError::OutOfFragment(
                    "finite-rule consistency read data successors as objects beside a nominal".into())),
                Some(false) => return Ok(ClassificationEvidence {
                    classification: Classification { consistent: false, subsumptions: vec![],
                        unsatisfiable: vec![], dropped: 0, approximate: None },
                    grouped_subsumptions: None,
                    consistency_certified: true,
                }),
                None => return Err(OrchestrateError::OutOfFragment(
                    "finite-rule taxonomy requires a verified original-source model".into())),
            }
            let projection = tmpfile::TempPath::new(".finite-rule-classes.ofn");
            std::fs::write(projection.path(), source)?;
            // The projection has no rules, so it cannot recursively select
            // this branch. Preserve the caller's requested output layout.
            let evidence = classify_with_evidence_mode(initial_cfg, projection.path(), retain_grouped_output)?;
            if std::env::var_os("KM_EXPORT_MODEL_ACTIVE").is_some() {
                model_export::record_declined(
                    "answered via finite-rule class projection route".into(),
                );
            }
            return checked_finite_rule_taxonomy(evidence);
        }
    }
    let mut selected_route = meta
        .route
        .parse::<crate::routing::Route>()
        .map_err(|error| OrchestrateError::OutOfFragment(format!("configuration: {error}")))?;
    // The ABox quotient is a scheduling device for the unchanged ontology. A
    // quotient (typically its TBox-only atomic form) routed to the certified-EL
    // attempt can spend the whole budget before that attempt refuses, whereas
    // the original ontology takes a different exact route. Decline at once and
    // let the caller classify the original; no answer is affected.
    if selected_route == crate::routing::Route::CertifiedElProduction
        && std::env::var_os("KM_ABOX_QUOTIENT_ACTIVE").is_some()
    {
        return Err(OrchestrateError::OutOfFragment(
            "ABox quotient routed to the certified-EL attempt".into(),
        ));
    }
    if quotient_active && !meta.profile.positive_el_abox_materializable {
        return Err(OrchestrateError::OutOfFragment(
            "positive ABox quotient lost its frontend certificate".into(),
        ));
    }

    // Nominal leaves that do not start the native completion bridge alone
    // (see `bounded_bridge_first_candidate`) get a wall-clock-bounded bridge
    // attempt first. The bridge is complete-answer-or-defer, so an answer is
    // publishable as is; any decline or budget expiry restores this call's
    // environment and continues with the unchanged schedule below.
    if bounded_bridge_first_scheduled(automatic_requested, selected_route, &meta.profile) {
        // The historical attempt runs first and unchanged. Only when it
        // declines on a source with data-property assertions does a second,
        // separately bounded attempt carry those assertions to the bridge as
        // `DataHasValue` class assertions (OWL 2: `p(a, v)` iff
        // `a : DataHasValue(p v)`). The guard restores the variable, so the
        // fallback below parses the ontology exactly as before.
        let data_assertions = meta
            .profile
            .source
            .axiom_types
            .get("DataPropertyAssertion")
            .is_some_and(|&count| count > 0)
            && meta.profile.source.abox_axioms <= 5_000;
        // A last attempt reads the ontology through the object guard
        // (`frontend::object_guard`, an exact rewrite) when the frontend
        // reports that the guard applies: a class axiom that fails at a
        // blank data node or another datatype shape the bridge's admission
        // does not read, its most common deferral on nominal inputs with
        // data roles.
        let attempts = [
            (
                false,
                false,
                (!data_assertions)
                    .then(|| speculative_bridge_budget("KM_BRIDGE_FIRST_BUDGET_S", BRIDGE_FIRST_BUDGET_S))
                    .flatten(),
            ),
            (
                true,
                false,
                data_assertions
                    .then(|| {
                        speculative_bridge_budget(
                            "KM_DATA_ASSERTION_BRIDGE_BUDGET_S",
                            DATA_ASSERTION_BRIDGE_BUDGET_S,
                        )
                    })
                    .flatten(),
            ),
            (
                data_assertions,
                true,
                (meta.profile.object_guard_candidate
                    && std::env::var_os("KM_NO_BRIDGE_OBJECT_GUARD").is_none())
                .then(|| {
                    speculative_bridge_budget(
                        "KM_OBJECT_GUARD_BRIDGE_BUDGET_S",
                        if data_assertions { DATA_ASSERTION_BRIDGE_BUDGET_S } else { BRIDGE_FIRST_BUDGET_S },
                    )
                })
                .flatten(),
            ),
        ];
        for (convert_data_assertions, object_guard, budget) in attempts {
            let Some(budget) = budget else { continue };
            let attempt_t0 = std::time::Instant::now();
            let counters = PublicationCounters::capture();
            let bridge_attempt = {
                let _probe_environment = crate::routing::EnvironmentGuard::capture();
                let _deadline = BridgeAttemptDeadline::install(budget);
                crate::routing::Route::HtBridge.apply_environment();
                std::env::set_var("KM_ROUTE", crate::routing::Route::HtBridge.as_str());
                if convert_data_assertions || meta.uncarried_data_assertions > 0 {
                    std::env::set_var("KM_DATA_ASSERTION_AS_CLASS", "1");
                }
                if object_guard {
                    std::env::set_var(crate::frontend::object_guard::ENV, "1");
                }
                let bridge_cfg = initial_cfg.refresh_from_env();
                classify_with_evidence_mode(&bridge_cfg, ont, retain_grouped_output)
            };
            let label = match (convert_data_assertions, object_guard) {
                (_, true) => " (object guard)",
                (true, false) => " (data assertions as class)",
                (false, false) => "",
            };
            match bridge_attempt {
                Ok(evidence) => {
                    if timing {
                        eprintln!(
                            "KM_TIMING bounded bridge-first{label} accepted @ {:.2}s",
                            t_start.elapsed().as_secs_f64()
                        );
                    }
                    return Ok(evidence);
                }
                Err(error) => {
                    counters.restore();
                    if timing {
                        eprintln!(
                            "KM_TIMING bounded bridge-first{label} declined @ {:.2}s: {error}",
                            t_start.elapsed().as_secs_f64()
                        );
                    }
                    // If the unconverted attempt ran until its wall-clock budget
                    // rather than declining early during ABox conversion, the
                    // native ABox was already accepted and the bridge timed out
                    // during saturation/probing; do not spend a second budget.
                    let exhausted = attempt_t0
                        .elapsed()
                        .saturating_add(std::time::Duration::from_millis(250))
                        >= budget;
                    if !convert_data_assertions && !object_guard && exhausted {
                        break;
                    }
                    // The same holds for the data-assertion attempt with
                    // respect to the object-guard attempt: a run to the
                    // budget means the bridge admitted the input and was
                    // slow, so the guard (which only widens admission) would
                    // spend a third budget for nothing (ore_ont_2792, 10781,
                    // 16666: 12 s each).
                    if convert_data_assertions && exhausted {
                        break;
                    }
                }
            }
        }
        if meta.named.is_empty() && std::env::var_os("KM_NO_BOUNDED_BRIDGE_SHORT_CIRCUIT").is_none()
        {
            std::env::set_var("KM_NO_BOUNDED_BRIDGE_SHORT_CIRCUIT", "1");
            let full_res = frontend_run::run_ofn_split_cached(initial_cfg, ont);
            std::env::remove_var("KM_NO_BOUNDED_BRIDGE_SHORT_CIRCUIT");
            (clauses_path, meta, cached_input, elc_binary) = full_res?;
            positive_el_input = frontend_run::take_positive_el_input(clauses_path.path());
            selected_route = meta.route.parse::<crate::routing::Route>().map_err(|error| {
                OrchestrateError::OutOfFragment(format!("configuration: {error}"))
            })?;
        }
    }
    let elc_input_path = elc_binary
        .as_ref()
        .map(|path| path.path())
        .unwrap_or_else(|| clauses_path.path());

    // Compact expressive object-ABoxes benefit from the exact typed bridge,
    // whose source-definition hierarchy can reuse negative witnesses across
    // superclass probes. Try that complete-answer-or-defer arm before the
    // broader general HT probe. Any refusal restores this call's environment
    // and leaves the unchanged certified-nominal fallback authoritative.
    if automatic_requested
        && !reference_force_enabled()
        && ((matches!(
            selected_route,
            crate::routing::Route::CertifiedNominals | crate::routing::Route::Nominals
        ) && crate::routing::compact_typed_bridge_first_candidate(&meta.profile))
            || (matches!(
                selected_route,
                crate::routing::Route::CertifiedNominals
                    | crate::routing::Route::Nominals
                    | crate::routing::Route::NominalNiAbox
            ) && crate::routing::functional_data_abox_bridge_candidate(&meta.profile)))
    {
        let bridge_attempt = {
            let _probe_environment = crate::routing::EnvironmentGuard::capture();
            crate::routing::Route::HtBridge.apply_environment();
            std::env::set_var("KM_ROUTE", crate::routing::Route::HtBridge.as_str());
            let bridge_cfg = initial_cfg.refresh_from_env();
            classify_with_evidence_mode(&bridge_cfg, ont, retain_grouped_output)
        };
        match bridge_attempt {
            Ok(evidence) => return Ok(evidence),
            Err(error) => {
                if timing {
                    eprintln!(
                        "KM_TIMING compact typed bridge probe declined @ {:.2}s: {error}",
                        t_start.elapsed().as_secs_f64()
                    );
                }
                if crate::routing::functional_data_abox_bridge_candidate(&meta.profile) {
                    if let Some(budget) = speculative_bridge_budget(
                        "KM_DATA_ASSERTION_BRIDGE_BUDGET_S",
                        DATA_ASSERTION_BRIDGE_BUDGET_S,
                    ) {
                        let data_class_attempt = {
                            let _probe_environment = crate::routing::EnvironmentGuard::capture();
                            let _deadline = BridgeAttemptDeadline::install(budget);
                            crate::routing::Route::HtBridge.apply_environment();
                            std::env::set_var("KM_ROUTE", crate::routing::Route::HtBridge.as_str());
                            std::env::set_var("KM_DATA_ASSERTION_AS_CLASS", "1");
                            let bridge_cfg = initial_cfg.refresh_from_env();
                            classify_with_evidence_mode(&bridge_cfg, ont, retain_grouped_output)
                        };
                        match data_class_attempt {
                            Ok(evidence) => return Ok(evidence),
                            Err(error) => {
                                if timing {
                                    eprintln!(
                                        "KM_TIMING compact typed bridge (data assertions as class) declined @ {:.2}s: {error}",
                                        t_start.elapsed().as_secs_f64()
                                    );
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    // Some exact nominal families are accepted by the complete clause-level
    // hypertableau but make eager root-context nominal materialization consume
    // the whole process budget. The source profile schedules only an attempt:
    // `ht_general` independently requires lossless converted-input coverage.
    // A refusal or worker failure restores this call's environment and leaves
    // the unchanged nominal route authoritative below.
    if timing
        && automatic_requested
        && matches!(
            selected_route,
            crate::routing::Route::CertifiedNominals | crate::routing::Route::Nominals
        )
    {
        eprintln!(
            "KM_TIMING nominal HT schedule: workers1={} workers3={} workers4={}",
            crate::routing::one_worker_source_nominal_free_ht_candidate(&meta.profile),
            crate::routing::three_worker_compact_datatype_ht_candidate(&meta.profile),
            crate::routing::four_worker_compact_expressive_ht_candidate(&meta.profile),
        );
    }
    // The nominal general-HT probe publishes an `ht_general` answer, which has
    // no certificate beyond lossless clause coverage (see routing::select).
    // It is a measurement arm only and must be requested explicitly.
    if automatic_requested
        && !reference_force_enabled()
        && std::env::var_os("KM_NOMINAL_GENERAL_HT_PROBE_UNCERTIFIED").is_some()
        && matches!(
            selected_route,
            crate::routing::Route::CertifiedNominals | crate::routing::Route::Nominals
        )
        && crate::routing::certified_nominal_general_ht_probe_candidate(&meta.profile)
    {
        let counters = PublicationCounters::capture();
        let ht_attempt = {
            let _probe_environment = crate::routing::EnvironmentGuard::capture();
            crate::routing::Route::HtGeneral.apply_environment();
            if let Some(workers) = ht_par_request.as_deref() {
                std::env::set_var("KM_HT_PAR", workers);
            } else if crate::routing::one_worker_source_nominal_free_ht_candidate(&meta.profile) {
                std::env::set_var("KM_HT_PAR", "1");
            } else if crate::routing::three_worker_compact_datatype_ht_candidate(&meta.profile) {
                std::env::set_var("KM_HT_PAR", "3");
            } else if crate::routing::four_worker_compact_expressive_ht_candidate(&meta.profile) {
                std::env::set_var("KM_HT_PAR", "4");
            }
            std::env::set_var("KM_ROUTE", crate::routing::Route::HtGeneral.as_str());
            let ht_cfg = initial_cfg.refresh_from_env();
            classify_with_evidence_mode(&ht_cfg, ont, retain_grouped_output)
        };
        match ht_attempt {
            Ok(evidence) => {
                if std::env::var_os("KM_NOMINAL_HT_PROBE_TRACE").is_some() {
                    eprintln!("KM_NOMINAL_HT_PROBE result=accepted");
                }
                return Ok(evidence);
            }
            Err(error) => {
                counters.restore();
                if std::env::var_os("KM_NOMINAL_HT_PROBE_TRACE").is_some() {
                    eprintln!("KM_NOMINAL_HT_PROBE result=declined error={error}");
                }
                if timing {
                    eprintln!(
                        "KM_TIMING nominal general HT probe declined @ {:.2}s: {error}",
                        t_start.elapsed().as_secs_f64()
                    );
                }
            }
        }
    }

    // Several nominal source families formerly used the absorbed production
    // TBox schedule directly. That schedule is fast, but its CB fallback does
    // not encode the ABox and is therefore authoritative only after a separate
    // complete consistency check. Try the normalized positive-ABox completion
    // first. It rewrites equality representatives to fresh completion roots,
    // materializes every typed class/role assertion, and declines before a
    // TBox-only answer exists if the normalized clauses are outside its exact
    // fragment. A successful recursive run publishes the production taxonomy;
    // any decline or worker failure restores this call's environment and keeps
    // the unchanged exact nominal route below.
    if automatic_requested
        && !reference_force_enabled()
        && !meta.profile.atomic_class_abox_candidate
        && matches!(
            selected_route,
            crate::routing::Route::CertifiedNominals | crate::routing::Route::Nominals
        )
        && crate::routing::certified_nominal_production_probe_candidate(&meta.profile)
    {
        let production_attempt = {
            let _probe_environment = crate::routing::EnvironmentGuard::capture();
            let production_route =
                if crate::routing::small_horn_abox_plain_cb_candidate(&meta.profile) {
                    crate::routing::Route::CbPortfolio16
                } else {
                    crate::routing::Route::ProductionAll
                };
            production_route.apply_environment();
            std::env::set_var("KM_ROUTE", production_route.as_str());
            std::env::set_var("KM_EL_ABOX_CHECK", "1");
            let production_cfg = initial_cfg.refresh_from_env();
            classify_with_evidence_mode(&production_cfg, ont, retain_grouped_output)
        };
        match production_attempt {
            Ok(evidence) => {
                if std::env::var_os("KM_ABOX_PRODUCTION_TRACE").is_some() {
                    eprintln!("KM_ABOX_PRODUCTION result=accepted");
                }
                return Ok(evidence);
            }
            Err(error) => {
                if std::env::var_os("KM_ABOX_PRODUCTION_TRACE").is_some() {
                    eprintln!("KM_ABOX_PRODUCTION result=declined error={error}");
                }
                if timing {
                    eprintln!(
                        "KM_TIMING certified ABox production probe declined @ {:.2}s: {error}",
                        t_start.elapsed().as_secs_f64()
                    );
                }
            }
        }
    }

    // Opt-in development gate for the disjoint-union ABox projection. The
    // source profile proves only closure of the TBox fragment under disjoint
    // unions; it does not assume consistency. Obtain that verdict from the
    // exact HT global mechanism over the complete typed ABox and its TBox-only
    // clause view first. A consistent result reuses that view; a decline
    // recursively restores the complete v1 nominal clause view; an
    // inconsistent result is already the complete OWL classification.
    if automatic_requested
        && !reference_force_enabled()
        && meta.profile.disjoint_union_abox_candidate
        && !meta.profile.positive_abox_tbox_separable
        && meta.profile.source.abox_axioms >= 8
        && std::env::var_os("KM_ABOX_DISJOINT_UNION_CHECK").is_some()
        && std::env::var_os("KM_DISJOINT_UNION_ABOX_CONSISTENT").is_none()
        && std::env::var_os("KM_DISJOINT_UNION_ABOX_DECLINED").is_none()
    {
        match disjoint_union_global_consistency(clauses_path.path(), &meta) {
            Ok(Some(false)) => {
                if std::env::var_os("KM_DISJOINT_UNION_TRACE").is_some() {
                    eprintln!("KM_DISJOINT_UNION result=inconsistent");
                }
                return Ok(ClassificationEvidence {
                    classification: Classification {
                        approximate: None,
                        consistent: false,
                        subsumptions: Vec::new(),
                        unsatisfiable: Vec::new(),
                        dropped: 0,
                    },
                    grouped_subsumptions: None,
                    consistency_certified: true,
                });
            }
            Ok(Some(true)) => {
                if std::env::var_os("KM_DISJOINT_UNION_TRACE").is_some() {
                    eprintln!("KM_DISJOINT_UNION result=consistent");
                }
                std::env::set_var("KM_DISJOINT_UNION_ABOX_CONSISTENT", "1");
                // The frontend's precheck pass retained the complete typed
                // ABox for the exact verdict but deliberately emitted the
                // TBox-only clause view. Continue with that same view, avoiding
                // a second source parse and normalization.
            }
            Ok(None) => {
                if std::env::var_os("KM_DISJOINT_UNION_TRACE").is_some() {
                    eprintln!("KM_DISJOINT_UNION result=decline");
                }
                // Rebuild the ordinary nominal-aware v1 input. The decline
                // marker prevents another probe and is restored by the outer
                // environment guard on every return path.
                std::env::set_var("KM_DISJOINT_UNION_ABOX_DECLINED", "1");
                return classify_with_evidence_mode(initial_cfg, ont, retain_grouped_output);
            }
            Err(error) => {
                if std::env::var_os("KM_DISJOINT_UNION_TRACE").is_some() {
                    eprintln!("KM_DISJOINT_UNION result=error error={error}");
                }
                std::env::set_var("KM_DISJOINT_UNION_ABOX_DECLINED", "1");
                return classify_with_evidence_mode(initial_cfg, ont, retain_grouped_output);
            }
        }
    }

    // Explicit worker requests are A/B measurement arms, not route settings.
    // Capture them before `apply_environment` clears the route keys so the
    // caller's own worker count always survives route selection.
    let query_task_size_request = std::env::var_os("KM_QUERY_TASK_SIZE");
    let elc_par_ctx_request = std::env::var_os("KM_ELC_PAR_CTX");
    let sequential_elc_request = std::env::var_os("KM_ELC_SEQUENTIAL");
    let routed_cfg = if matches!(
        selected_route,
        crate::routing::Route::Auto | crate::routing::Route::Manual
    ) {
        None
    } else {
        // The frontend subprocess cannot mutate its parent's environment. Apply
        // the same typed bundle here, then freeze subsequent frontend retries in
        // manual mode so the absorption portfolio can explicitly request its
        // plain/absorbed pass without the tree overriding it.
        selected_route.apply_environment();
        // Constant-data normalization retains ground singleton witnesses.
        // Match the frontend's nominal term mode in the worker process too.
        if meta.profile.normalized_constant_data_rules > 0 {
            std::env::set_var("KM_NOMINALS", "1");
        }
        // Like explicit worker counts, this is a caller-selected scheduling
        // mode rather than a route-bundle setting. Preserve it across the
        // route environment reset so the fail-closed sequential certificate
        // portfolio is actually reached.
        if let Some(value) = sequential_elc_request.as_deref() {
            std::env::set_var("KM_ELC_SEQUENTIAL", value);
        }
        if let Some(workers) = ht_par_request.as_deref() {
            std::env::set_var("KM_HT_PAR", workers);
        }
        let subject_worker_override = std::env::var("KM_BRIDGE_SUBJECT_WORKERS_OVERRIDE")
            .ok()
            .and_then(|value| value.parse::<usize>().ok())
            .filter(|&workers| (1..=8).contains(&workers))
            .map(|workers| workers.to_string());
        if selected_route == crate::routing::Route::CertifiedNominals
            && meta.profile.atomic_class_abox_candidate
        {
            std::env::remove_var("KM_NOMINALS");
        }
        if selected_route == crate::routing::Route::CertifiedNominals
            && (meta.profile.source.file_bytes > (4 << 20)
                || meta.profile.atomic_class_abox_candidate
                || meta.profile.source.disjoint_class_axioms
                    > meta.profile.source.distinct_classes)
            && std::env::var_os("KM_CB_FIRST_TYPED_NOMINAL_S").is_none()
            // A source that lost its enumerations or idle data properties
            // in `frontend::lenient`: the bridge answers it, and went first
            // before those rewrites existed (BioPortal INBIO: 0.2 s against
            // 75 s, HSPO: 30 s against 115 s).
            && std::env::var_os("KM_SOURCE_DATA_OR_ENUMERATIONS_REMOVED").is_none()
        {
            std::env::set_var("KM_CB_FIRST_TYPED_NOMINAL_S", "75");
        }
        if selected_route == crate::routing::Route::CertifiedNominals
            && crate::routing::sequential_typed_bridge_candidate(&meta.profile)
        {
            std::env::set_var("KM_HT_BRIDGE_SEQUENTIAL", "1");
            // Subject classifications share only immutable ontology input and
            // are merged deterministically after all complete-or-defer jobs.
            std::env::set_var(
                "KM_BRIDGE_SUBJECT_WORKERS",
                subject_worker_override.as_deref().unwrap_or_else(|| {
                    crate::routing::certified_nominal_subject_workers(&meta.profile)
                }),
            );
        }
        // Explicit complete-bridge projections (notably the certified private
        // mirror slice) can opt into the same bounded subject partitioning.
        // The override is captured before route normalization and remains a
        // scheduling-only diagnostic until a focused exact-output gate selects
        // a source-derived default.
        if selected_route == crate::routing::Route::HtBridge {
            if let Some(subject_workers) = subject_worker_override.as_deref() {
                std::env::set_var("KM_BRIDGE_SUBJECT_WORKERS", subject_workers);
            }
        }
        if selected_route == crate::routing::Route::ProductionAll {
            let force_bridge_race = std::env::var_os("KM_HT_BRIDGE_RACE").is_some();
            // The existential-witness projection has an exact complete bridge
            // and a complete CB fallback. Run them sequentially: racing both
            // creates two equivalent full TBox states and exceeds the common
            // process-tree memory contract on ORE1194. A bridge defer still
            // falls through to the unchanged CB mechanism.
            if meta.profile.existential_witness_abox_candidate && !force_bridge_race {
                std::env::set_var("KM_HT_BRIDGE_SEQUENTIAL", "1");
                // This profile has one unusually large projected terminology.
                // Continuing the monotone saturation prepass beyond 120 s
                // duplicates consequences that the exact completion probes
                // establish more cheaply, and crosses the common 20-GiB
                // process-tree limit.  A timed-out prepass publishes only its
                // positive consequences; every unfinished subject still goes
                // through the unchanged complete probe path below.  Therefore
                // this is a schedule bound, not an approximation or calculus
                // change.
                std::env::set_var("KM_HT_SATURATION_BUDGET_S", "120");
                // Bound the prepass by state size as well as wall time. Faster
                // CPUs can apply substantially more rules in 120 seconds and
                // otherwise hit a 20-GiB cgroup before the timer fires. Four
                // independent Gold-6248 runs at 14 GiB completed ORE1194 with
                // the same exact signature at 16.86 GiB process-tree peak;
                // 15--17.5 GiB consumed more memory and were no faster.
                let saturation_rss_override =
                    std::env::var("KM_HT_SATURATION_RSS_OVERRIDE_GB").ok();
                let saturation_rss_gb =
                    production_saturation_rss_override(saturation_rss_override.as_deref())
                        .unwrap_or("14");
                std::env::set_var("KM_HT_SATURATION_RSS_GB", saturation_rss_gb);
                // The frontend has already removed the certified-independent
                // existential-witness ABox before cb_to_ht constructs TInput,
                // so the bridge cannot rediscover that projection from native
                // ABox metadata. Preserve the route certificate explicitly:
                // source definition-containment is an exact TBox consequence
                // and makes taxonomy output independent of where the bounded
                // saturation pre-pass stops.
                std::env::set_var("KM_HT_SOURCE_DEFINITION_CLOSURE", "1");
                // ORE1194 exposes node-local saturation work appended after an
                // intrusive global queue has released its current node. The
                // recovery scan is needed for that feature family, but making
                // it global reopens already completed legacy taxonomies and
                // regresses 7914/9663/9724 to the portfolio deadline.
                std::env::set_var("KM_HT_REQUEUE_ORPHANED_SATURATION_WORK", "1");
                // Materialise each fresh existential witness before examining
                // the next pending obligation.  This exposes the stronger
                // witness label immediately, so subsequent obligations reuse
                // it instead of constructing millions of weaker duplicates.
                // Propagation and obligation processing are both monotone; the
                // change only interleaves the same two queues and preserves
                // their common fixpoint.
                std::env::set_var("KM_HT_OBLIG_PROPAGATE_EACH", "1");
            }
            if let Some(subject_workers) =
                crate::routing::production_bridge_subject_workers(&meta.profile)
            {
                if !force_bridge_race {
                    std::env::set_var("KM_HT_BRIDGE_SEQUENTIAL", "1");
                }
                std::env::set_var(
                    "KM_BRIDGE_SUBJECT_WORKERS",
                    subject_worker_override
                        .as_deref()
                        .unwrap_or(subject_workers),
                );
            }
        }
        if selected_route == crate::routing::Route::CertifiedElProduction
            && crate::routing::parallel_nf4_frontier_candidate(&meta.profile)
        {
            std::env::set_var("KM_ELC_PAR_NF4", "1");
        }
        if let Some(workers) = elc_context_parallel_setting(
            selected_route,
            &meta.profile,
            elc_par_ctx_request.as_deref(),
            std::env::var_os(ELC_PAR_AUTO_ENV).is_some_and(|value| value == "1"),
            std::thread::available_parallelism().map_or(1, |parallelism| parallelism.get()),
        ) {
            std::env::set_var("KM_ELC_PAR_CTX", workers);
        }
        if selected_route == crate::routing::Route::Nominals
            && crate::routing::small_nominal_heap_trim_candidate(&meta.profile)
        {
            std::env::set_var("KM_HEAP_TRIM", "1");
        }
        if automatic_requested
            && selected_route == crate::routing::Route::Nominals
            && crate::routing::one_thread_compact_nominal_candidate(&meta.profile)
        {
            // Worker scheduling only: retain the exact singleton-aware nominal
            // encoding and its complete fixpoint while avoiding fifteen idle
            // worker arenas on compact assertion-bearing inputs.
            std::env::set_var("KM_THREADS", "1");
        }
        if let Some(size) = query_task_size_request.as_deref() {
            std::env::set_var("KM_QUERY_TASK_SIZE", size);
        } else if automatic_requested
            && matches!(selected_route, crate::routing::Route::Nominals | crate::routing::Route::CertifiedNominals)
            && crate::routing::isolated_nominal_query_candidate(&meta.profile)
        {
            // Independent complete CB tasks limit conditional labels retained
            // in the shared ground context. This does not change CPU count;
            // certificate mode overrides it to retain one complete engine.
            std::env::set_var("KM_QUERY_TASK_SIZE", "1");
        }
        if selected_route == crate::routing::Route::HtGeneral
            && crate::routing::compact_role_assertion_general_ht_candidate(&meta.profile)
        {
            // This flat ABox has only eleven named classes. Parallel per-class
            // HT starts more allocator arenas than useful SAT work and makes
            // peak RSS depend on the Slurm cpuset. A serial worker derives the
            // same independently checked complete taxonomy deterministically.
            std::env::set_var("KM_HT_PAR", "1");
        } else if selected_route == crate::routing::Route::HtGeneral
            && ht_par_request.is_none()
            && crate::routing::three_worker_compact_datatype_ht_candidate(&meta.profile)
        {
            std::env::set_var("KM_HT_PAR", "3");
        } else if selected_route == crate::routing::Route::HtGeneral
            && ht_par_request.is_none()
            && crate::routing::four_worker_compact_expressive_ht_candidate(&meta.profile)
        {
            std::env::set_var("KM_HT_PAR", "4");
        }
        if selected_route == crate::routing::Route::ProductionAll
            && (crate::routing::eight_thread_large_sriq_candidate(&meta.profile)
                || crate::routing::eight_thread_large_plain_tbox_candidate(&meta.profile))
        {
            std::env::set_var("KM_THREADS", "8");
        }
        if selected_route == crate::routing::Route::ProductionAll
            && crate::routing::one_thread_medium_shi_candidate(&meta.profile)
        {
            std::env::set_var("KM_THREADS", "1");
        }
        if let Some(bits) = composite_layout(&meta.profile) {
            std::env::set_var("KM_COMP_FN_BITS", bits.to_string());
        }
        // The profile-specific thread overrides above obey the same CPU cap
        // as the route bundle itself.
        crate::routing::cap_worker_threads_to_available_cpus();
        std::env::set_var("KM_ROUTE", "manual");
        Some(initial_cfg.refresh_from_env())
    };
    let cfg = routed_cfg.as_ref().unwrap_or(initial_cfg);
    // The typed frontend handoff benefits only an EL implementation that
    // consumes its clause vector directly. Release it before constructing
    // route bookkeeping for every other mechanism; delaying this drop until
    // the CB/HT dispatch raises the process high-water mark even though those
    // workers still use the established serialized input.
    let retain_cached_for_el = std::env::var_os("KM_NO_INPROC_ELC").is_none()
        && match &cfg.mechanism {
            Mechanism::Elc => use_atomic_inproc_elc(selected_route, &meta.profile),
            Mechanism::Portfolio => {
                cfg.elc && meta.el_rbox_safe && elc_source_publication_safe(&meta.profile)
            }
            Mechanism::Ht => {
                (matches!(
                    selected_route,
                    crate::routing::Route::HtShoq
                        | crate::routing::Route::HtGeneral
                        | crate::routing::Route::HtBridge
                ) || (selected_route == crate::routing::Route::Manual
                    && std::env::var("KM_HT_ONLY").as_deref() == Ok("bridge")))
                    && std::env::var_os("KM_NO_INPROC_HT").is_none()
            }
            Mechanism::Cb | Mechanism::Tableau | Mechanism::Unknown(_) => false,
        };
    if !retain_cached_for_el {
        drop(cached_input.take());
    }
    if timing {
        eprintln!(
            "KM_TIMING frontend done @ {:.2}s route={}",
            t_start.elapsed().as_secs_f64(),
            selected_route,
        );
    }

    // The frontend proved the ABox forces an individual into disjoint named
    // classes: inconsistent. The CB engine drops the ABox, so short-circuit.
    if meta.abox_inconsistent {
        if reference_force_enabled() {
            return Err(OrchestrateError::OutOfFragment("KM_REFERENCE_FORCE=1".into()));
        }
        return Ok(ClassificationEvidence {
            classification: Classification {
                approximate: None,
                consistent: false,
                subsumptions: vec![],
                unsatisfiable: vec![],
                dropped: 0,
            },
            grouped_subsumptions: None,
            consistency_certified: true,
        });
    }

    let mut consistency_certified = meta.profile.disjoint_union_abox_candidate
        && (meta.profile.existential_witness_abox_candidate
            || std::env::var_os("KM_DISJOINT_UNION_ABOX_CONSISTENT").is_some());
    // A positive-EL ABox certificate performs the same exact completion needed
    // by an atomic ELC leaf. Retain that result so the leaf does not recompute
    // the complete fixpoint after the certificate extracts consistency.
    let mut certified_el_out: Option<EngineOut> = None;
    // Development gate for the positive-EL ABox certificate. Automatic
    // selection is added only after focused corpus validation proves both its
    // semantic and resource contract.
    if meta.profile.positive_el_abox_materializable
        || std::env::var_os("KM_EL_ABOX_CHECK").is_some()
    {
        if reference_force_enabled() {
            return Err(OrchestrateError::OutOfFragment("KM_REFERENCE_FORCE=1".into()));
        }
        let (input, reloadable): (crate::json_io::JInput, bool) = match cached_input.take() {
            Some(input) => (input, false),
            // The value the frontend wrote to `clauses_path`; the file stays
            // available for the exact retry below.
            None => match positive_el_input.take() {
                Some(input) => (input, true),
                None => (
                    serde_json::from_reader(BufReader::new(File::open(clauses_path.path())?))?,
                    true,
                ),
            },
        };
        let result = if reloadable {
            match crate::elcomplete::positive_abox_classify_compact_merged_with_retry(
                input.clauses,
                &input.nominal_abox,
            ) {
                Ok(result) => result,
                Err(()) => {
                    if std::env::var_os("KM_ELC_DEBUG").is_some() {
                        eprintln!(
                            "KM_EL_ABOX merged over-approximation declined; retrying exact ABox"
                        );
                    }
                    let exact: crate::json_io::JInput =
                        serde_json::from_reader(BufReader::new(File::open(clauses_path.path())?))?;
                    crate::elcomplete::positive_abox_classify_compact(
                        exact.clauses,
                        &exact.nominal_abox,
                    )
                }
            }
        } else {
            crate::elcomplete::positive_abox_classify_compact(input.clauses, &input.nominal_abox)
        };
        match result {
            Some(result) if !result.consistent => {
                return Ok(ClassificationEvidence {
                    classification: Classification {
                        approximate: None,
                        consistent: false,
                        subsumptions: vec![],
                        unsatisfiable: vec![],
                        dropped: 0,
                    },
                    grouped_subsumptions: None,
                    consistency_certified: true,
                });
            }
            Some(result) => {
                consistency_certified = true;
                if selected_route == crate::routing::Route::Elc {
                    if let Some(mut classification) = result.classification {
                        if classification.unresolved.is_empty() {
                            let worker_model_payload = classification
                                .exported_model
                                .take()
                                .map(|m| Arc::new(model_export::WorkerModelPayload::El(m)));
                            certified_el_out = Some(EngineOut {
                                subsumptions: classification.subsumptions,
                                compact_subsumptions: classification.compact,
                                inconsistent: classification.inconsistent,
                                dropped: 0,
                                unresolved: Vec::new(),
                                pair_form: false,
                                worker_model_path: None,
                                worker_model_payload,
                            });
                        }
                    }
                }
            }
            // The profile admits some sources that the completion does not
            // take, for example `∃r⁻.B ⊑ A` with an ABox. The route was chosen
            // on the strength of this certificate, so start again without it.
            None if meta.profile.positive_el_abox_materializable => {
                if timing {
                    eprintln!(
                        "KM_TIMING positive EL ABox certificate declined @ {:.2}s; general route",
                        t_start.elapsed().as_secs_f64()
                    );
                }
                drop(_environment_guard);
                let _without_certificate = crate::routing::EnvironmentGuard::capture();
                std::env::set_var("KM_NO_POSITIVE_EL_ABOX", "1");
                return classify_after_source_rewrites(initial_cfg, ont, retain_grouped_output);
            }
            None => {
                return Err(OrchestrateError::OutOfFragment(
                    "positive EL ABox consistency certificate declined".into(),
                ));
            }
        }
    }

    // SWRL DL-safe rule support (Stage 2): if the ontology has DL-safe rules, run
    // the rule-aware HT consistency check (ABox seeded as named nominal nodes;
    // rules fired over named individuals). We short-circuit ONLY on a detected
    // INCONSISTENCY: then ⊥ subsumes everything and `consistent=false` with an
    // empty subsumption set is the complete, correct answer (this is the
    // 2669/15516 contested-gold case — genuinely inconsistent, gold wrong; see
    // docs/CONTESTED-GOLD.md). A CONSISTENT rule ontology falls THROUGH to normal
    // classification so its class hierarchy is still computed. DL-safety alone
    // does not justify this fall-through: rule conclusions about named
    // individuals can affect nominal class queries. The nominal-data-rule
    // regression records this remaining completeness obligation. Inert when
    // the ontology has no rule (`rules_consistency` returns None). Opt out with
    // KM_NO_HT_RULES.
    // Ground clauses the rule worker certified that the atomic CB taxonomy
    // below may drop without affecting its answer (see the `Some(true)` arm).
    let mut certified_ground_clauses = 0usize;
    // The rule-aware classification ran past its budget: classify the
    // rule-free ontology first, then let the rule worker confirm the rest.
    let mut deferred_rule_taxonomy = false;
    // Explicit native-bridge rule execution (`KM_NATIVE_BRIDGE_RULES=1`,
    // `KM_ROUTE=ht_bridge`, or manual `KM_HT_ONLY=bridge`). Handled outside
    // `if cfg.ht_rules` because `Route::HtBridge`'s bundle sets
    // `KM_NO_HT_RULES=1` to suppress the legacy `rules_consistency` precheck;
    // respect only a caller-supplied `KM_NO_HT_RULES` (`user_no_ht_rules`).
    let explicit_native_bridge_rules = !reference_force_enabled()
        && !user_no_ht_rules
        && (std::env::var_os("KM_NATIVE_BRIDGE_RULES").is_some()
            || selected_route == crate::routing::Route::HtBridge
            || (selected_route == crate::routing::Route::Manual
                && std::env::var("KM_HT_ONLY").as_deref() == Ok("bridge")));
    if explicit_native_bridge_rules
        && meta.profile.source.rule_axioms > 0
        && !crate::tableau::ht_lean_certification_requested()
        && std::env::var_os("KM_NO_NATIVE_BRIDGE_RULES").is_none()
    {
        match try_native_bridge_for_rules(
            ont,
            clauses_path.path(),
            &meta,
            retain_grouped_output,
            timing,
            t_start,
        )? {
            NativeBridgeRulesOutcome::Answered(evidence) => return Ok(evidence),
            NativeBridgeRulesOutcome::NoExecutableRules => {}
            NativeBridgeRulesOutcome::Declined(reason) => {
                if std::env::var_os("KM_NATIVE_BRIDGE_RULES").is_some()
                    || selected_route == crate::routing::Route::HtBridge
                {
                    return Err(OrchestrateError::OutOfFragment(format!(
                        "native HT bridge declined the DL-safe rule input: {reason}"
                    )));
                }
            }
        }
    }
    if cfg.ht_rules && !reference_force_enabled() {
        // Rule conclusions about named individuals reach class queries only
        // through a nominal or the universal role. Then the worker classifies
        // the rule-aware input instead of only checking it, and its taxonomy
        // is the answer (docs/DL-SAFE-RULES.md, "Rule-aware taxonomy beside a
        // nominal"); `KM_RULES_NO_TAXONOMY=1` restores the earlier
        // consistency-only check, whose taxonomy then counts the rules as
        // dropped.
        let rule_taxonomy = rules_reach_class_queries(&meta.profile)
            && std::env::var_os("KM_RULES_NO_TAXONOMY").is_none();
        // Schedule: the rule-aware classification alone first, within a
        // budget (`KM_RULES_TAXONOMY_BUDGET_S`, default 10 s); it answers
        // most inputs in milliseconds where the CB route takes much longer.
        // The rule tableau has no backjumping, so a subsumption test can
        // explode where the CB route is fast; past the budget the CB
        // taxonomy runs first and the rule worker then confirms only the
        // candidates CB did not establish (`deferred_rule_taxonomy` below).
        // Both schedules publish the same exact answer.
        let classify_now = rule_taxonomy && !meta.one_sorted_data_successors;
        let budget = std::env::var("KM_RULES_TAXONOMY_BUDGET_S")
            .ok()
            .and_then(|v| v.parse::<f64>().ok())
            .filter(|v| v.is_finite() && *v >= 0.0)
            .unwrap_or(10.0);
        let native_rules_fallback_allowed = !crate::tableau::ht_lean_certification_requested()
            && !rules_route_first_requested(|key| std::env::var_os(key))
            && std::env::var_os("KM_RULES_INERT_CERT").is_none()
            && std::env::var_os("KM_NO_NATIVE_BRIDGE_RULES").is_none();
        let mut verdict = match rules_consistency(
            cfg,
            clauses_path.path(),
            &meta,
            false,
            RuleTaxonomyRequest {
                classify: classify_now,
                budget: Some(std::time::Duration::from_secs_f64(budget)),
                known: None,
            },
        ) {
            Ok(v) => v,
            Err(err @ OrchestrateError::OutOfFragment(_)) if native_rules_fallback_allowed => {
                if let NativeBridgeRulesOutcome::Answered(evidence) = try_native_bridge_for_rules(
                    ont,
                    clauses_path.path(),
                    &meta,
                    retain_grouped_output,
                    timing,
                    t_start,
                )? {
                    return Ok(evidence);
                }
                return Err(err);
            }
            Err(err) => return Err(err),
        };
        if verdict.as_ref().is_some_and(|v| v.timed_out) {
            if native_rules_fallback_allowed {
                if let NativeBridgeRulesOutcome::Answered(evidence) = try_native_bridge_for_rules(
                    ont,
                    clauses_path.path(),
                    &meta,
                    retain_grouped_output,
                    timing,
                    t_start,
                )? {
                    return Ok(evidence);
                }
            }
            deferred_rule_taxonomy = true;
            verdict = rules_consistency(cfg, clauses_path.path(), &meta, false, RuleTaxonomyRequest::default())?;
        }
        let taxonomy = verdict.as_mut().and_then(|v| v.taxonomy.take());
        let executable_rules = verdict.as_ref().is_some_and(|v| v.executable_rules);
        let represented_ground = verdict.as_ref().map_or(0, |v| v.represented_ground_clauses);
        // The rule worker reads `__nom__` proxies as nominals over this clause
        // stream. When the stream is one-sorted beside a TBox nominal and data
        // properties (`one_sorted_data_successors`), its data successors fall
        // under `⊤ ⊑ {a}`-style facts and the stream is stronger than the
        // ontology: an inconsistency found there is not exact (m2197 with a
        // binary DL-safe rule). The taxonomy below does not apply the rules,
        // so it cannot decide the question either: fail closed. A consistent
        // verdict of the stronger stream stays sound.
        if meta.one_sorted_data_successors && verdict.as_ref().is_some_and(|v| !v.consistent) {
            return Err(OrchestrateError::OutOfFragment(
                "DL-safe rule consistency read data successors as objects beside a nominal; \
                 its inconsistency would not be exact"
                    .into(),
            ));
        }
        // A taxonomy read from the one-sorted stream would be as inexact as
        // its inconsistency, and the rule-free taxonomy below misses rule
        // conclusions that reach class queries: refuse.
        if rule_taxonomy && meta.one_sorted_data_successors && executable_rules {
            return Err(OrchestrateError::OutOfFragment(
                "DL-safe rules reach class queries through a nominal, and the rule worker \
                 input reads data successors as objects; neither its verdict nor its \
                 taxonomy would be exact"
                    .into(),
            ));
        }
        match verdict.map(|v| v.consistent) {
            Some(false) => {
                if timing {
                    eprintln!(
                        "KM_TIMING rules-consistency done @ {:.2}s consistent=false",
                        t_start.elapsed().as_secs_f64(),
                    );
                }
                return Ok(ClassificationEvidence {
                    classification: Classification {
                        approximate: None,
                        consistent: false,
                        subsumptions: vec![],
                        unsatisfiable: vec![],
                        dropped: 0,
                    },
                    grouped_subsumptions: None,
                    consistency_certified: true,
                });
            }
            Some(true) if taxonomy.is_some() => {
                let classification = rule_taxonomy_classification(
                    taxonomy.expect("checked by the guard"),
                    &meta,
                );
                if std::env::var_os("KM_EXPORT_MODEL_ACTIVE").is_some() {
                    if !classification.consistent {
                        model_export::record_inconsistent();
                    } else {
                        model_export::record_declined(
                            "answered via DL-safe rules taxonomy route".into(),
                        );
                    }
                }
                if timing {
                    eprintln!(
                        "KM_TIMING rules-consistency rule-aware taxonomy done @ {:.2}s subsumptions={} unsatisfiable={}",
                        t_start.elapsed().as_secs_f64(),
                        classification.subsumptions.len(),
                        classification.unsatisfiable.len(),
                    );
                }
                return Ok(ClassificationEvidence {
                    classification,
                    grouped_subsumptions: None,
                    consistency_certified: true,
                });
            }
            Some(true) => {
                consistency_certified = true;
                // The taxonomy below does not apply the rules. Rules conclude
                // only facts about named individuals, so for a consistent
                // ontology without nominals the class taxonomy is that of the
                // rule-free ontology (a model of the rules and ABox, disjoint
                // union with a TBox countermodel, refutes every non-entailed
                // subsumption). A nominal (`ObjectOneOf`, `ObjectHasValue`,
                // a realization probe, the universal-role hub) lets rule
                // conclusions reach class queries: count the rules then.
                let source = &meta.profile.source;
                // Only executable rules are outside the clause stream; the
                // normalized ones are ordinary clauses of the taxonomy below.
                if deferred_rule_taxonomy {
                    // Completed after the CB taxonomy, before output mapping.
                } else if rules_reach_class_queries(&meta.profile) && executable_rules {
                    let rules = source.rule_axioms.max(1);
                    RULES_OUTSIDE_TAXONOMY.with(|u| u.set(u.get() + rules));
                    if timing {
                        eprintln!("KM_TIMING rules-consistency: {rules} rule(s) not applied to a nominal taxonomy");
                    }
                } else if !meta.profile.expressivity.universal_role
                    && std::env::var_os("KM_NOMINALS").is_none()
                {
                    // By the same disjoint-union argument the ground ABox
                    // changes no class subsumption of this consistent,
                    // nominal-free ontology without the universal role; the
                    // rule worker represented it (`dropped == 0`) for the
                    // consistency verdict. Outside nominal mode the CB worker
                    // drops exactly the clauses with an individual term
                    // (`reasoner::OntologyBuilder::term`), so they are not
                    // an omission of the published answer.
                    certified_ground_clauses = represented_ground;
                }
            }
            None => {}
        }
    }

    // Owned declaration set consumed by the CB-to-HT conversion. A declared
    // class is always a query even when its spelling resembles an internal
    // frontend symbol.
    // Only HT/tableau and the historical portfolio consume an owned query set.
    // Atomic EL/CB return before those branches and use the borrowed `named`
    // lookup below for output mapping, so cloning every class here is dead work.
    let mut named_set: HashSet<String> = if matches!(
        &cfg.mechanism,
        Mechanism::Ht | Mechanism::Tableau | Mechanism::Portfolio
    ) {
        meta.named.iter().cloned().collect()
    } else {
        HashSet::new()
    };
    // The inert-role ABox certificate replaces each individual's complete
    // named-type conjunction by one private satisfiability probe. Production
    // must classify those probes as well as public names, otherwise an
    // asserted conjunction such as A(a), B(a), A ⊓ B ⊑ ⊥ is never queried and
    // the projected consistency check below cannot observe its clash. Probe
    // names remain private and are filtered from the published taxonomy.
    if meta.profile.inert_role_abox_probe_candidate {
        named_set.extend(meta.asserted_classes.iter().cloned());
    }
    // EL fast path (elc) when the RBox is EL-safe, else the CB engine. The
    // certified-elc portfolio (KM_ELC_PORTFOLIO) skips the bare elc and the
    // forced attempt — it races a certified elc against the engine below.
    // The QO router runs the hybrid certify as the HT arm in the SAME
    // correctness-aware FALLBACK mode as the normal HT race: CB (the trusted
    // sound+complete engine) is preferred whenever it finishes, and the HT
    // certify is taken ONLY when CB errors or runs past KM_HT_BUDGET_S. This is
    // what makes the router safe even though the kpset certify is not guaranteed
    // complete on every inverse ont (e.g. ore_ont_15098: the certify yields 939,
    // CB yields the correct 951 — fallback keeps CB's answer; race mode wrongly
    // let the faster incomplete certify win). On a CB-timeout ont (7581) CB never
    // finishes, so the certify (done in ~31s) is taken and the ont is recovered.
    let ht_mode: &str = cfg.ht_mode.as_str();
    engine_run::reset_cancel();
    let atomic_attempt = if matches!(cfg.mechanism, Mechanism::Elc) && !reference_force_enabled() {
        certified_el_out
            .take()
            .map(Some)
            .map(Ok)
            .unwrap_or_else(|| {
                run_atomic_mechanism(
                    cfg,
                    ont,
                    clauses_path.path(),
                    elc_input_path,
                    &named_set,
                    selected_route,
                    &meta,
                    &mut cached_input,
                )
            })
    } else {
        run_atomic_mechanism(
            cfg,
            ont,
            clauses_path.path(),
            elc_input_path,
            &named_set,
            selected_route,
            &meta,
            &mut cached_input,
        )
    };
    // Only the atomic CB worker is known to read this clause file outside
    // nominal mode; a portfolio arm may answer from another clause set.
    let atomic_cb = matches!(cfg.mechanism, Mechanism::Cb);
    let atomic_out = match atomic_attempt {
        Ok(out) => out,
        Err(_error) if selected_route == crate::routing::Route::CertifiedElProduction => {
            // The source gate is only a scheduling hint. A certificate refusal,
            // resource failure, or worker error must retain the exact automatic
            // coverage by rerunning the established absorbed production route.
            crate::routing::Route::ProductionAll.apply_environment();
            std::env::set_var("KM_ROUTE", crate::routing::Route::ProductionAll.as_str());
            let fallback_cfg = initial_cfg.refresh_from_env();
            return classify_with_evidence_mode(&fallback_cfg, ont, retain_grouped_output);
        }
        Err(_error) if automatic_requested => {
            if timing {
                eprintln!(
                    "KM_TIMING atomic route {} declined @ {:.2}s: {}",
                    selected_route,
                    t_start.elapsed().as_secs_f64(),
                    _error
                );
            }
            let Some(fallback) =
                crate::routing::automatic_atomic_fallback(selected_route, &meta.profile)
            else {
                return Err(_error);
            };
            fallback.apply_environment();
            std::env::set_var("KM_ROUTE", fallback.as_str());
            let fallback_cfg = initial_cfg.refresh_from_env();
            return classify_with_evidence_mode(&fallback_cfg, ont, retain_grouped_output);
        }
        Err(error) => return Err(error),
    };
    let mut out: EngineOut = match atomic_out {
        Some(mut out) => {
            if atomic_cb && certified_ground_clauses > 0 {
                out.dropped = out.dropped.saturating_sub(certified_ground_clauses);
            }
            out
        }
        None => {
            engine_run::reset_cancel();
            if reference_force_enabled() {
                return Err(OrchestrateError::OutOfFragment(
                    "KM_REFERENCE_FORCE=1".into(),
                ));
            }
            // The 3 ORE giants OOM under the concurrent elc-portfolio race (it runs CB
            // and elc side by side); keep them on the safe single-arm paths (bare elc
            // when EL-safe, else the CB stack) by suppressing the portfolio for them.
            let is_giant = std::fs::metadata(ont)
                .map(|m| m.len() > 100_000_000)
                .unwrap_or(false);
            // KM_TAB_RACE is an explicitly selected alternative portfolio. A later
            // certified-EL integration accidentally shadowed `cb_stack` (the only
            // place the lazy tableau is composed) on every non-giant ontology.
            // Suppress that outer EL race when tableau racing is requested; the
            // normal bare-EL fast path still gets first refusal, and a non-EL input
            // reaches the documented absorbed-CB-vs-tableau procedure below.
            // An explicitly selected sequential certificate route is itself
            // fail-closed: ELC may answer only after certifying completeness,
            // and every residue is discharged by exact CB.  Publication-safe
            // and giant-file gates are scheduling hints for the concurrent
            // default race, not semantic prerequisites for this memory-first
            // route.
            let sequential_elc = cfg.elc
                && !meta.profile.inert_role_abox_probe_candidate
                && std::env::var_os("KM_ELC_SEQUENTIAL").is_some();
            let portfolio_on = sequential_elc
                || use_elc_portfolio(
                    cfg.elc && elc_source_publication_safe(&meta.profile),
                    cfg.elc_portfolio,
                    is_giant,
                    cfg.tab_race,
                );
            let mut out: Option<EngineOut> = None;
            let (elc_prog, elc_pre) = cfg.elc_cmd();

            // In-process elc fast path for SMALL EL-safe ontologies: run elc as a
            // library call and, when it fully certifies, skip the portfolio race
            // entirely (no CB/HT/elc-cert forks). Equivalent to the trusted
            // bare-elc branch below; elc reporting not-EL (None) falls straight
            // through to the existing logic unchanged. Gated by size so the
            // giants keep their isolated-subprocess elc. Opt out KM_NO_INPROC_ELC.
            let inproc_ok = std::env::var_os("KM_NO_INPROC_ELC").is_none();
            let small = std::fs::metadata(ont)
                .map(|m| m.len() < INPROC_ELC_MAX)
                .unwrap_or(false);
            if cfg.elc
                && inproc_ok
                && small
                && meta.el_rbox_safe
                && elc_source_publication_safe(&meta.profile)
            {
                out = try_inproc_elc(cfg, clauses_path.path(), cached_input.take())?;
                if timing && out.is_some() {
                    eprintln!(
                        "KM_TIMING in-process elc done @ {:.2}s (no race)",
                        t_start.elapsed().as_secs_f64()
                    );
                }
            }
            drop(cached_input.take());

            if cfg.elc
                && out.is_none()
                && meta.el_rbox_safe
                && !portfolio_on
                && elc_source_publication_safe(&meta.profile)
            {
                // bare elc: it decides EL-membership itself (exit 3 ⇒ not EL).
                let res = engine_run::run_engine_supervised(
                    cfg,
                    &elc_prog,
                    &elc_pre,
                    elc_input_path,
                    None,
                    None,
                    None,
                    &[("KM_ELC_OUTPUT_BINARY", "1")],
                    false,
                )?;
                out = handle_elc_result(cfg, res, clauses_path.path())?;
                if out.is_none() {
                    // EL-safe RBox but a non-EL TBox residual (covering disjunction /
                    // nominal / cardinality), so cert-off elc bailed before saturating.
                    // This branch is reached only when the portfolio is suppressed —
                    // i.e. for the >100MB giants, where racing CB and elc concurrently
                    // would OOM. Retry elc alone with the repair certificate: when the
                    // canonical EL model certifies the residual (an inert/covering
                    // disjunction whose EL answer is already complete — exactly what
                    // ELK computes by dropping the non-EL axioms), elc answers soundly
                    // in EL time and memory instead of the CB engine blowing up.
                    // Bounded by wall+RSS so a failing certificate still falls through
                    // to CB. Recovers EL-safe giants 15803, 6212 (240s/18GB timeout →
                    // ~25s/82s at 1.2GB, gold-clean) while leaving the pure-EL giants
                    // (no residual, solved on the first attempt) untouched.
                    let res = engine_run::run_engine_supervised(
                        cfg,
                        &elc_prog,
                        &elc_pre,
                        elc_input_path,
                        None,
                        Some(cfg.elc_force_mem_gb),
                        Some(cfg.elc_force_budget_s),
                        &[("KM_ELC_CERT", "2"), ("KM_ELC_OUTPUT_BINARY", "1")],
                        false,
                    )?;
                    if !(res.oom || res.timed_out) {
                        out = handle_elc_result(cfg, res, clauses_path.path())?;
                    }
                }
            } else if cfg.elc
                && !meta.el_rbox_safe
                && !portfolio_on
                && cfg.elc_force
                && !meta.profile.inert_role_abox_probe_candidate
            {
                // KM_ELC_FORCE: attempt elc on a non-EL-safe RBox; only a passing
                // completeness certificate lets it answer, and a failing attempt can
                // be arbitrarily expensive, so bound it by wall clock + RSS. Hitting
                // either bound falls through to the CB engine exactly like exit 3.
                let res = engine_run::run_engine_supervised(
                    cfg,
                    &elc_prog,
                    &elc_pre,
                    clauses_path.path(),
                    None,
                    Some(cfg.elc_force_mem_gb),
                    Some(cfg.elc_force_budget_s),
                    &[("KM_ELC_CERT", "2"), ("KM_ELC_OUTPUT_BINARY", "1")],
                    false,
                )?;
                if !(res.oom || res.timed_out) {
                    out = handle_elc_result(cfg, res, clauses_path.path())?;
                }
            }
            // Nominal mode + small-interval IEEE CB fallback: the CB engine
            // reads a copy of the clause set with the negation-free base cell
            // encoding (when `ieee_thresholds` rewrote `1..=CB_BASE_MAX_INTERVALS`
            // intervals for the HT/hybrid route) and with the inert object sorts
            // released and universal definers eliminated (same named answers;
            // see `nominal_cb_clause_input`). Both copies are built lazily ONLY
            // when a CB arm actually starts, so schedules answered by HT/bridge
            // never pay for them. HT workers keep `clauses_path`; the EL
            // certificate racer gets the un-released CB base copy when it runs.
            let cb_input =
                |run: &dyn Fn(&Path, &Path, bool) -> Result<EngineOut, OrchestrateError>| {
                    let cb_base_ieee = cb_base_clauses_via_ofn_if_ieee_thresholds(cfg, ont, &meta);
                    let cb_base_path = cb_base_ieee
                        .as_ref()
                        .map_or(clauses_path.path(), |copy| copy.path());
                    let suppress_ieee = cb_base_ieee.is_some();
                    with_nominal_cb_input(cb_base_path, &meta, &|path| {
                        run(cb_base_path, path, suppress_ieee)
                    })
                };
            // In-process CB engine fast path for SMALL NON-EL HORN ontologies: run
            // the trusted CB engine as a library call and, when it finishes, skip
            // the fork/race entirely. Eligible when the ont is small (same file
            // gate as in-process elc) and NOT EL-safe (EL-safe small onts already
            // took the in-process elc above). The rule + Horn (no-blowup) gates and
            // soundness argument live in `try_inproc_engine`. Opt out
            // KM_NO_INPROC_ENGINE.
            if out.is_none()
                && small
                && !meta.el_rbox_safe
                && std::env::var_os("KM_NO_INPROC_ENGINE").is_none()
            {
                // Directly retaining frontend-built vectors wins both time and
                // memory for EL completion, which consumes them. CB first
                // interns borrowed clauses into a second representation; drop
                // the cache and keep its established right-sized JSON handoff.
                drop(cached_input.take());
                let budget_s: f64 = std::env::var("KM_INPROC_ENGINE_BUDGET_S")
                    .ok()
                    .and_then(|s| s.parse().ok())
                    .unwrap_or(4.0);
                let cb_only_ok = meta.profile.source.logical_axioms <= 1_500
                    && !matches!(
                        selected_route,
                        crate::routing::Route::CertifiedNominals | crate::routing::Route::Nominals
                    );
                // The race below runs an HT-first phase only with cfg.ht_race.
                let spawn_probe = || {
                    race::HtFirstProbe::spawn(cfg, clauses_path.path(), &named_set, ht_mode)
                };
                let released = nominal_cb_clause_input_or_keep(clauses_path.path(), &meta)?;
                out = try_inproc_engine(
                    released.as_ref().map_or(clauses_path.path(), |copy| copy.path()),
                    std::time::Duration::from_secs_f64(budget_s),
                    cfg.ht_race
                        .then_some(&spawn_probe as &dyn Fn() -> Option<race::HtFirstProbe>),
                    cb_only_ok,
                )?;
                drop(released);
                if timing && out.is_some() {
                    eprintln!(
                        "KM_TIMING in-process engine done @ {:.2}s (no race)",
                        t_start.elapsed().as_secs_f64()
                    );
                }
            }

            match out {
                Some(o) => o,
                None => {
                    if portfolio_on && cfg.ht_race {
                        // Combined router: HT races against (CB-adaptive vs certified
                        // elc). Per ont, whichever sound+complete arm finishes first
                        // wins; in fallback mode HT answers only when the CB/elc arm
                        // fails or runs past budget (monotone-safe). This reaches the
                        // union of the HT and elc-portfolio recoveries in one pass.
                        race::race_cb_vs_ht(
                            cfg,
                            clauses_path.path(),
                            &named_set,
                            ht_mode,
                            |budget| {
                                cb_input(&|cb_base_path, path, suppress_ieee| {
                                    let path = if cfg.elc { cb_base_path } else { path };
                                    race::race_adaptive_vs_elc_with_ieee(
                                        cfg,
                                        ont,
                                        path,
                                        budget.clone(),
                                        suppress_ieee,
                                    )
                                })
                            },
                        )?
                    } else if portfolio_on {
                        // race the certified EL path against the context engine; both
                        // are sound+complete so the first finisher wins. Reserve a core
                        // (only when KM_THREADS is unset) for the certificate racer.
                        let th = race::elc_portfolio_threads(cfg);
                        cb_input(&|cb_base_path, path, suppress_ieee| {
                            let path = if cfg.elc { cb_base_path } else { path };
                            race::race_adaptive_vs_elc_with_ieee(
                                cfg,
                                ont,
                                path,
                                race::ThreadBudget::ready(th),
                                suppress_ieee,
                            )
                        })?
                    } else if cfg.ht_race {
                        // race the whole CB stack against the KM_HT hypertableau.
                        // Inert-role ABox probes exist only in `clauses_path`
                        // (re-running `ofn` via `run_ofn_plain` under the
                        // frozen route would omit them), so disable the plain
                        // re-parse probe for that path.
                        let allow_plain_ofn_probe = !meta.profile.inert_role_abox_probe_candidate;
                        race::race_cb_vs_ht(
                            cfg,
                            clauses_path.path(),
                            &named_set,
                            ht_mode,
                            |budget| {
                                cb_input(&|cb_base_path, path, suppress_ieee| {
                                    cb_stack(
                                        cfg,
                                        ont,
                                        clauses_path.path(),
                                        cb_base_path,
                                        path,
                                        &named_set,
                                        budget.clone(),
                                        allow_plain_ofn_probe,
                                        suppress_ieee,
                                    )
                                })
                            },
                        )?
                    } else {
                        let allow_plain_ofn_probe = !meta.profile.inert_role_abox_probe_candidate;
                        cb_input(&|cb_base_path, path, suppress_ieee| {
                            cb_stack(
                                cfg,
                                ont,
                                clauses_path.path(),
                                cb_base_path,
                                path,
                                &named_set,
                                race::ThreadBudget::ready(cfg.threads),
                                allow_plain_ofn_probe,
                                suppress_ieee,
                            )
                        })?
                    }
                }
            }
        }
    };

    if timing {
        let subs_keys = out
            .compact_subsumptions
            .as_ref()
            .map_or(out.subsumptions.len(), |compact| compact.rows.len());
        eprintln!(
            "KM_TIMING engine block done @ {:.2}s (subs_keys={})",
            t_start.elapsed().as_secs_f64(),
            subs_keys
        );
    }
    if deferred_rule_taxonomy && !out.inconsistent {
        out = complete_rule_taxonomy(cfg, clauses_path.path(), &meta, out)?;
        out.worker_model_path = None;
        out.worker_model_payload = Some(Arc::new(model_export::WorkerModelPayload::Declined(
            "answered via hybrid CB + DL-safe rules taxonomy route".into(),
        )));
        if timing {
            eprintln!(
                "KM_TIMING rules-consistency rule-aware taxonomy completed after CB @ {:.2}s",
                t_start.elapsed().as_secs_f64()
            );
        }
    }
    if (meta.profile.existential_witness_abox_candidate
        || meta.profile.atomic_class_abox_candidate
        || meta.profile.inert_role_abox_probe_candidate)
        && out.dropped != 0
    {
        return Err(OrchestrateError::OutOfFragment(format!(
            "projected ABox requires a complete TBox result; worker dropped {} clause(s)",
            out.dropped
        )));
    }
    if reference_force_enabled() {
        return Err(OrchestrateError::OutOfFragment("KM_REFERENCE_FORCE=1".into()));
    }
    map_engine_out_to_evidence(
        out,
        &meta,
        retain_grouped_output,
        consistency_certified,
        timing,
    )
}

/// Whether the finite-cover route may answer: not under a route the caller
/// forced at start-up (`KM_ROUTE` other than `auto`), and not when
/// `KM_NO_FINITE_COVER` is set. Read once.
fn finite_cover_enabled() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| {
        std::env::var_os("KM_NO_FINITE_COVER").is_none()
            && match std::env::var("KM_ROUTE") {
                Err(_) => true,
                Ok(route) => route.is_empty() || route == "auto",
            }
    })
}

/// Whether this run must produce certificates or an exported model, which
/// the finite-cover route does not emit; the route then declines and a
/// certifying route answers. Certificates are consumed under
/// `KM_LEAN_CHECKERS` (`lean_checkers::active`), `KM_REQUIRE_LEAN_CHECKERS`,
/// certified CB (`KM_CB_LEAN_REQUIRED`, `KM_CB_CERT_BUNDLE`), and a model under
/// `--export-model` (`KM_EXPORT_MODEL_ACTIVE` without the realization's own
/// ABox-only capture `KM_EXPORT_ABOX_ONLY`, after which realization runs its
/// exact probe path when no model is recorded).
/// Wall-clock budget of the rules-first attempt (`KM_RULES_FIRST_BUDGET_S`,
/// default 30 s, `0` for none). Past it the ground-rule reduction answers,
/// so a certificate request makes a run at most this much slower than the
/// default schedule (plus the reduction's own time). The rules route answers
/// the gate fixtures and ore_ont_7278 within a few seconds; on ore_ont_2526,
/// 6615 and 15063 its CB taxonomy worker ran to the RSS limit (54 s) or past
/// 240 s where the reduction answers in about a second.
const RULES_FIRST_BUDGET_S: u64 = 30;

fn rules_first_budget() -> Option<std::time::Duration> {
    let seconds = std::env::var("KM_RULES_FIRST_BUDGET_S")
        .ok()
        .and_then(|value| value.parse::<u64>().ok())
        .unwrap_or(RULES_FIRST_BUDGET_S);
    (seconds > 0).then(|| std::time::Duration::from_secs(seconds))
}

/// Set by the rules-first schedule for its nested classification, which
/// must not try the ground-rule reduction again.
const GROUND_RULE_SOURCE_DEFERRED_ENV: &str = "KM_GROUND_RULE_SOURCE_DEFERRED";

/// Whether a rule ontology takes the certified rules route before the
/// ground-rule reduction (docs/V1.7.0-RULES-SHOIQ.md): only when a rules
/// certificate is requested explicitly (`KM_RULES_LEAN_CERT`,
/// `KM_RULES_LEAN_CHECKER`, `KM_RULES_INERT_CERT`,
/// `KM_RULES_INERT_LEAN_CHECKER`) or with `KM_RULES_ROUTE_FIRST=1`. The
/// general certificate modes (`KM_LEAN_CHECKERS` and the others of
/// [`finite_cover_certificate_mode`]) write no rules certificate, so there
/// the attempt would only cost time; they keep the reduction, which records
/// its `cannot_check` event. An HT certificate request skips the reduction
/// altogether (see the caller).
fn rules_route_first_requested(env: impl Fn(&str) -> Option<std::ffi::OsString>) -> bool {
    let set = |key: &str| env(key).is_some_and(|v| !v.is_empty());
    set("KM_RULES_LEAN_CERT")
        || set("KM_RULES_LEAN_CHECKER")
        || set("KM_RULES_INERT_CERT")
        || set("KM_RULES_INERT_LEAN_CHECKER")
        || env("KM_RULES_ROUTE_FIRST").is_some_and(|v| v != "0")
}

fn finite_cover_certificate_mode(env: impl Fn(&str) -> Option<std::ffi::OsString>) -> bool {
    let set = |key: &str| env(key).is_some_and(|v| !v.is_empty());
    set(crate::lean_checkers::DIR_ENV)
        || set("KM_REQUIRE_LEAN_CHECKERS")
        || set("KM_CB_LEAN_REQUIRED")
        || set("KM_CB_CERT_BUNDLE")
        || set("KM_CB_CBALG_CHECKER")
        || (set("KM_EXPORT_MODEL_ACTIVE") && !set("KM_EXPORT_ABOX_ONLY"))
}

/// The finite-cover route (docs/V1.7.0-NOMINAL-COVER.md): an ontology with
/// `⊤ ⊑ {o1, …, ok}`, k ≤ 4, is classified by search over its finite
/// interpretations (`finite_cover::classify_cover`). Runs once per outermost
/// classification, before every other route; `None` when it declines.
fn finite_cover_evidence(
    ont: &Path,
    meta: &frontend_run::Meta,
    retain_grouped_output: bool,
    timing: bool,
    t_start: std::time::Instant,
) -> Result<Option<ClassificationEvidence>, OrchestrateError> {
    // Syntactic gate first: the frontend's source profile counts the cover
    // axioms in its single streaming pass, so an input without a cover costs
    // one integer test here and is never read again.
    if meta.profile.source.top_nominal_covers == 0
        || !finite_cover_enabled()
        || finite_cover_certificate_mode(|key| std::env::var_os(key))
        || reference_force_enabled()
        || CLASSIFY_DEPTH.with(|d| d.get()) != 1
        || !meta.dropped_source_axioms.is_empty()
        || meta.uncarried_data_assertions > 0
        || !meta.data_roles.is_empty()
    {
        return Ok(None);
    }
    let _ = meta;
    let text = {
        let prepared = input::prepare_for_reasoning(ont)?;
        std::fs::read_to_string(prepared.path())?
    };
    if !text.contains("ObjectOneOf") {
        return Ok(None);
    }
    let answer = match finite_cover::classify_cover(&text) {
        Ok(answer) => answer,
        Err(reason) => {
            if timing {
                eprintln!("KM_TIMING finite cover declined: {}", reason.0);
            }
            return Ok(None);
        }
    };
    if timing {
        eprintln!(
            "KM_TIMING finite cover answered @ {:.2}s (consistent={}, classes={}, partitions={}, solves={})",
            t_start.elapsed().as_secs_f64(),
            answer.consistent,
            answer.supers.len(),
            answer.partitions,
            answer.solves,
        );
    }
    let export = std::env::var_os("KM_EXPORT_MODEL_ACTIVE").is_some();
    if !answer.consistent {
        if export {
            model_export::record_inconsistent();
        }
        return Ok(Some(ClassificationEvidence {
            classification: Classification {
                approximate: None,
                consistent: false,
                subsumptions: vec![],
                unsatisfiable: vec![],
                dropped: 0,
            },
            grouped_subsumptions: None,
            consistency_certified: true,
        }));
    }
    // The publication convention of `map_engine_out_to_evidence`: rows by
    // full IRI, no self rows, unsatisfiable classes listed (not their rows).
    let mut grouped: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut unsat: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
    for (class, supers) in answer.supers {
        match supers {
            None => {
                unsat.insert(class);
            }
            Some(supers) => {
                let row: Vec<String> = supers.into_iter().filter(|s| *s != class).collect();
                if !row.is_empty() {
                    grouped.entry(class).or_default().extend(row);
                }
            }
        }
    }
    for row in grouped.values_mut() {
        row.sort_unstable();
        row.dedup();
    }
    if export {
        model_export::record_declined("the finite-cover route exports no model".into());
    }
    let _ = retain_grouped_output;
    timing_mark("output mapping done");
    Ok(Some(ClassificationEvidence {
        classification: Classification {
            approximate: None,
            consistent: true,
            subsumptions: flatten_grouped_subsumptions(grouped),
            unsatisfiable: unsat.into_iter().collect(),
            dropped: 0,
        },
        grouped_subsumptions: None,
        consistency_certified: true,
    }))
}

fn map_engine_out_to_evidence(
    out: EngineOut,
    meta: &frontend_run::Meta,
    retain_grouped_output: bool,
    consistency_certified: bool,
    timing: bool,
) -> Result<ClassificationEvidence, OrchestrateError> {
    map_engine_out_to_evidence_inner(
        out,
        meta,
        retain_grouped_output,
        consistency_certified,
        timing,
        true,
    )
}

/// Partial lower-bound projection for `anytime::to_answer`: never claims
/// `consistent: true` (the caller overwrites `consistent: None, complete: false`
/// unless an inconsistency is proved), so the complete-worker probe coverage
/// guard does not apply here while unsatisfiable probes still certify
/// inconsistency and internal probe names remain stripped.
pub(super) fn map_partial_engine_out_to_evidence(
    out: EngineOut,
    meta: &frontend_run::Meta,
    retain_grouped_output: bool,
    consistency_certified: bool,
    timing: bool,
) -> Result<ClassificationEvidence, OrchestrateError> {
    map_engine_out_to_evidence_inner(
        out,
        meta,
        retain_grouped_output,
        consistency_certified,
        timing,
        false,
    )
}

fn map_engine_out_to_evidence_inner(
    mut out: EngineOut,
    meta: &frontend_run::Meta,
    retain_grouped_output: bool,
    consistency_certified: bool,
    timing: bool,
    require_probe_coverage: bool,
) -> Result<ClassificationEvidence, OrchestrateError> {
    // Publication coverage guard (docs/ROUTING.md, "Publication coverage
    // guard"): a worker answer that has no row for some declared class has
    // not answered that class, and publishing it would report the class with
    // no superclasses. Decline instead. Pair-form answers have no rows and
    // are outside the guard.
    if !out.inconsistent && !out.pair_form {
        if let Some(missing) = undeclared_coverage(&out, &meta.declared) {
            if timing {
                eprintln!(
                    "KM_TIMING coverage guard fired: worker answer omits {} declared class(es)",
                    missing.len()
                );
            }
            return Err(OrchestrateError::OutOfFragment(format!(
                "coverage guard: the worker answer omits {} declared class(es) (first: {})",
                missing.len(),
                missing[0]
            )));
        }
    }
    // Inert-role ABox probe coverage guard (fail closed): every probe
    // `__km_abox_probe_N` asserts `P_a ⊑ C` for at least one non-builtin named
    // class `C`, so every complete worker (row-form CB/ELC or pair-form HT)
    // must emit a subject row for every probe when claiming consistency. If any
    // worker omitted a probe (e.g. treated it as internal), refuse to publish
    // rather than risk an unsound `consistent: true`.
    if require_probe_coverage {
        if meta.profile.inert_role_abox_probe_candidate && !out.inconsistent {
            if let Some(missing) = undeclared_coverage(&out, &meta.asserted_classes) {
                if timing {
                    eprintln!(
                        "KM_TIMING probe coverage guard fired: worker answer omits {} inert-role ABox probe(s)",
                        missing.len()
                    );
                }
                return Err(OrchestrateError::OutOfFragment(format!(
                    "inert-role ABox probe guard: the worker answer omits {} internal ABox consistency probe(s)",
                    missing.len()
                )));
            }
        }
    }
    // Certified classification: the audit maps the checked rows with the
    // same tables before publication (`cbalg_audit`).
    cbalg_audit::record_names(&meta.iri_map, &meta.named);
    // These borrowed lookup tables are consumed only by public-output mapping.
    // Constructing them before classification made their bucket allocations
    // overlap the frontend and reasoner high-water marks on every route.
    let named: crate::fxhash::FxHashSet<&str> = meta.named.iter().map(String::as_str).collect();
    let asserted: crate::fxhash::FxHashSet<&str> =
        meta.asserted_classes.iter().map(String::as_str).collect();
    // In the Rust-frontend path the per-ontology short registry is empty, so
    // `short(n) == n`; is_internal keys directly on the internal name.
    let is_internal = |n: &str| -> bool {
        !named.contains(n) && cb_to_ht::is_internal(n)
    };
    // Output mapping: emit FULL IRIs (the harness canonicalises once); filter
    // generated names; drop self-subsumptions; collect ⊥-subsumptions as unsat.
    // Preserve Python's lexicographic pair ordering without globally sorting
    // every materialised pair.  Worker output is already grouped by subject;
    // grouping again by the mapped full IRI, sorting each (much smaller)
    // super-row, and then flattening BTreeMap order is exactly equivalent to
    // `Vec<[String; 2]>::sort()`.  This avoids repeatedly comparing the same
    // potentially long subject IRI on dense taxonomies.
    let mut grouped_subs: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut grouped_json: BTreeMap<u32, Vec<u32>> = BTreeMap::new();
    // The JSON-only path stores one compact id per pair. Full IRIs remain in a
    // sorted dictionary and are borrowed only while serializing.
    let mut iri_ids = retain_grouped_output.then(|| JsonIriIds::new(&meta.iri_map));
    let mut unsat_set: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
    // Whether an unsatisfiable public class is also an asserted class. It is
    // decided at the moment a subject first enters `unsat_set`, exactly where
    // the previous name set collected that subject, so the worker rows can be
    // released while they are mapped instead of being borrowed until the end.
    let mut unsat_asserted = false;
    let mut projected_abox_inconsistent = false;
    if let Some(compact) = &out.compact_subsumptions {
        // Dictionary names repeat across rows: a dense taxonomy references
        // each superclass from thousands of subjects. Resolve the bottom,
        // internal, or public-id verdict once per name instead of hashing
        // the same string once per pair. Dictionary names are unique, so the
        // integer endpoint comparison below is the established `s != a`.
        const NAME_UNRESOLVED: u32 = u32::MAX;
        const NAME_INTERNAL: u32 = u32::MAX - 1;
        const NAME_BOTTOM: u32 = u32::MAX - 2;
        let mut resolved_names: Vec<u32> = vec![NAME_UNRESOLVED; compact.names.len()];
        for (subject, super_ids) in &compact.rows {
            let a = &compact.names[*subject as usize];
            if is_internal(a) {
                if asserted.contains(a.as_ref())
                    && super_ids
                        .iter()
                        .any(|superclass| is_bottom(&compact.names[*superclass as usize]))
                {
                    projected_abox_inconsistent = true;
                }
                continue;
            }
            if retain_grouped_output {
                let iri_ids = iri_ids.as_mut().expect("JSON IRI ids are initialized");
                let mut mapped_supers = Vec::with_capacity(super_ids.len());
                for superclass in super_ids {
                    let index = *superclass as usize;
                    let mut verdict = resolved_names[index];
                    if verdict == NAME_UNRESOLVED {
                        let s = &compact.names[index];
                        verdict = if is_bottom(s) {
                            NAME_BOTTOM
                        } else if is_internal(s) {
                            NAME_INTERNAL
                        } else {
                            iri_ids.id(s)
                        };
                        resolved_names[index] = verdict;
                    }
                    if verdict == NAME_BOTTOM {
                        unsat_asserted |= asserted.contains(a.as_ref());
                        unsat_set.insert(mapped_iri(&meta.iri_map, a).to_string());
                    } else if verdict != NAME_INTERNAL && superclass != subject {
                        mapped_supers.push(verdict);
                    }
                }
                if !mapped_supers.is_empty() {
                    grouped_json
                        .entry(iri_ids.id(a))
                        .or_default()
                        .extend(mapped_supers);
                }
            } else {
                let fa = mapped_iri(&meta.iri_map, a);
                let mut mapped_supers = Vec::with_capacity(super_ids.len());
                for superclass in super_ids {
                    let s = &compact.names[*superclass as usize];
                    if is_bottom(s) {
                        unsat_asserted |= asserted.contains(a.as_ref());
                        unsat_set.insert(fa.to_string());
                    } else if !is_internal(s) && s != a {
                        mapped_supers.push(mapped_iri(&meta.iri_map, s).to_string());
                    }
                }
                if !mapped_supers.is_empty() {
                    grouped_subs
                        .entry(fa.to_string())
                        .or_default()
                        .extend(mapped_supers);
                }
            }
        }
    } else {
        // Each mapped row is the last reader of its worker-side strings. Take
        // the map so a row's subject and superclass names are freed as soon as
        // their public counterparts exist, rather than after the whole
        // taxonomy has been duplicated.
        for (a, sups) in std::mem::take(&mut out.subsumptions) {
            if is_internal(&a) {
                if asserted.contains(a.as_str()) && sups.iter().any(|sup| is_bottom(sup)) {
                    projected_abox_inconsistent = true;
                }
                continue;
            }
            if retain_grouped_output {
                let iri_ids = iri_ids.as_mut().expect("JSON IRI ids are initialized");
                let mut mapped_supers = Vec::with_capacity(sups.len());
                for s in &sups {
                    if is_bottom(s) {
                        unsat_asserted |= asserted.contains(a.as_str());
                        unsat_set.insert(mapped_iri(&meta.iri_map, &a).to_string());
                    } else if !is_internal(s) && s != &a {
                        mapped_supers.push(iri_ids.id(s));
                    }
                }
                if !mapped_supers.is_empty() {
                    grouped_json
                        .entry(iri_ids.id(&a))
                        .or_default()
                        .extend(mapped_supers);
                }
            } else {
                let fa = mapped_iri(&meta.iri_map, &a);
                let mut mapped_supers = Vec::with_capacity(sups.len());
                for s in &sups {
                    if is_bottom(s) {
                        unsat_asserted |= asserted.contains(a.as_str());
                        unsat_set.insert(fa.to_string());
                    } else if !is_internal(s) && s != &a {
                        mapped_supers.push(mapped_iri(&meta.iri_map, s).to_string());
                    }
                }
                if !mapped_supers.is_empty() {
                    // Moving `fa` here avoids cloning the same subject once per
                    // superclass. Aliases that map to one full IRI merge into one row.
                    grouped_subs
                        .entry(fa.to_string())
                        .or_default()
                        .extend(mapped_supers);
                }
            }
        }
    }
    if projected_abox_inconsistent || unsat_asserted {
        if std::env::var_os("KM_EXPORT_MODEL_ACTIVE").is_some() {
            model_export::record_inconsistent();
        }
        return Ok(ClassificationEvidence {
            classification: Classification {
                approximate: None,
                consistent: false,
                subsumptions: vec![],
                unsatisfiable: vec![],
                dropped: out.dropped,
            },
            grouped_subsumptions: None,
            consistency_certified: consistency_certified || out.dropped == 0,
        });
    }
    let (subs, grouped_subsumptions) = if out.inconsistent {
        (Vec::new(), None)
    } else if retain_grouped_output {
        (
            Vec::new(),
            Some(
                iri_ids
                    .expect("JSON IRI ids are initialized")
                    .finish(grouped_json),
            ),
        )
    } else {
        (flatten_grouped_subsumptions(grouped_subs), None)
    };
    let unsat: Vec<String> = unsat_set.into_iter().collect();
    if std::env::var_os("KM_EXPORT_MODEL_ACTIVE").is_some() {
        if out.inconsistent {
            model_export::record_inconsistent();
        } else if out.dropped > 0 {
            model_export::record_declined("source ontology has dropped or uncarried axioms".into());
        } else {
            model_export::record_engine_out(
                meta.clone(),
                out.worker_model_path.take(),
                out.worker_model_payload.take(),
                &unsat,
            );
        }
    }
    timing_mark("output mapping done");
    Ok(ClassificationEvidence {
        classification: Classification {
            approximate: None,
            consistent: !out.inconsistent,
            subsumptions: subs,
            unsatisfiable: unsat,
            dropped: out.dropped,
        },
        grouped_subsumptions,
        consistency_certified: consistency_certified || out.dropped == 0,
    })
}

#[derive(serde::Serialize)]
struct ReferenceStageInput<'a> {
    named: &'a [String],
    clauses: &'a [crate::json_io::JClause],
}

/// One row of the `sparse-v1` reference answer: the bit `sub SUB sup` is
/// `unsat || sup in sups` (Lean `SparseTaxonomy.SparseRow.bit`).
#[derive(serde::Deserialize)]
struct ReferenceStageRow {
    sub: String,
    unsat: bool,
    sups: Vec<String>,
}

#[derive(serde::Deserialize)]
struct ReferenceStageOutput {
    format: String,
    #[serde(default)]
    procedure: Option<String>,
    named: Vec<String>,
    rows: Vec<ReferenceStageRow>,
}

/// What the reference stage contributes to the evidence: the subsumption rows
/// of every real class name and the inconsistency flag.
#[derive(Debug, PartialEq, Eq)]
struct ReferenceStageAnswer {
    subsumptions: BTreeMap<String, Vec<String>>,
    inconsistent: bool,
    procedure: Option<String>,
}

const REFERENCE_STAGE_FORMAT: &str = "sparse-v1";

/// Check a `sparse-v1` reference answer against the request and derive the
/// evidence v1.6.0 derived from the dense cells, without building an N x N
/// structure. Fails closed: any format or shape mismatch is an error.
///
/// `full_named` is `real_names` followed by `probe_a` and `probe_b`.
fn interpret_reference_stage_output(
    stdout: &[u8],
    full_named: &[String],
    real_names: &[String],
    probe_a: &str,
    probe_b: &str,
) -> Result<ReferenceStageAnswer, String> {
    let parsed: ReferenceStageOutput = serde_json::from_slice(stdout)
        .map_err(|err| format!("invalid reference output JSON: {err}"))?;
    if parsed.format != REFERENCE_STAGE_FORMAT {
        let format: String = parsed.format.chars().take(64).collect();
        return Err(format!("unsupported reference output format: {format}"));
    }
    if parsed.named != full_named {
        return Err("reference output named mismatch".to_string());
    }
    if parsed.rows.len() != full_named.len() {
        return Err("reference output rows shape mismatch".to_string());
    }
    let index: HashMap<&str, usize> = full_named
        .iter()
        .enumerate()
        .map(|(i, name)| (name.as_str(), i))
        .collect();
    let mut sups: Vec<HashSet<usize>> = Vec::with_capacity(parsed.rows.len());
    for (i, row) in parsed.rows.iter().enumerate() {
        if row.sub != full_named[i] {
            return Err(format!("reference output rows shape mismatch at row {i}"));
        }
        let mut set = HashSet::with_capacity(row.sups.len());
        for sup in &row.sups {
            let Some(&j) = index.get(sup.as_str()) else {
                let sup: String = sup.chars().take(120).collect();
                return Err(format!("reference output names an unknown sup: {sup}"));
            };
            set.insert(j);
        }
        sups.push(set);
    }
    let (Some(&ia), Some(&ib)) = (index.get(probe_a), index.get(probe_b)) else {
        return Err("reference output misses a probe".to_string());
    };
    let bit = |i: usize, j: usize| parsed.rows[i].unsat || sups[i].contains(&j);
    let inconsistent = bit(ia, ib);
    let mut subsumptions: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for name in real_names {
        subsumptions.insert(name.clone(), Vec::new());
    }
    if !inconsistent {
        for name in real_names {
            let Some(&i) = index.get(name.as_str()) else {
                return Err("reference output misses a requested name".to_string());
            };
            let row = subsumptions.get_mut(name).expect("inserted above");
            if bit(i, ib) {
                // Canonical minimal form: an unsatisfiable class `u`
                // (`u SUB probe_b`) is published as unsatisfiable only. Every
                // `u SUB x` is entailed, so the production routes print a
                // route-dependent subset of those rows and the comparison is
                // semantic on them.
                row.push("owl:Nothing".to_string());
                continue;
            }
            // v1.6.0 emitted a satisfiable row's superclasses in the order of
            // the requested names; keep that order.
            let mut js: Vec<usize> = sups[i]
                .iter()
                .copied()
                .filter(|&j| j != i && j != ia && j != ib)
                .collect();
            js.sort_unstable();
            row.extend(js.into_iter().map(|j| full_named[j].clone()));
        }
    }
    let procedure = parsed
        .procedure
        .as_deref()
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(str::to_ascii_lowercase);
    Ok(ReferenceStageAnswer {
        subsumptions,
        inconsistent,
        procedure,
    })
}

/// Decline reason for a non-zero checker exit: the first non-empty stderr
/// line (the stage's own error), else the first non-empty stdout line, cut to
/// 200 characters, plus the exit status.
fn reference_checker_failure_reason(
    stdout: &[u8],
    stderr: &[u8],
    status: &dyn std::fmt::Display,
) -> String {
    let stdout_msg = String::from_utf8_lossy(stdout);
    let stderr_msg = String::from_utf8_lossy(stderr);
    let first_line = |text: &str| -> Option<String> {
        text.lines()
            .map(str::trim)
            .find(|line| !line.is_empty() && !line.starts_with("KM_REFERENCE_TIMING "))
            .map(str::to_string)
    };
    let reason = first_line(&stderr_msg)
        .or_else(|| first_line(&stdout_msg))
        .unwrap_or_else(|| "km-el-reference exited non-zero".to_string());
    // A stdout line can be the whole answer: cut it.
    let reason: String = reason.chars().take(200).collect();
    format!("{reason} (checker status: {status})")
}

const DEFAULT_REFERENCE_BUDGET_S: f64 = 300.0;

fn reference_stage_budget() -> std::time::Duration {
    let secs = std::env::var("KM_REFERENCE_BUDGET_S")
        .ok()
        .and_then(|v| v.parse::<f64>().ok())
        .filter(|v| v.is_finite() && *v >= 0.0)
        .unwrap_or(DEFAULT_REFERENCE_BUDGET_S);
    std::time::Duration::from_secs_f64(secs)
}

fn resolve_reference_checker_path() -> Option<std::path::PathBuf> {
    if let Some(p) = std::env::var_os("KM_EL_REFERENCE_CHECKER").filter(|v| !v.is_empty()) {
        let path = std::path::PathBuf::from(p);
        return path.is_file().then_some(path);
    }
    let rel = std::path::PathBuf::from("lean/.lake/build/bin/km-el-reference");
    if rel.is_file() {
        return Some(rel);
    }
    let from_manifest = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .map(|root| root.join("lean/.lake/build/bin/km-el-reference"))?;
    from_manifest.is_file().then_some(from_manifest)
}

fn max_clause_symbol_len(clauses: &[crate::json_io::JClause], names: &[String]) -> usize {
    fn term_max(t: &crate::json_io::JTerm) -> usize {
        match t {
            crate::json_io::JTerm::Var { name } | crate::json_io::JTerm::Ind { name } => name.len(),
            crate::json_io::JTerm::Aux { root, label } => {
                label.iter().map(|(s, _)| s.len()).max().unwrap_or(0).max(root.len())
            }
            crate::json_io::JTerm::Fun { function, arg } => function.len().max(term_max(arg)),
        }
    }
    let mut max_len = names.iter().map(String::len).max().unwrap_or(0);
    for cl in clauses {
        for atom in cl.body.iter().chain(cl.head.iter()) {
            let l = match atom {
                crate::json_io::JAtom::Concept { concept, term } => {
                    concept.len().max(term_max(term))
                }
                crate::json_io::JAtom::Role {
                    role,
                    source,
                    target,
                } => role.len().max(term_max(source)).max(term_max(target)),
                crate::json_io::JAtom::Eq { left, right } => term_max(left).max(term_max(right)),
            };
            max_len = max_len.max(l);
        }
    }
    max_len
}

#[cfg(test)]
mod reference_stage_tests {
    use super::{
        interpret_reference_stage_output, reference_checker_failure_reason, ReferenceStageAnswer,
    };
    use std::collections::{BTreeMap, HashSet};

    const PA: &str = "__km_ref_probe_a_x";
    const PB: &str = "__km_ref_probe_b_x";

    fn names(real: &[&str]) -> (Vec<String>, Vec<String>) {
        let real: Vec<String> = real.iter().map(|s| s.to_string()).collect();
        let mut full = real.clone();
        full.push(PA.to_string());
        full.push(PB.to_string());
        (real, full)
    }

    /// `rows`: (sub, unsat, sups) in request order.
    fn sparse_json(full: &[String], rows: &[(&str, bool, &[&str])]) -> Vec<u8> {
        let rows: Vec<serde_json::Value> = rows
            .iter()
            .map(|(sub, unsat, sups)| serde_json::json!({"sub": sub, "unsat": unsat, "sups": sups}))
            .collect();
        serde_json::to_vec(&serde_json::json!({
            "format": "sparse-v1",
            "named": full,
            "procedure": "el",
            "rows": rows,
        }))
        .unwrap()
    }

    /// The v1.6.0 derivation from the dense cells, kept as the oracle.
    fn dense_v160(
        full: &[String],
        real: &[String],
        bit: &dyn Fn(&str, &str) -> bool,
    ) -> (BTreeMap<String, Vec<String>>, bool) {
        let cells: Vec<(String, String, bool)> = full
            .iter()
            .flat_map(|a| full.iter().map(move |b| (a.clone(), b.clone(), bit(a, b))))
            .collect();
        let inconsistent = cells.iter().any(|c| c.0 == PA && c.1 == PB && c.2);
        let mut subsumptions: BTreeMap<String, Vec<String>> = BTreeMap::new();
        for c in real {
            subsumptions.insert(c.clone(), Vec::new());
        }
        if !inconsistent {
            let unsat: HashSet<&str> = cells
                .iter()
                .filter(|c| c.2 && c.1 == PB && c.0 != PA && c.0 != PB)
                .map(|c| c.0.as_str())
                .collect();
            for (sub, sup, answer) in &cells {
                if !answer || sub == PA || sub == PB || sup == PA {
                    continue;
                }
                let Some(row) = subsumptions.get_mut(sub) else {
                    continue;
                };
                if sup == PB {
                    row.push("owl:Nothing".to_string());
                } else if sub != sup && !unsat.contains(sub.as_str()) {
                    row.push(sup.clone());
                }
            }
        }
        (subsumptions, inconsistent)
    }

    fn check_against_dense(real: &[&str], rows: &[(&str, bool, &[&str])]) -> ReferenceStageAnswer {
        let (real, full) = names(real);
        let out = sparse_json(&full, rows);
        let got = interpret_reference_stage_output(&out, &full, &real, PA, PB).expect("accepted");
        let bit = |a: &str, b: &str| {
            let row = rows.iter().find(|r| r.0 == a).unwrap();
            row.1 || row.2.contains(&b)
        };
        let (want_subs, want_inconsistent) = dense_v160(&full, &real, &bit);
        assert_eq!(got.subsumptions, want_subs);
        assert_eq!(got.inconsistent, want_inconsistent);
        assert_eq!(got.procedure.as_deref(), Some("el"));
        got
    }

    #[test]
    fn sparse_satisfiable_rows_match_dense_derivation() {
        let _test_env = crate::test_env::write();
        let got = check_against_dense(
            &["A", "B", "C"],
            &[
                ("A", false, &["C", "A", "B"]),
                ("B", false, &["B"]),
                ("C", false, &["C"]),
                (PA, false, &[PA]),
                (PB, true, &[]),
            ],
        );
        assert_eq!(got.subsumptions["A"], vec!["B".to_string(), "C".to_string()]);
        assert!(!got.inconsistent);
    }

    #[test]
    fn sparse_unsatisfiable_class_matches_dense_derivation() {
        let _test_env = crate::test_env::write();
        let got = check_against_dense(
            &["A", "B", "U"],
            &[
                ("A", false, &["A", "B"]),
                ("B", false, &["B"]),
                ("U", true, &[]),
                (PA, false, &[PA]),
                (PB, true, &[]),
            ],
        );
        assert_eq!(got.subsumptions["U"], vec!["owl:Nothing".to_string()]);
    }

    #[test]
    fn sparse_inconsistent_ontology_matches_dense_derivation() {
        let _test_env = crate::test_env::write();
        let got = check_against_dense(
            &["A", "B"],
            &[
                ("A", true, &[]),
                ("B", true, &[]),
                (PA, true, &[]),
                (PB, true, &[]),
            ],
        );
        assert!(got.inconsistent);
        assert!(got.subsumptions.values().all(Vec::is_empty));
    }

    #[test]
    fn sparse_rejects_unknown_format() {
        let _test_env = crate::test_env::write();
        let (real, full) = names(&["A"]);
        let mut v: serde_json::Value =
            serde_json::from_slice(&sparse_json(&full, &[("A", false, &[]), (PA, false, &[]), (PB, true, &[])]))
                .unwrap();
        v["format"] = serde_json::json!("dense-v0");
        let out = serde_json::to_vec(&v).unwrap();
        let err = interpret_reference_stage_output(&out, &full, &real, PA, PB).unwrap_err();
        assert!(err.contains("unsupported reference output format"), "{err}");
        // A v1.6.0 dense answer has no `format` and no `rows`: rejected too.
        let dense = serde_json::to_vec(&serde_json::json!({
            "cells": [], "named": full, "procedure": "el"
        }))
        .unwrap();
        let err = interpret_reference_stage_output(&dense, &full, &real, PA, PB).unwrap_err();
        assert!(err.contains("invalid reference output JSON"), "{err}");
    }

    #[test]
    fn sparse_rejects_rows_out_of_order() {
        let _test_env = crate::test_env::write();
        let (real, full) = names(&["A", "B"]);
        let out = sparse_json(
            &full,
            &[("B", false, &[]), ("A", false, &[]), (PA, false, &[]), (PB, true, &[])],
        );
        let err = interpret_reference_stage_output(&out, &full, &real, PA, PB).unwrap_err();
        assert!(err.contains("rows shape mismatch"), "{err}");
    }

    #[test]
    fn sparse_rejects_missing_row_and_named_mismatch() {
        let _test_env = crate::test_env::write();
        let (real, full) = names(&["A", "B"]);
        let out = sparse_json(&full, &[("A", false, &[]), ("B", false, &[]), (PA, false, &[])]);
        let err = interpret_reference_stage_output(&out, &full, &real, PA, PB).unwrap_err();
        assert!(err.contains("rows shape mismatch"), "{err}");
        let mut other = full.clone();
        other.swap(0, 1);
        let out = sparse_json(&other, &[("B", false, &[]), ("A", false, &[]), (PA, false, &[]), (PB, true, &[])]);
        let err = interpret_reference_stage_output(&out, &full, &real, PA, PB).unwrap_err();
        assert!(err.contains("named mismatch"), "{err}");
    }

    #[test]
    fn sparse_rejects_unknown_sup() {
        let _test_env = crate::test_env::write();
        let (real, full) = names(&["A"]);
        let out = sparse_json(
            &full,
            &[("A", false, &["A", "Z"]), (PA, false, &[]), (PB, true, &[])],
        );
        let err = interpret_reference_stage_output(&out, &full, &real, PA, PB).unwrap_err();
        assert!(err.contains("unknown sup: Z"), "{err}");
    }

    #[test]
    fn checker_failure_reason_prefers_stderr() {
        let _test_env = crate::test_env::write();
        let reason = reference_checker_failure_reason(
            b"{\"format\":\"sparse-v1\"}\n",
            b"\nio error: broken pipe\n",
            &"exit status: 4",
        );
        assert_eq!(reason, "io error: broken pipe (checker status: exit status: 4)");
        let reason = reference_checker_failure_reason(b"only stdout\n", b"", &"exit status: 1");
        assert_eq!(reason, "only stdout (checker status: exit status: 1)");
        let long = "x".repeat(500);
        let reason = reference_checker_failure_reason(b"", long.as_bytes(), &"s");
        assert_eq!(reason, format!("{} (checker status: s)", "x".repeat(200)));
        let reason = reference_checker_failure_reason(
            b"",
            b"KM_REFERENCE_TIMING phase=read ms=0\nnot recognised: x\n",
            &"exit status: 3",
        );
        assert_eq!(reason, "not recognised: x (checker status: exit status: 3)");
    }
}

fn try_reference_stage(
    initial_cfg: &Config,
    ont: &Path,
    retain_grouped_output: bool,
) -> Option<Result<ClassificationEvidence, OrchestrateError>> {
    let checker_path = resolve_reference_checker_path()?;
    let timing = std::env::var_os("KM_TIMING").is_some();
    let log_declined = |reason: &str| {
        if timing {
            eprintln!("KM_TIMING KM_REFERENCE_STAGE declined: {reason}");
        }
    };
    let (clauses, meta) = match frontend_run::run_ofn_for_reference(initial_cfg, ont) {
        Ok(pair) => pair,
        Err(err) => {
            log_declined(&err.to_string());
            return None;
        }
    };
    let guards: Vec<&str> = [
        (meta.abox_inconsistent, "abox_inconsistent"),
        (meta.profile.positive_el_abox_materializable, "el_abox"),
        (meta.uncarried_data_assertions > 0, "uncarried_data_assertions"),
        (!meta.dropped_source_axioms.is_empty(), "dropped_source_axioms"),
        (meta.one_sorted_data_successors, "one_sorted_data_successors"),
        (meta.profile.source.rule_axioms > 0, "rule_axioms"),
        (!meta.el_rbox_safe, "el_rbox_unsafe"),
    ]
    .into_iter()
    .filter_map(|(fired, name)| fired.then_some(name))
    .collect();
    if !guards.is_empty() {
        log_declined(&format!(
            "not recognised: not in pure EL/ALC clause-stream fragment ({})",
            guards.join(",")
        ));
        return None;
    }
    // The request covers class names only. `meta.named` holds every IRI the
    // frontend registered, including object and data properties and
    // individuals, so keep a registered name only when it is a declared
    // class, an asserted class, or occurs as a concept atom in the clause
    // stream (the names the production workers answer for).
    let mut concept_atoms: std::collections::HashSet<&str> = std::collections::HashSet::new();
    for cl in &clauses {
        for atom in cl.body.iter().chain(cl.head.iter()) {
            if let crate::json_io::JAtom::Concept { concept, .. } = atom {
                concept_atoms.insert(concept.as_str());
            }
        }
    }
    let known_classes: std::collections::HashSet<&str> = meta
        .declared
        .iter()
        .chain(meta.asserted_classes.iter())
        .map(String::as_str)
        .collect();
    let mut name_set = std::collections::BTreeSet::new();
    for n in &meta.declared {
        if n != "owl:Thing" && n != "owl:Nothing" {
            name_set.insert(n.clone());
        }
    }
    for n in meta.named.iter().chain(meta.asserted_classes.iter()) {
        if n != "owl:Thing"
            && n != "owl:Nothing"
            && (known_classes.contains(n.as_str()) || concept_atoms.contains(n.as_str()))
        {
            name_set.insert(n.clone());
        }
    }
    drop(concept_atoms);
    let real_names: Vec<String> = name_set.into_iter().collect();
    let pad = "x".repeat(max_clause_symbol_len(&clauses, &real_names));
    let probe_a = format!("__km_ref_probe_a_{pad}");
    let probe_b = format!("__km_ref_probe_b_{pad}");
    let mut full_named = real_names.clone();
    full_named.push(probe_a.clone());
    full_named.push(probe_b.clone());

    let input_file = tmpfile::TempPath::new(".el-reference-in.json");
    let write_res = File::create(input_file.path()).and_then(|f| {
        let mut w = std::io::BufWriter::with_capacity(1 << 20, f);
        serde_json::to_writer(
            &mut w,
            &ReferenceStageInput {
                named: &full_named,
                clauses: &clauses,
            },
        )
        .map_err(std::io::Error::other)?;
        std::io::Write::flush(&mut w)
    });
    if let Err(err) = write_res {
        log_declined(&err.to_string());
        return None;
    }

    let (output, timed_out) = match crate::lean_checkers::CheckerCommand::new(&checker_path)
        .time_limit(Some(reference_stage_budget()))
        .args(["--procedure", "el-then-alc"])
        .arg(input_file.path())
        .output_timed()
    {
        Ok(res) => res,
        Err(err) => {
            log_declined(&err.to_string());
            return None;
        }
    };
    if timing {
        // With `KM_REFERENCE_TIMING=1` the checker prints one
        // `KM_REFERENCE_TIMING phase=<name> ms=<ms>` line per finished phase
        // (also before a budget kill); pass them on.
        for line in String::from_utf8_lossy(&output.stderr).lines() {
            if line.starts_with("KM_REFERENCE_TIMING ") {
                eprintln!("KM_TIMING {line}");
            }
        }
    }
    if timed_out {
        log_declined("budget");
        return None;
    }
    if !output.status.success() {
        log_declined(&reference_checker_failure_reason(
            &output.stdout,
            &output.stderr,
            &output.status,
        ));
        return None;
    }

    let ReferenceStageAnswer {
        subsumptions,
        inconsistent,
        procedure,
    } = match interpret_reference_stage_output(
        &output.stdout,
        &full_named,
        &real_names,
        &probe_a,
        &probe_b,
    ) {
        Ok(answer) => answer,
        Err(reason) => {
            log_declined(&reason);
            return None;
        }
    };
    drop(output);

    let engine_out = EngineOut {
        subsumptions,
        compact_subsumptions: None,
        inconsistent,
        dropped: 0,
        unresolved: Vec::new(),
        pair_form: false,
        worker_model_path: None,
        worker_model_payload: Some(Arc::new(model_export::WorkerModelPayload::Declined(
            "answered via reference stage fallback".into(),
        ))),
    };
    match map_engine_out_to_evidence(engine_out, &meta, retain_grouped_output, true, timing) {
        Ok(evidence) => {
            if timing {
                if let Some(proc) = procedure.as_deref() {
                    eprintln!("KM_TIMING KM_REFERENCE_STAGE published procedure={proc}");
                } else {
                    eprintln!("KM_TIMING KM_REFERENCE_STAGE published");
                }
            }
            Some(Ok(evidence))
        }
        Err(err) => {
            log_declined(&err.to_string());
            None
        }
    }
}

/// Admit a diagnostic production-saturation valve only when it tightens the
/// validated 14-GiB default. The override deliberately lives outside the
/// normalized route environment: it changes only when an optional monotone
/// prepass defers, never the complete probe/fallback or its publication gate.
fn production_saturation_rss_override(value: Option<&str>) -> Option<&str> {
    let value = value?.trim();
    let parsed = value.parse::<f64>().ok()?;
    (parsed.is_finite() && parsed > 0.0 && parsed <= 14.0).then_some(value)
}

/// Obtain an exact full-ontology consistency verdict from the isolated general
/// HT mechanism. The temporary route environment is restored before return;
/// a structural defer is not an error and leaves the established v1.0 route
/// untouched.
fn disjoint_union_global_consistency(
    clauses_path: &Path,
    _meta: &frontend_run::Meta,
) -> Result<Option<bool>, OrchestrateError> {
    if reference_force_enabled() {
        return Err(OrchestrateError::OutOfFragment("KM_REFERENCE_FORCE=1".into()));
    }
    let _guard = crate::routing::EnvironmentGuard::capture();
    crate::routing::Route::HtGeneral.apply_environment();
    std::env::set_var("KM_ROUTE", "manual");
    std::env::set_var("KM_HT_GLOBAL", "1");
    std::env::set_var("KM_HT_TOTAL_GLOBAL", "1");
    std::env::set_var("KM_HT_REQUIRE_MASKED_DISJOINT_UNION_SHAPE", "1");
    // `ht_general` is normally a clause-only route. This use is an exact
    // full-ontology consistency check, so retain the complete typed ABox.
    std::env::set_var("KM_HT_GLOBAL_NATIVE_ABOX", "1");
    std::env::set_var("KM_HT_PAR", "1");
    let cfg = Config::from_env();
    // `KM_HT_GLOBAL` asks only whether the complete ontology has a model. The
    // named set controls taxonomy subjects; it contributes neither clauses nor
    // typed ABox roots. Supplying every public class here made a consistency-
    // only preprocessing probe allocate and initialize a complete
    // classification universe that its verdict never reads. Keep that query
    // universe empty while preserving the unchanged ontology and ABox input.
    let named = HashSet::new();
    let budget = std::env::var("KM_ABOX_DISJOINT_UNION_BUDGET_S")
        .ok()
        .and_then(|value| value.parse::<f64>().ok())
        .filter(|seconds| seconds.is_finite() && *seconds > 0.0)
        .unwrap_or(3.0);
    match race::run_ht_only_bounded(
        &cfg,
        clauses_path,
        &named,
        std::time::Duration::from_secs_f64(budget),
    )? {
        Some(output) if output.dropped == 0 => Ok(Some(!output.inconsistent)),
        Some(_) | None => Ok(None),
    }
}

/// KM_HT_RULES (Stage 2): consistency check of a DL-safe-rule ontology. Reads the
/// clause file (which under `KM_HT_RULES` also carries the ground ABox + the
/// parsed rules), and — only if the ontology actually has rules — builds the
/// rule-aware TInput (ABox seeded as named nominal nodes, rules turned into HT
/// clauses with an O-guard) and runs the `km tableau` worker in
/// CONSISTENCY-ONLY mode (`KM_RULES_CONSISTENCY`, default Tableau, no `KM_HT`).
/// Returns `Some(consistent)` when rules are present, `None` otherwise (caller
/// then takes the normal route).
fn checked_finite_rule_taxonomy(mut evidence: ClassificationEvidence) -> Result<ClassificationEvidence, OrchestrateError> {
    if reference_force_enabled() {
        return Err(OrchestrateError::OutOfFragment("KM_REFERENCE_FORCE=1".into()));
    }
    if !evidence.classification.consistent || evidence.classification.dropped != 0 {
        return Err(OrchestrateError::OutOfFragment(
            "finite-rule class projection did not produce a complete consistent taxonomy".into()));
    }
    evidence.consistency_certified = true;
    Ok(evidence)
}

/// Verdict of the DL-safe-rule consistency worker.
struct RulesVerdict {
    consistent: bool,
    /// The rule-aware taxonomy (`KM_RULES_CLASSIFY`), in worker concept
    /// names, when the caller asked for it and the input is consistent.
    taxonomy: Option<RuleTaxonomy>,
    /// The worker input had a rule clause the clause stream does not carry.
    executable_rules: bool,
    /// The rule-aware classification exceeded its budget; `consistent` and
    /// `taxonomy` carry no verdict.
    timed_out: bool,
    /// Clauses of the checked clause file that carry an individual term,
    /// when the conversion represented every clause (`dropped == 0`) and so
    /// the verdict covers them; zero otherwise.
    represented_ground_clauses: usize,
}

fn term_has_individual(term: &crate::json_io::JTerm) -> bool {
    use crate::json_io::JTerm;
    match term {
        JTerm::Ind { .. } => true,
        JTerm::Fun { arg, .. } => term_has_individual(arg),
        JTerm::Var { .. } | JTerm::Aux { .. } => false,
    }
}

fn clause_has_individual(clause: &crate::json_io::JClause) -> bool {
    use crate::json_io::JAtom;
    clause.body.iter().chain(&clause.head).any(|atom| match atom {
        JAtom::Concept { term, .. } => term_has_individual(term),
        JAtom::Role { source, target, .. } => term_has_individual(source) || term_has_individual(target),
        JAtom::Eq { left, right } => term_has_individual(left) || term_has_individual(right),
    })
}

/// Classification of the rule-aware worker input, in worker concept names.
#[derive(serde::Deserialize)]
struct RuleTaxonomy {
    unsatisfiable: Vec<String>,
    subsumptions: Vec<[String; 2]>,
}

/// Whether a rule conclusion about a named individual can reach a class
/// query: through a nominal (`ObjectOneOf`, `ObjectHasValue`) or the
/// universal role. Without either, a consistent rule ontology has the
/// taxonomy of its rule-free part (see the `ht_rules` step).
fn rules_reach_class_queries(profile: &crate::frontend::profile::OntologyProfile) -> bool {
    profile.source.object_nominal_concepts > 0 || profile.expressivity.universal_role
}

/// Complete a rule-free CB taxonomy with the rules (the CB-first schedule of
/// the `ht_rules` step). Every CB subsumption and unsatisfiable class is
/// entailed by the ontology with its rules (the rules only add
/// constraints), so the rule worker takes them as given and tests only the
/// remaining model-label candidates; its taxonomy is the exact answer.
fn complete_rule_taxonomy(
    cfg: &Config,
    clauses_path: &Path,
    meta: &frontend_run::Meta,
    mut out: EngineOut,
) -> Result<EngineOut, OrchestrateError> {
    if reference_force_enabled() {
        return Err(OrchestrateError::OutOfFragment("KM_REFERENCE_FORCE=1".into()));
    }
    if let Some(compact) = out.compact_subsumptions.take() {
        for (subject, supers) in &compact.rows {
            let row = out.subsumptions.entry(compact.names[*subject as usize].to_string()).or_default();
            row.extend(supers.iter().map(|&s| compact.names[s as usize].to_string()));
        }
    }
    let mut known_subs: Vec<[String; 2]> = Vec::new();
    let mut known_unsat: Vec<String> = Vec::new();
    for (subject, supers) in &out.subsumptions {
        for superclass in supers {
            if is_bottom(superclass) {
                known_unsat.push(subject.clone());
            } else if superclass != subject {
                known_subs.push([subject.clone(), superclass.clone()]);
            }
        }
    }
    let known = tmpfile::TempPath::new(".rule-known.json");
    std::fs::write(
        known.path(),
        serde_json::to_vec(&serde_json::json!({
            "subsumptions": known_subs,
            "unsatisfiable": known_unsat,
        }))?,
    )?;
    let verdict = rules_consistency(
        cfg,
        clauses_path,
        meta,
        false,
        RuleTaxonomyRequest { classify: true, budget: None, known: Some(known.path()) },
    )?
    .ok_or_else(|| OrchestrateError::OutOfFragment("rule-aware taxonomy lost its rules".into()))?;
    if !verdict.consistent {
        out.subsumptions.clear();
        out.inconsistent = true;
        return Ok(out);
    }
    let taxonomy = verdict
        .taxonomy
        .ok_or_else(|| OrchestrateError::OutOfFragment("rule-aware taxonomy produced no answer".into()))?;
    for [a, b] in taxonomy.subsumptions {
        out.subsumptions.entry(a).or_default().push(b);
    }
    for a in taxonomy.unsatisfiable {
        out.subsumptions.entry(a).or_default().push("owl:Nothing".to_string());
    }
    for supers in out.subsumptions.values_mut() {
        supers.sort_unstable();
        supers.dedup();
    }
    // The rule worker decided every query over its complete input; the CB
    // answer only supplied entailments, which stay sound whatever CB
    // omitted. Its clause omissions are therefore not omissions of this
    // answer (front-end omissions are counted separately at depth 0).
    out.dropped = 0;
    Ok(out)
}

/// Map a rule-aware taxonomy to public IRIs, dropping internal names, the
/// same way the output mapping treats a worker answer.
fn rule_taxonomy_classification(taxonomy: RuleTaxonomy, meta: &frontend_run::Meta) -> Classification {
    let named: HashSet<&str> = meta.named.iter().map(String::as_str).collect();
    let public = |n: &str| named.contains(n) && !is_bottom(n);
    let unsat: std::collections::BTreeSet<String> = taxonomy
        .unsatisfiable
        .iter()
        .filter(|a| public(a))
        .map(|a| mapped_iri(&meta.iri_map, a).to_string())
        .collect();
    let mut grouped: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for [a, b] in &taxonomy.subsumptions {
        if a == b || !public(a) || !public(b) {
            continue;
        }
        let fa = mapped_iri(&meta.iri_map, a);
        let fb = mapped_iri(&meta.iri_map, b);
        if fa != fb {
            grouped.entry(fa.to_string()).or_default().push(fb.to_string());
        }
    }
    for supers in grouped.values_mut() {
        supers.sort_unstable();
        supers.dedup();
    }
    Classification {
        approximate: None,
        consistent: true,
        subsumptions: flatten_grouped_subsumptions(grouped),
        unsatisfiable: unsat.into_iter().collect(),
        dropped: 0,
    }
}

/// `__nom__a(x) → x ≈ a` (either orientation) for a proxy the worker
/// declares a nominal: the definition of an individual proxy under nominal
/// clausification.
fn proxy_definition(clause: &crate::json_io::JClause, nominals: &HashSet<&str>) -> bool {
    use crate::json_io::{JAtom, JTerm};
    let ([JAtom::Concept { concept, term: JTerm::Var { name: x } }], [JAtom::Eq { left, right }]) =
        (clause.body.as_slice(), clause.head.as_slice())
    else {
        return false;
    };
    let individual = match (left, right) {
        (JTerm::Var { name }, JTerm::Ind { name: a }) | (JTerm::Ind { name: a }, JTerm::Var { name })
            if name == x => a,
        _ => return false,
    };
    nominals.contains(concept.as_str())
        && concept.strip_prefix("__nom__") == Some(individual.as_str())
}

/// What the rule worker should do beyond the consistency check.
#[derive(Clone, Copy, Default)]
struct RuleTaxonomyRequest<'a> {
    /// Classify the rule-aware input (`KM_RULES_CLASSIFY`).
    classify: bool,
    /// Stop the worker after this long and report `timed_out`; a scheduling
    /// bound only (the caller then takes the CB-first schedule).
    budget: Option<std::time::Duration>,
    /// The rule-free CB taxonomy of the same ontology, written for
    /// `KM_RULES_CLASSIFY_KNOWN`.
    known: Option<&'a Path>,
}

/// Write the inert-sort release certificate (`KM_RULES_INERT_CERT`) and, when
/// `KM_RULES_INERT_LEAN_CHECKER` names the Lean checker, require it to accept.
/// A path ending in `.json` is the file; any other path is a directory that
/// receives `rules-inert-<pid>-<n>.json`.
fn write_rules_inert_certificate(
    path: &Path,
    original: &[crate::json_io::JClause],
    result: &[crate::json_io::JClause],
    released: &[String],
    reserved: &std::collections::BTreeSet<String>,
) -> Result<(), OrchestrateError> {
    static NONCE: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let file = if path.extension().is_some_and(|ext| ext == "json") {
        path.to_path_buf()
    } else {
        std::fs::create_dir_all(path)?;
        let n = NONCE.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        path.join(format!("rules-inert-{}-{n}.json", std::process::id()))
    };
    let document = inert_sorts::release_certificate(original, result, released, reserved);
    std::fs::write(&file, serde_json::to_vec(&document)?)?;
    if let Some(checker) = std::env::var_os("KM_RULES_INERT_LEAN_CHECKER") {
        let status = crate::lean_checkers::run_document(Path::new(&checker), &file)
            .map_err(|e| OrchestrateError::Spawn { bin: "rules-inert-sort-release-check".into(), source: e })?
            .status;
        if !status.success() {
            return Err(OrchestrateError::OutOfFragment(format!(
                "the Lean checker rejected the inert-sort release certificate {}",
                file.display()
            )));
        }
    }
    Ok(())
}

enum NativeBridgeRulesOutcome {
    Answered(ClassificationEvidence),
    NoExecutableRules,
    Declined(String),
}

/// Run the native `konclude_ht` completion bridge with lazy/semi-naive DL-safe
/// rule execution. When the outer frontend pass did not emit `source_axioms`
/// (e.g. `route=ht_rules` without `KM_TRIGGER_ABSORB`), re-parses `ont` once
/// in-process with `KM_TRIGGER_ABSORB=1 KM_ABSORB=0 KM_NOMINALS=1
/// KM_KEEP_CHAIN_AXIOMS=1` so `konclude_ht::bridge` receives the exact source
/// TBox + typed ABox + DL-safe rules. Fails closed on any unsupported axiom.
fn try_native_bridge_for_rules(
    ont: &Path,
    clauses_path: &Path,
    meta: &frontend_run::Meta,
    retain_grouped_output: bool,
    timing: bool,
    t_start: std::time::Instant,
) -> Result<NativeBridgeRulesOutcome, OrchestrateError> {
    if meta.profile.source.rule_axioms == 0 {
        return Ok(NativeBridgeRulesOutcome::NoExecutableRules);
    }
    if meta.profile.source.unsupported_rule_axioms > 0
        || meta.one_sorted_data_successors
        || meta.uncarried_data_assertions > 0
    {
        return Ok(NativeBridgeRulesOutcome::Declined(
            "unsupported rule axioms, one-sorted data successors, or uncarried data assertions"
                .into(),
        ));
    }
    // Only reuse the outer frontend payload when it was produced under the exact
    // native-bridge frontend environment (trigger-absorb with complete
    // `source_axioms`, `KM_ABSORB=0`, `KM_NOMINALS=1`, `KM_KEEP_CHAIN_AXIOMS=1`,
    // and rules enabled) and materialized on disk. Never read `clauses_path`
    // unconditionally (in-process routes such as `KM_ROUTE=ht_bridge` do not
    // materialize `clauses_path` to disk) and never skip re-parsing based on
    // `tbox_axioms == 0`: complex `ObjectPropertyDomain`/`ObjectPropertyRange`,
    // `ObjectInverseOf` domain/range, `DataPropertyDomain`, `DataPropertyRange`,
    // and other non-TBox-counted axioms still desugar into `ontology.tbox()`
    // and thus into `source_axioms`.
    let outer_env_ready = std::env::var_os("KM_TRIGGER_ABSORB").is_some()
        && std::env::var("KM_ABSORB").as_deref() == Ok("0")
        && std::env::var_os("KM_NOMINALS").is_some()
        && std::env::var_os("KM_KEEP_CHAIN_AXIOMS").is_some()
        && std::env::var_os("KM_NO_HT_RULES").is_none();
    let mut input_opt: Option<crate::json_io::JInput> = if outer_env_ready && clauses_path.exists() {
        let bytes = std::fs::read(clauses_path)?;
        let parsed: crate::json_io::JInput = serde_json::from_slice(&bytes)?;
        if parsed.source_axioms_complete && !parsed.rules.is_empty() {
            Some(parsed)
        } else {
            None
        }
    } else {
        None
    };
    let export_active = std::env::var_os("KM_EXPORT_MODEL_ACTIVE").is_some();
    let mut owned_meta: Option<frontend_run::Meta> = None;
    let out = {
        let _guard = crate::routing::EnvironmentGuard::capture();
        std::env::set_var("KM_ROUTE", "manual");
        std::env::set_var("KM_MECHANISM", "ht");
        std::env::set_var("KM_HT_ONLY", "bridge");
        std::env::set_var("KM_TRIGGER_ABSORB", "1");
        std::env::set_var("KM_ABSORB", "0");
        std::env::set_var("KM_NOMINALS", "1");
        std::env::set_var("KM_KEEP_CHAIN_AXIOMS", "1");
        std::env::remove_var("KM_NO_HT_RULES");
        if std::env::var_os("KM_BRIDGE_PROBE_BUDGET_S").is_none() {
            std::env::set_var("KM_BRIDGE_PROBE_BUDGET_S", "180");
        }
        if export_active {
            std::env::remove_var("KM_EXPORT_MODEL_ACTIVE");
        }
        let input = if let Some(ready) = input_opt.take() {
            ready
        } else {
            let text = std::fs::read_to_string(ont)?;
            let parse = || crate::frontend::ofn_to_clauses_for_classifier_pass(&text, false);
            let parsed = if is_trusted_rewrite(ont) {
                crate::frontend::with_trusted_rewrite(parse)
            } else {
                parse()
            };
            let mut result = match parsed {
                Ok(r) => r,
                Err(e) => {
                    if timing {
                        eprintln!("KM_TIMING native-bridge-rules frontend declined: {}", e.0);
                    }
                    return Ok(NativeBridgeRulesOutcome::Declined(e.0));
                }
            };
            assert!(
                result.source_axioms_complete,
                "native-bridge-rules re-parse under KM_TRIGGER_ABSORB=1 must produce complete source_axioms"
            );
            assert_eq!(
                (
                    result.profile.source.logical_axioms,
                    result.profile.source.tbox_axioms,
                    result.profile.source.rbox_axioms,
                    result.profile.source.abox_axioms,
                    result.profile.source.rule_axioms,
                ),
                (
                    meta.profile.source.logical_axioms,
                    meta.profile.source.tbox_axioms,
                    meta.profile.source.rbox_axioms,
                    meta.profile.source.abox_axioms,
                    meta.profile.source.rule_axioms,
                ),
                "native-bridge-rules re-parse must preserve exact source axiom-count parity with the outer frontend pass"
            );
            if result.one_sorted_data_successors || result.uncarried_data_assertions > 0 {
                return Ok(NativeBridgeRulesOutcome::Declined(
                    "re-parsed native bridge input had one-sorted data successors or uncarried data assertions".into(),
                ));
            }
            let non_abox_dropped = result.dropped_source_axioms.keys().any(|k| {
                !matches!(
                    k.as_str(),
                    "ClassAssertion"
                        | "ObjectPropertyAssertion"
                        | "SameIndividual"
                        | "DifferentIndividuals"
                        | "NegativeObjectPropertyAssertion"
                        | "ABox assertion"
                )
            });
            if non_abox_dropped {
                return Ok(NativeBridgeRulesOutcome::Declined(
                    "re-parsed native bridge input had non-ABox dropped source axioms".into(),
                ));
            }
            if result.rules.is_empty() {
                let all_rules_lowered = result.profile.source.unsupported_rule_axioms == 0
                    && !result.dropped_source_axioms.contains_key("DLSafeRule")
                    && !result.abox_inconsistent
                    && result.profile.normalized_unary_rules
                        + result.profile.normalized_constant_data_rules
                        + result.profile.vacuous_named_domain_rules
                        + result.profile.isolated_named_domain_rules
                        >= result.profile.source.rule_axioms;
                if !all_rules_lowered {
                    return Ok(NativeBridgeRulesOutcome::NoExecutableRules);
                }
                // All source rules were exact-lowered into the TBox/ABox of this
                // pass, so only the raw `source.rule_axioms` marker in
                // `nominal_abox.unsupported` remains; strip it if no other
                // ABox omission exists so `run_ht_bridge_in_process` can classify
                // the lowered ontology directly (e.g. under `KM_ROUTE=ht_bridge`).
                result.nominal_abox.unsupported.retain(|reason| {
                    !reason.ends_with(crate::frontend::RULES_ABOX_UNSUPPORTED_SUFFIX)
                });
                result.nominal_abox.complete = result.nominal_abox.unsupported.is_empty();
            }
            let fresh_meta = frontend_run::Meta {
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
                rbox: Vec::new(),
                data_roles: Vec::new(),
                nominal_abox: crate::json_io::NominalAboxMeta::default(),
                separable_abox_export: result.separable_abox_export,
                synthetic: result.synthetic,
                synthetic_classes: result.synthetic_classes,
                ground_private_classes: result.ground_private_classes,
                synthetic_individuals: result.synthetic_individuals,
                synthetic_roles: result.synthetic_roles,
            };
            owned_meta = Some(fresh_meta);
            crate::json_io::JInput {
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
            }
        };
        assert!(
            input.source_axioms_complete,
            "native-bridge-rules input must carry complete source_axioms (never synthetic dummy axioms)"
        );
        let active_meta = owned_meta.as_ref().unwrap_or(meta);
        let named_set: HashSet<String> = active_meta.named.iter().cloned().collect();
        match race::run_ht_bridge_in_process(input, &named_set) {
            Ok(out) => out,
            Err(OrchestrateError::OutOfFragment(reason)) => {
                if timing {
                    eprintln!("KM_TIMING native-bridge-rules declined: {reason}");
                }
                return Ok(NativeBridgeRulesOutcome::Declined(reason));
            }
            Err(err) => return Err(err),
        }
    };
    if out.dropped != 0 {
        let reason = format!("worker dropped {} clause(s)", out.dropped);
        if timing {
            eprintln!("KM_TIMING native-bridge-rules declined: {reason}");
        }
        return Ok(NativeBridgeRulesOutcome::Declined(reason));
    }
    let active_meta = owned_meta.as_ref().unwrap_or(meta);
    // The native bridge certified and carried the complete ABox + nominals +
    // DL-safe rules (`out.dropped == 0`, `native_nominal_metadata_covered`).
    // Clear only ABox/nominal items that the frontend recorded as unrepresented
    // when the outer route lacked `KM_TRIGGER_ABSORB` / `KM_NOMINALS` (and
    // `DLSafeRule` recorded solely because `Route::HtBridge` pinned
    // `KM_NO_HT_RULES=1`, when the clean re-parse carried every rule); keep any
    // non-ABox dropped axiom intact so `finish_classify` still fails closed.
    let reparsed_rules_clean = owned_meta
        .as_ref()
        .is_some_and(|m| !m.dropped_source_axioms.contains_key("DLSafeRule"));
    DROPPED_SOURCE_DETAIL.with(|detail| {
        let mut map = detail.borrow_mut();
        let mut removed = 0u64;
        for kind in [
            "ClassAssertion",
            "ObjectPropertyAssertion",
            "SameIndividual",
            "DifferentIndividuals",
            "NegativeObjectPropertyAssertion",
            "ABox assertion",
        ] {
            if let Some(n) = map.remove(kind) {
                removed = removed.saturating_add(n);
            }
        }
        if reparsed_rules_clean {
            if let Some(n) = map.remove("DLSafeRule") {
                removed = removed.saturating_add(n);
            }
        }
        if removed > 0 {
            DROPPED_SOURCE_AXIOMS.with(|total| total.set(total.get().saturating_sub(removed)));
        }
    });
    ROUTE_APPROXIMATIONS.with(|approx| {
        let mut map = approx.borrow_mut();
        for kind in [
            "ClassAssertion",
            "ObjectPropertyAssertion",
            "SameIndividual",
            "DifferentIndividuals",
            "NegativeObjectPropertyAssertion",
            "ABox assertion",
            "Nominal",
        ] {
            map.remove(kind);
        }
    });
    let evidence =
        map_engine_out_to_evidence(out, active_meta, retain_grouped_output, true, timing)?;
    if export_active {
        if !evidence.classification.consistent {
            model_export::record_inconsistent();
        } else {
            model_export::record_declined(
                "DL-safe SWRL rules are outside the model export fragment".into(),
            );
        }
    }
    if timing {
        eprintln!(
            "KM_TIMING native-bridge-rules done @ {:.2}s consistent={} subsumptions={} unsatisfiable={}",
            t_start.elapsed().as_secs_f64(),
            evidence.classification.consistent,
            evidence.classification.subsumptions.len(),
            evidence.classification.unsatisfiable.len(),
        );
    }
    Ok(NativeBridgeRulesOutcome::Answered(evidence))
}

fn rules_consistency(
    cfg: &Config,
    clauses_path: &Path,
    meta: &frontend_run::Meta,
    require_source_model: bool,
    request: RuleTaxonomyRequest,
) -> Result<Option<RulesVerdict>, OrchestrateError> {
    if reference_force_enabled() {
        return Err(OrchestrateError::OutOfFragment("KM_REFERENCE_FORCE=1".into()));
    }
    use crate::json_io::JInput;
    let classify = request.classify;
    use std::process::Stdio;
    let _rule_environment = crate::routing::EnvironmentGuard::capture();
    if require_source_model {
        std::env::set_var("KM_TRANSITIVE_RULE_REDUCE", "1");
    }
    let timing = std::env::var_os("KM_TIMING").is_some();
    let started = std::time::Instant::now();
    // Finite grounding can erase every executable rule when no source data
    // value matches its body. The original-rule/model check is still needed
    // before publishing the class projection in that case.
    // Normalized rules remain semantically active as ordinary clauses. An
    // empty executable rule list must not bypass their named-ABox clash check.
    let normalized_rules = meta.profile.normalized_unary_rules > 0
        || meta.profile.normalized_constant_data_rules > 0;
    if meta.profile.source.rule_axioms == 0
        && meta.profile.normalized_finite_data_rules == 0
        && !normalized_rules
        && !require_source_model
    {
        return Ok(None);
    }
    let bytes = std::fs::read(clauses_path)?;
    let mut input: JInput = serde_json::from_slice(&bytes)?;
    drop(bytes);
    if input.rules.is_empty() && !normalized_rules && !require_source_model {
        return Ok(None);
    }
    if timing {
        eprintln!(
            "KM_TIMING rules-consistency input parsed @ {:.2}s clauses={} rules={}",
            started.elapsed().as_secs_f64(),
            input.clauses.len(),
            input.rules.len(),
        );
    }
    // Rules the frontend normalized into ordinary clauses (unary and
    // constant-data rules) are part of the clause stream every taxonomy
    // worker reads; only executable rules (`input.rules`) are outside it.
    // Without one there is nothing for a rule-aware taxonomy to add.
    let executable_rules = !input.rules.is_empty();
    let classify = classify && executable_rules;
    let named: HashSet<String> = meta.named.iter().cloned().collect();
    // The sort encoding branches on `Q_⊤(x) → Q(x) ∨ D(x)` at every node for
    // a definer `Q` no clause reads on a data element; release those sorts
    // (same models up to the internal definers on data elements, so the same
    // verdict; `inert_sorts`). `KM_RULES_KEEP_INERT_SORTS=1` keeps them.
    if std::env::var_os("KM_RULES_KEEP_INERT_SORTS").is_none() {
        let is_source = |name: &str| named.contains(name) || meta.iri_map.contains_key(name);
        // KM_RULES_INERT_CERT=<file.json | dir>: record the release for the
        // Lean checker (`rules-inert-sort-release-check`, theorem
        // `WireInertSortRelease.check_sound`); KM_RULES_INERT_LEAN_CHECKER
        // runs it and fails closed on a rejection. Every schedule of the
        // rule-aware taxonomy (`KM_RULES_CLASSIFY`, with or without
        // `KM_RULES_CLASSIFY_KNOWN`) calls this function and the worker reads
        // the released clause set certified here. Its tests add one root
        // labelled with named classes (`{A}`, `{A, ¬B}`), which are reserved
        // concepts, so they are a side theory over reserved concepts
        // (`release_equisatisfiable`) and each test keeps its verdict; the
        // known CB pairs are entailments, not clauses.
        let certificate = std::env::var_os("KM_RULES_INERT_CERT")
            .map(|path| (path, input.clauses.clone(), inert_sorts::reserved_concepts(&input, is_source)));
        let released = inert_sorts::release_inert_object_sorts(&mut input, is_source);
        if let Some((path, original, reserved)) = certificate {
            write_rules_inert_certificate(Path::new(&path), &original, &input.clauses, &released.concepts, &reserved)?;
        }
        if timing && !released.concepts.is_empty() {
            eprintln!(
                "KM_TIMING rules-consistency released {} inert object sort(s): {} fact(s) unrelativized, {} sort clause(s) removed; released: {}",
                released.concepts.len(),
                released.facts,
                released.sort_clauses,
                released.concepts.join(","),
            );
        }
    }
    // rbox is deliberately NOT threaded here (`None`): this is the validated
    // 2669/15516 precheck configuration. The rbox side channel only feeds the
    // fast-Ht first-class role machinery and, crucially, its inverse records
    // arm the `nominal+inverse(SHOI/SHOIQ)` classification fence, which would
    // unseat the ABox nominal seeds this consistency check exists to create
    // (the tableau then has no roots, trivially answers "consistent", and the
    // rule-detected inconsistency is lost). Inverse/subrole/domain/range
    // semantics still reach the tableau through the frontend's bridge clauses
    // inside `input.clauses`, so a detected clash remains a real clash.
    let mut tin = if require_source_model {
        cb_to_ht::convert_rule_model_with_synthetic_individuals(
            &input.clauses,
            &named,
            &input.cardinalities,
            &input.definers,
            &input.source_axioms,
            &input.rules,
            &meta.synthetic_individuals,
        )
    } else {
        cb_to_ht::convert_with_synthetic_individuals(
            &input.clauses,
            None,
            &named,
            &input.cardinalities,
            &input.definers,
            &input.source_axioms,
            false, // keep the clausal cardinality (Eq-heads) for the default Tableau
            &input.rules,
            true, // ht_rules: seed the ABox + emit rule clauses
            &meta.synthetic_individuals,
        )
    };
    cb_to_ht::attach_data_roles(&mut tin, &input.data_roles);
    if timing {
        eprintln!(
            "KM_TIMING rules-consistency converted @ {:.2}s ht_clauses={} queries={}",
            started.elapsed().as_secs_f64(),
            tin.clauses.len(),
            tin.queries.len(),
        );
    }
    // Source-model publication requires every original-source component.
    // Missing provenance must not weaken the check.
    if require_source_model || std::env::var_os("KM_RULES_FINITE_DATA_VERIFY").is_some() {
        let kinds = meta.profile.finite_rule_property_kinds.as_ref()
            .ok_or_else(|| OrchestrateError::OutOfFragment("missing finite-rule source property kinds".into()))?;
        tin.rule_data_roles = Some(kinds.worker_data_roles(&tin.roles, &meta.iri_map)
            .map_err(OrchestrateError::OutOfFragment)?);
        let source = meta.profile.finite_rule_class_projection.as_ref().ok_or_else(||
            OrchestrateError::OutOfFragment("missing original Boolean class theory".into()))?;
        tin.rule_source_classes = Some(crate::frontend::profile::RuleSourceClasses {
            source: source.clone(),
            concept_iris: tin.concepts.iter().map(|name| meta.iri_map.get(name).cloned()).collect(),
        });
        tin.rule_source_abox = Some(crate::frontend::profile::RuleSourceAbox {
            rules: Some(meta.profile.finite_rule_source_rules.clone().ok_or_else(||
                OrchestrateError::OutOfFragment("missing original source rules".into()))?),
            data_axioms: Some(meta.profile.finite_rule_data_axioms.clone().ok_or_else(||
                OrchestrateError::OutOfFragment("missing original data theory".into()))?),
            object_properties: Some(meta.profile.finite_rule_object_properties.clone().ok_or_else(||
                OrchestrateError::OutOfFragment("missing original object-property theory".into()))?),
            source: meta.profile.finite_rule_object_abox.clone().ok_or_else(||
                OrchestrateError::OutOfFragment("missing original object ABox".into()))?,
            concept_iris: tin.concepts.iter().map(|name| meta.iri_map.get(name).cloned()).collect(),
            role_iris: tin.roles.iter().map(|name| meta.iri_map.get(name).cloned()).collect(),
            nominal_iris: tin.concepts.iter().map(|name| name.strip_prefix("__nom__")
                .and_then(|individual| meta.iri_map.get(individual)).cloned()).collect(),
        });
    }
    // The rule-aware taxonomy is exact only over a complete conversion; the
    // worker checks the same conditions, this gives the refusal its reason.
    let mut proxy_definitions_checked = 0usize;
    // A consistent verdict over part of the input says nothing about the
    // ontology: a rule the converter left out, or a fenced construct, can
    // hold the clash.
    let partial_input;
    {
        // Nominal clausification defines each individual proxy by
        // `__nom__a(x) → x ≈ a`. The converter cannot encode an individual
        // constant and drops these clauses, but it declares every `__nom__a`
        // a nominal of the worker, which seeds one root for it and merges
        // every carrier into that root: `__nom__a` denotes exactly one
        // element, which is `a` (the constant occurs in the worker input only
        // through its proxy). So these drops omit nothing; any other drop does.
        let nominal_names: HashSet<&str> = tin
            .nominals
            .iter()
            .filter_map(|&id| tin.concepts.get(id).map(String::as_str))
            .collect();
        let proxy_definitions = input
            .clauses
            .iter()
            .filter(|clause| proxy_definition(clause, &nominal_names))
            .count();
        let omitted = tin.dropped.saturating_sub(proxy_definitions);
        partial_input = omitted != 0 || !tin.fenced.is_empty();
        if classify { proxy_definitions_checked = proxy_definitions; }
        if classify && partial_input {
            return Err(OrchestrateError::OutOfFragment(format!(
                "DL-safe rules reach class queries through a nominal, and the rule-aware \
                 taxonomy would omit {} clause(s) and {} fenced construct(s) of the rule \
                 worker input{}; a taxonomy without them would be incomplete",
                omitted,
                tin.fenced.len(),
                if tin.fenced.is_empty() {
                    String::new()
                } else {
                    format!(
                        " ({})",
                        tin.fenced.iter().map(|f| f.reason.as_str()).collect::<Vec<_>>().join(", ")
                    )
                }
            )));
        }
        if classify
            && tin.inverse
            && (tin.number || !tin.card_defs.is_empty())
            && !tin.nominals.is_empty()
        {
            return Err(OrchestrateError::OutOfFragment(
                "DL-safe rules reach class queries through a nominal, and the rule-aware \
                 taxonomy does not support nominals with inverse roles and number \
                 restrictions (SHOIQ)"
                    .into(),
            ));
        }
    }
    let represented_ground_clauses = if tin.dropped == 0 {
        input.clauses.iter().filter(|clause| clause_has_individual(clause)).count()
    } else {
        0
    };
    let tin_bytes = serde_json::to_vec(&tin)?;
    if timing {
        eprintln!(
            "KM_TIMING rules-consistency serialized @ {:.2}s bytes={}",
            started.elapsed().as_secs_f64(),
            tin_bytes.len(),
        );
    }
    let (tab_prog, tab_pre) = cfg.tab_cmd();
    let out_path = tmpfile::TempPath::new(".rulescons.json");
    // The worker's stderr is kept so that a failure reports its reason.
    let err_path = tmpfile::TempPath::new(".rulescons.err");
    let mut cmd = engine_run::worker_command(&tab_prog, &tab_pre, None, true);
    cfg.prepare_classification_worker(&mut cmd);
    cmd.stdin(Stdio::piped())
        .stdout(File::create(out_path.path())?)
        .stderr(File::create(err_path.path())?)
        .env("KM_RULES_CONSISTENCY", "1");
    if classify {
        // The rule-aware classification runs the plain search-based
        // `Tableau::classify`; no label cache or pseudo-model shortcut.
        cmd.env("KM_RULES_CLASSIFY", "1");
        cmd.env("KM_RULES_CLASSIFY_PROXY_DEFINITIONS", proxy_definitions_checked.to_string());
        for name in ["KM_TAB_CACHE", "KM_HT_CACHE", "KM_HT_PMMERGE", "KM_HT_ALLCAND"] {
            cmd.env_remove(name);
        }
        match request.known {
            Some(path) => { cmd.env("KM_RULES_CLASSIFY_KNOWN", path); }
            None => { cmd.env_remove("KM_RULES_CLASSIFY_KNOWN"); }
        }
    }
    // do NOT set KM_HT here: the default Tableau is what seeds the nominal roots
    // and applies the o-rule in `consistent(&[])`.
    cmd.env_remove("KM_HT");
    // Selective join order for long rule bodies on every rule-worker call
    // (also the incremental probe, `incremental_rules::rules_consistent`). It
    // reorders body atoms for matching only, so it changes the enumeration
    // order and never the set of matches (docs/DL-SAFE-RULES.md, "One join
    // order for both rule probes").
    cmd.env("KM_RULE_JOIN_ORDER", "1");
    crate::mem::release_code_pages();
    let mut child = cmd.spawn().map_err(|e| OrchestrateError::Spawn {
        bin: "tableau".into(),
        source: e,
    })?;
    {
        use std::io::Write as _;
        let mut stdin = child.stdin.take().expect("tableau stdin");
        stdin.write_all(&tin_bytes)?;
    }
    if timing {
        eprintln!(
            "KM_TIMING rules-consistency worker input sent @ {:.2}s",
            started.elapsed().as_secs_f64(),
        );
    }
    // The worker owns the complete rule-aware input now. Nothing below reads
    // the parsed clause file, the converted input, or its wire bytes, and the
    // process-tree watchdog would count them beside the worker's own peak.
    drop(tin_bytes);
    drop(tin);
    drop(named);
    drop(input);
    crate::mem::release_transient_heap();
    let status = match request.budget.filter(|_| classify) {
        None => child.wait()?,
        Some(budget) => {
            let deadline = std::time::Instant::now() + budget;
            loop {
                if let Some(status) = child.try_wait()? {
                    break status;
                }
                if std::time::Instant::now() >= deadline {
                    let _ = child.kill();
                    let _ = child.wait();
                    if timing {
                        eprintln!(
                            "KM_TIMING rules-consistency rule-aware taxonomy stopped after its {:.1}s budget",
                            budget.as_secs_f64()
                        );
                    }
                    return Ok(Some(RulesVerdict {
                        consistent: true,
                        taxonomy: None,
                        executable_rules,
                        timed_out: true,
                        represented_ground_clauses: 0,
                    }));
                }
                std::thread::sleep(std::time::Duration::from_millis(5));
            }
        }
    };
    if timing {
        eprintln!(
            "KM_TIMING rules-consistency worker exited @ {:.2}s success={}",
            started.elapsed().as_secs_f64(),
            status.success(),
        );
    }
    if !status.success() {
        // The reason is the last line(s); keep the tail of a long diagnostic log.
        let stderr = std::fs::read_to_string(err_path.path()).unwrap_or_default();
        let stderr = stderr.trim_end();
        let mut tail = stderr.len().saturating_sub(4096);
        while !stderr.is_char_boundary(tail) { tail += 1; }
        return Err(OrchestrateError::Worker {
            bin: "tableau".into(),
            code: crate::orchestrate::engine_run::exit_status_code(&status),
            stderr: stderr[tail..].to_string(),
        });
    }
    #[derive(serde::Deserialize)]
    struct TOut {
        consistent: bool,
        #[serde(default)]
        unsatisfiable: Vec<String>,
        #[serde(default)]
        subsumptions: Vec<[String; 2]>,
    }
    let t: TOut = serde_json::from_reader(BufReader::new(File::open(out_path.path())?))?;
    if t.consistent && partial_input {
        return Err(OrchestrateError::OutOfFragment(
            "the DL-safe rule consistency check did not read the whole input; its \
             consistent verdict would not be exact"
                .into(),
        ));
    }
    let taxonomy = (classify && t.consistent).then(|| RuleTaxonomy {
        unsatisfiable: t.unsatisfiable,
        subsumptions: t.subsumptions,
    });
    Ok(Some(RulesVerdict { consistent: t.consistent, taxonomy, executable_rules, timed_out: false, represented_ground_clauses }))
}

/// Complete a PARTIAL certified-elc answer (exit 4): classify the residue with
/// the engine under `KM_QUERIES` and merge. Port of `_resolve_residue`.
fn resolve_residue(
    cfg: &Config,
    mut partial: EngineOut,
    clauses_path: &Path,
) -> Result<EngineOut, OrchestrateError> {
    let names = std::mem::take(&mut partial.unresolved);
    if names.is_empty() {
        return Ok(partial);
    }
    let q = names.join(",");
    // mirror `_RACE_WON.clear()`: a prior race may have set the cancel flag; clear
    // it so the residue engine run is allowed to spawn.
    engine_run::reset_cancel();
    let res = engine_run::run_engine_adaptive(cfg, clauses_path, Some(&q), None)?;
    if res.code == 4 {
        return Err(OrchestrateError::OutOfFragment(
            "CB residue completion did not reach its complete fixpoint".into(),
        ));
    }
    if res.code != 0 {
        return Err(res.worker_error("engine"));
    }
    let eng = parse_out(&res)?;
    for (k, v) in eng.subsumptions {
        partial.subsumptions.insert(k, v); // dict.update: eng overwrites partial
    }
    partial.inconsistent = partial.inconsistent || eng.inconsistent;
    partial.worker_model_path = None;
    partial.worker_model_payload = Some(Arc::new(model_export::WorkerModelPayload::Declined(
        "answered via hybrid partial-EL + query-restricted CB residue".into(),
    )));
    Ok(partial)
}

// ---------------------------------------------------------------------------
// output formatting
// ---------------------------------------------------------------------------
/// A `serde_json` formatter matching Python's `json.dumps` default spacing
/// (`", "` between items, `": "` after keys) so `km classify` stdout is
/// byte-identical to `owl_classify.py` for ASCII IRIs.
struct PyFmt;
impl serde_json::ser::Formatter for PyFmt {
    fn begin_array_value<W: ?Sized + Write>(
        &mut self,
        w: &mut W,
        first: bool,
    ) -> std::io::Result<()> {
        if first {
            Ok(())
        } else {
            w.write_all(b", ")
        }
    }
    fn begin_object_key<W: ?Sized + Write>(
        &mut self,
        w: &mut W,
        first: bool,
    ) -> std::io::Result<()> {
        if first {
            Ok(())
        } else {
            w.write_all(b", ")
        }
    }
    fn begin_object_value<W: ?Sized + Write>(&mut self, w: &mut W) -> std::io::Result<()> {
        w.write_all(b": ")
    }
}

impl Classification {
    /// Write `json.dumps(res)`-compatible bytes directly to a stream.
    ///
    /// The CLI uses this path so a dense taxonomy does not coexist with a
    /// second, whole-output byte vector. `to_json` remains the convenient
    /// allocation-returning API and delegates here to pin byte identity.
    pub fn write_json<W: Write>(&self, writer: W) -> serde_json::Result<()> {
        let mut ser = serde_json::Serializer::with_formatter(writer, PyFmt);
        let notes = crate::frontend::lenient::published_notes();
        if notes.is_empty() {
            serde::Serialize::serialize(self, &mut ser)
        } else {
            #[derive(serde::Serialize)]
            struct WithLenient<'a> {
                consistent: bool,
                subsumptions: &'a [[String; 2]],
                unsatisfiable: &'a [String],
                dropped: usize,
                #[serde(skip_serializing_if = "Option::is_none")]
                approximate: Option<&'a str>,
                lenient: &'a [String],
            }
            serde::Serialize::serialize(
                &WithLenient {
                    consistent: self.consistent,
                    subsumptions: &self.subsumptions,
                    unsatisfiable: &self.unsatisfiable,
                    dropped: self.dropped,
                    approximate: self.approximate.as_deref(),
                    lenient: &notes,
                },
                &mut ser,
            )
        }
    }

    /// `json.dumps(res)`-compatible bytes.
    pub fn to_json(&self) -> Vec<u8> {
        let mut buf = Vec::new();
        self.write_json(&mut buf).expect("serialise Classification");
        buf
    }

    /// `KM_FRONTEND_CHECK=1` on this answer ([`frontend_check::gate`]):
    /// `Err(message)` when the OWL reference procedure disagrees, in which
    /// case the caller publishes nothing. Returns at once when the check is
    /// off.
    pub fn frontend_check_gate(&self, ontology: &Path) -> Result<(), String> {
        if !frontend_check::enabled() {
            return Ok(());
        }
        let pairs = |f: &mut dyn FnMut(&str, &str)| {
            for pair in &self.subsumptions {
                f(&pair[0], &pair[1]);
            }
        };
        frontend_check::gate(
            ontology,
            &frontend_check::KmAnswer {
                consistent: self.consistent,
                dropped: self.dropped,
                approximate: self.approximate.as_deref(),
                unsatisfiable: &self.unsatisfiable,
                pairs: &pairs,
            },
        )
    }

    /// The dependency-free line format for the Java/Protégé plugin (`--lines`).
    pub fn to_lines(&self) -> String {
        let mut out = vec![
            format!("CONSISTENT {}", if self.consistent { 1 } else { 0 }),
            format!("DROPPED {}", self.dropped),
        ];
        if let Some(reason) = &self.approximate {
            out.push(format!("APPROXIMATE\t{}", reason.replace(['\t', '\n'], " ")));
        }
        for note in crate::frontend::lenient::published_notes() {
            out.push(format!("LENIENT\t{}", note.replace(['\t', '\n'], " ")));
        }
        for p in &self.subsumptions {
            out.push(format!("SUB\t{}\t{}", p[0], p[1]));
        }
        for c in &self.unsatisfiable {
            out.push(format!("UNSAT\t{}", c));
        }
        out.join("\n")
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn coverage_guard_declines_an_answer_without_a_declared_class() {
        let _test_env = crate::test_env::write();
        // s1966: the elc partial answer had no row for C. Removing a declared
        // class from an otherwise complete worker answer must decline.
        let declared: Vec<String> = ["A", "B", "C"].iter().map(|s| s.to_string()).collect();
        let mut out = super::EngineOut::default();
        out.subsumptions.insert("A".into(), vec!["B".into()]);
        out.subsumptions.insert("B".into(), vec![]);
        out.subsumptions.insert("C".into(), vec!["Q3".into()]);
        out.subsumptions.insert("Q_0".into(), vec![]);
        assert_eq!(super::undeclared_coverage(&out, &declared), None);
        // An empty row counts: C without superclasses is covered.
        out.subsumptions.insert("C".into(), vec![]);
        assert_eq!(super::undeclared_coverage(&out, &declared), None);
        out.subsumptions.remove("C");
        assert_eq!(super::undeclared_coverage(&out, &declared), Some(vec!["C".to_string()]));
        // A name still listed as unresolved residue is not covered.
        out.subsumptions.insert("C".into(), vec![]);
        out.unresolved.push("B".into());
        assert_eq!(super::undeclared_coverage(&out, &declared), Some(vec!["B".to_string()]));
        // The compact dictionary output counts its subject rows.
        let compact = crate::json_io::CompactElcOutput {
            names: vec!["A".into(), "B".into(), "C".into()],
            rows: vec![(0, vec![1]), (1, vec![])],
            inconsistent: false,
            dropped: 0,
        };
        let out = super::EngineOut { compact_subsumptions: Some(compact), ..Default::default() };
        assert_eq!(super::undeclared_coverage(&out, &declared), Some(vec!["C".to_string()]));
        assert_eq!(super::undeclared_coverage(&out, &[]), None);
    }

    #[test]
    fn inert_role_probe_coverage_guard_rejects_omitted_probes_without_leaking_name() {
        let _test_env = crate::test_env::read();
        let mut meta = super::frontend_run::Meta::default();
        meta.iri_map.insert("A".into(), "http://example.org/#A".into());
        meta.named = vec!["A".into()];
        meta.declared = vec!["A".into()];
        meta.asserted_classes = vec!["__km_abox_probe_0".into()];
        meta.profile.inert_role_abox_probe_candidate = true;

        for pair_form in [false, true] {
            let mut out = super::EngineOut {
                pair_form,
                ..Default::default()
            };
            out.subsumptions.insert("A".into(), vec![]);
            let Err(err) = super::map_engine_out_to_evidence(out, &meta, false, true, false) else {
                panic!("complete publication must refuse worker output omitting ABox probes (pair_form={pair_form})");
            };
            let msg = err.to_string();
            assert!(
                msg.contains("inert-role ABox probe guard"),
                "unexpected error message (pair_form={pair_form}): {msg}"
            );
            assert!(
                !msg.contains("__km_abox_probe_"),
                "probe coverage guard must never leak internal probe names: {msg}"
            );
        }

        // Partial anytime projection never claims consistency, so it allows
        // omitted probes while still converting bottom-marked probes into
        // inconsistency without leaking probe names.
        let mut partial_ok = super::EngineOut {
            pair_form: true,
            ..Default::default()
        };
        partial_ok.subsumptions.insert("A".into(), vec![]);
        let ev = super::map_partial_engine_out_to_evidence(partial_ok, &meta, false, true, false)
            .expect("partial anytime projection must not trip the complete probe guard");
        assert!(ev.classification.consistent);

        let mut partial_incons = super::EngineOut {
            pair_form: true,
            ..Default::default()
        };
        partial_incons
            .subsumptions
            .insert("__km_abox_probe_0".into(), vec!["owl:Nothing".into()]);
        let ev_inc =
            super::map_partial_engine_out_to_evidence(partial_incons, &meta, false, true, false)
                .expect("partial bottom probe must certify inconsistency");
        assert!(!ev_inc.classification.consistent);
        assert!(ev_inc.classification.subsumptions.is_empty());
        assert!(ev_inc.classification.unsatisfiable.is_empty());
    }

    #[test]
    fn only_registered_rewrites_skip_revalidation_and_only_while_registered() {
        let _test_env = crate::test_env::write();
        let user = super::tmpfile::TempPath::new("-user.ofn");
        let rewrite = super::tmpfile::TempPath::new("-rewrite.ofn");
        assert!(!super::is_trusted_rewrite(user.path()));
        {
            let _trusted = super::TrustedRewrite::register(rewrite.path());
            assert!(super::is_trusted_rewrite(rewrite.path()));
            assert!(!super::is_trusted_rewrite(user.path()));
        }
        assert!(!super::is_trusted_rewrite(rewrite.path()));
    }

    #[test]
    fn builtin_alias_trusted_input_is_normalized_before_classification_probes() {
        let _test_env = crate::test_env::write();
        let source = "Prefix(o:=<http://www.w3.org/2002/07/owl#>) Ontology(Declaration(Class(<urn:A>)) Declaration(NamedIndividual(<urn:a>)) SubClassOf(<urn:A> o:Nothing) ClassAssertion(<urn:A> <urn:a>))";
        // Establish the original-source proof before registering the rewrite;
        // no environment marker or user-controlled filename authorizes trust.
        crate::frontend::conformance::check_user_source(source).unwrap();
        let file = super::tmpfile::TempPath::new("-trusted-builtin-alias.ofn");
        std::fs::write(file.path(), source).unwrap();
        assert!(!super::is_trusted_rewrite(file.path()));
        {
            let _trusted = super::TrustedRewrite::register(file.path());
            assert!(super::is_trusted_rewrite(file.path()));
            let mut cfg = super::Config::from_env();
            cfg.elc = false;
            cfg.elc_portfolio = false;
            cfg.ht_race = false;
            cfg.tab_race = false;
            let evidence = super::classify_with_evidence_mode(&cfg, file.path(), false).unwrap();
            assert!(!evidence.classification.consistent);
            assert_eq!(evidence.classification.dropped, 0);
        }
        assert!(!super::is_trusted_rewrite(file.path()));
    }

    #[test]
    fn invalid_user_input_is_still_rejected() {
        let _test_env = crate::test_env::write();
        let file = super::tmpfile::TempPath::new("-invalid-user.ofn");
        std::fs::write(file.path(), "Ontology(SubClassOf(<urn:A> ObjectMinCardinality(-1 <urn:r>)))").unwrap();
        let cfg = super::Config::from_env();
        assert!(super::classify_with_evidence(&cfg, file.path()).is_err());
    }

    #[test]
    fn unvalidated_facet_extension_is_refused_before_classification() {
        let _test_env = crate::test_env::write();
        let file = super::tmpfile::TempPath::new("-facet-extension.ofn");
        std::fs::write(file.path(), r#"Ontology(Declaration(DataProperty(<urn:p>))
            DataPropertyRange(<urn:p> DatatypeRestriction(xsd:decimal xsd:totalDigits "2"^^xsd:integer)))"#).unwrap();
        let cfg = super::Config::from_env();
        for error in [super::classify(&cfg, file.path()).err().unwrap(),
            super::classify_json(&cfg, file.path()).err().unwrap()] {
            assert!(matches!(error, super::OrchestrateError::OutOfFragment(_)));
            assert_eq!(error.exit_code(), 3);
            assert!(error.to_string().contains("totalDigits"));
            assert!(error.to_string().contains("no conformance verdict"));
        }
    }

    #[test]
    fn conformance_pattern_capacity_refusal_is_not_an_invalid_ontology_verdict() {
        let _test_env = crate::test_env::write();
        let file = super::tmpfile::TempPath::new("-pattern-capacity.ofn");
        let pattern = format!("{}a{}", "(".repeat(201), ")".repeat(201));
        std::fs::write(file.path(), format!("Ontology(Declaration(DataProperty(<urn:p>)) DataPropertyRange(<urn:p> DatatypeRestriction(xsd:string xsd:pattern \"{pattern}\")))")).unwrap();
        let error = super::classify(&super::Config::from_env(), file.path()).err().unwrap();
        assert!(matches!(error, super::OrchestrateError::OutOfFragment(_)));
        assert_eq!(error.exit_code(), 3);
        assert!(error.to_string().contains("no conformance verdict"));
    }

    #[test]
    fn public_classification_requires_entity_declarations_before_workers() {
        let _test_env = crate::test_env::write();
        let file = super::tmpfile::TempPath::new("-missing-declarations.ofn");
        std::fs::write(file.path(), "Prefix(:=<urn:test:>) Ontology(SubClassOf(:A :B))").unwrap();
        let cfg = super::Config::from_env();
        let errors = [
            super::classify(&cfg, file.path()).err().expect("public classification accepted undeclared classes"),
            super::classify_json(&cfg, file.path()).err().expect("JSON classification accepted undeclared classes"),
        ];
        for error in errors {
            assert_eq!(error.exit_code(), 2);
            assert!(error.to_string().contains("no matching declaration"));
        }
        std::fs::write(file.path(), "Prefix(:=<urn:test:>) Ontology(Declaration(Class(:A)) ClassAssertion(:A :a))").unwrap();
        super::validate_user_input(file.path()).unwrap();
    }

    #[test]
    fn conformance_unresolved_imports_are_a_loading_limitation() {
        let _test_env = crate::test_env::write();
        let file = super::tmpfile::TempPath::new("-unresolved-import.ofn");
        std::fs::write(file.path(), "Ontology(Import(<urn:missing:ontology>))").unwrap();
        let error = match super::classify(&super::Config::from_env(), file.path()) {
            Err(error) => error,
            Ok(_) => panic!("unresolved imports must not produce a classification"),
        };
        assert!(matches!(error, super::OrchestrateError::OutOfFragment(_)));
        assert!(error.to_string().contains("complete import closure"));
    }

    #[test]
    fn conformance_rejection_precedes_workers_and_has_distinct_exit_code() {
        let _test_env = crate::test_env::write();
        let file = super::tmpfile::TempPath::new("-invalid-literal.ofn");
        std::fs::write(file.path(), include_str!("../../../tests/conformance/invalid-top-literal.ofn")).unwrap();
        let error = match super::classify(&super::Config::from_env(), file.path()) {
            Err(error) => error,
            Ok(_) => panic!("invalid input must not produce a classification"),
        };
        assert!(matches!(error, super::OrchestrateError::InvalidOntology(_)));
        assert_eq!(error.exit_code(), 2);
        assert!(error.to_string().contains("no lexical space"));
    }

    #[test]
    fn conformance_rejects_anonymous_tree_without_a_permitted_root() {
        let _test_env = crate::test_env::write();
        let file = super::tmpfile::TempPath::new("-invalid-anonymous-tree.ofn");
        let source = "Ontology(Declaration(ObjectProperty(<urn:r>)) ObjectPropertyAssertion(<urn:r> _:a <urn:one>) ObjectPropertyAssertion(<urn:r> _:a <urn:two>))";
        std::fs::write(file.path(), source).unwrap();
        let error = match super::classify(&super::Config::from_env(), file.path()) {
            Err(error) => error,
            Ok(_) => panic!("invalid anonymous tree must not produce a classification"),
        };
        assert!(matches!(error, super::OrchestrateError::InvalidOntology(_)));
        assert_eq!(error.exit_code(), 2);
        assert!(error.to_string().contains("formal restriction in OWL 2 section 11.2"));
        assert_eq!(std::fs::read_to_string(file.path()).unwrap(), source);
    }

    #[test]
    fn finite_rule_taxonomy_requires_complete_consistent_projection() {
        let _test_env = crate::test_env::write();
        for (consistent, dropped, accepted) in [(true, 0, true), (true, 1, false), (false, 0, false)] {
            let evidence = super::ClassificationEvidence {
                classification: super::Classification { approximate: None, consistent, dropped,
                    subsumptions: vec![["urn:A".into(), "urn:B".into()]],
                    unsatisfiable: vec!["urn:Empty".into()] },
                grouped_subsumptions: None, consistency_certified: false,
            };
            let result = super::checked_finite_rule_taxonomy(evidence);
            assert_eq!(result.is_ok(), accepted);
            if let Ok(result) = result {
                assert!(result.consistency_certified);
                assert_eq!(result.classification.unsatisfiable, vec!["urn:Empty"]);
                assert_eq!(result.classification.subsumptions.len(), 1);
            }
        }
    }

    use super::{
        composite_layout, elc_context_parallel_setting, flatten_grouped_subsumptions,
        inproc_engine_out, is_bottom, production_saturation_rss_override, use_atomic_inproc_elc,
        use_elc_portfolio,
    };
    use crate::reasoner::Reasoner;

    /// The smallest terminology of the measured context-parallel EL panel.
    fn context_parallel_panel_profile() -> crate::frontend::profile::OntologyProfile {
        let mut profile = crate::frontend::profile::OntologyProfile::default();
        profile.source.logical_axioms = 106_608;
        profile.source.tbox_axioms = 106_598;
        profile.source.rbox_axioms = 10;
        profile.source.declared_classes = 47_144;
        profile.source.declared_object_properties = 10;
        profile.source.distinct_classes = 47_144;
        profile.source.distinct_object_properties = 10;
        profile.source.subclass_axioms = 106_598;
        profile.source.role_inclusion_axioms = 10;
        profile.source.role_chain_axioms = 3;
        profile.source.intersections = 9_165;
        profile.source.existentials = 24_595;
        profile.source.max_concept_depth = 2;
        profile.source.file_bytes = 15_944_277;
        profile
    }

    #[test]
    fn context_parallel_schedule_is_armed_only_on_the_bare_el_route() {
        let _test_env = crate::test_env::write();
        let profile = context_parallel_panel_profile();
        assert_eq!(
            elc_context_parallel_setting(crate::routing::Route::Elc, &profile, None, true, 16).as_deref(),
            Some(std::ffi::OsStr::new("8"))
        );
        // The certificate routes keep their construction order, and every
        // other mechanism never reaches the EL completion at all.
        for route in [
            crate::routing::Route::ElcCert,
            crate::routing::Route::CertifiedElProduction,
            crate::routing::Route::ProductionAll,
            crate::routing::Route::Nominals,
            crate::routing::Route::HtGeneral,
            crate::routing::Route::Auto,
            crate::routing::Route::Manual,
        ] {
            assert_eq!(
                elc_context_parallel_setting(route, &profile, None, true, 16),
                None,
                "{route} armed the context-parallel EL schedule"
            );
        }
        // A profile outside the measured family keeps the serial engine.
        let mut small = context_parallel_panel_profile();
        small.source.logical_axioms = 1_000;
        // The general routing policy gates on the class count alone, so the
        // profile must be small in both measures to stay outside the family.
        small.source.distinct_classes = 1_000;
        assert_eq!(
            elc_context_parallel_setting(crate::routing::Route::Elc, &small, None, true, 16),
            None
        );
    }

    /// Without `KM_ELC_PAR_AUTO=1` the bare EL route keeps the proved serial
    /// loop, also on a profile inside the measured panel family.
    #[test]
    fn the_bare_el_route_runs_the_proved_serial_loop_by_default() {
        let _test_env = crate::test_env::write();
        let profile = context_parallel_panel_profile();
        for available in [4, 8, 16, 64] {
            assert_eq!(
                elc_context_parallel_setting(crate::routing::Route::Elc, &profile, None, false, available),
                None
            );
        }
        assert_eq!(
            elc_context_parallel_setting(crate::routing::Route::Elc, &profile, None, true, 16).as_deref(),
            Some(std::ffi::OsStr::new("8"))
        );
    }

    #[test]
    fn an_explicit_context_parallel_request_survives_route_selection() {
        let _test_env = crate::test_env::write();
        let profile = context_parallel_panel_profile();
        for (route, requested) in [
            (crate::routing::Route::Elc, "0"),
            (crate::routing::Route::Elc, "2"),
            (crate::routing::Route::ElcCert, "4"),
            (crate::routing::Route::ProductionAll, "auto"),
        ] {
            assert_eq!(
                elc_context_parallel_setting(
                    route,
                    &profile,
                    Some(std::ffi::OsStr::new(requested)),
                    false,
                    16
                )
                .as_deref(),
                Some(std::ffi::OsStr::new(requested)),
                "{route} dropped an explicit KM_ELC_PAR_CTX={requested}"
            );
        }
    }

    #[test]
    fn context_parallel_schedule_follows_the_available_parallelism() {
        let _test_env = crate::test_env::write();
        let profile = context_parallel_panel_profile();
        let workers = |available| {
            elc_context_parallel_setting(crate::routing::Route::Elc, &profile, None, true, available)
        };
        assert_eq!(workers(16).as_deref(), Some(std::ffi::OsStr::new("8")));
        assert_eq!(workers(8).as_deref(), Some(std::ffi::OsStr::new("8")));
        assert_eq!(workers(4).as_deref(), Some(std::ffi::OsStr::new("4")));
        assert_eq!(workers(2), None);
        assert_eq!(workers(1), None);
    }

    #[test]
    fn streamed_classification_json_matches_allocating_api() {
        let _test_env = crate::test_env::write();
        let classification = super::Classification {
            approximate: None,
            consistent: true,
            subsumptions: vec![["http://example.org/A".into(), "owl:Thing".into()]],
            unsatisfiable: vec!["http://example.org/B".into()],
            dropped: 0,
        };
        let expected = classification.to_json();
        let mut streamed = Vec::new();
        classification.write_json(&mut streamed).unwrap();
        assert_eq!(streamed, expected);
    }

    #[test]
    fn grouped_json_classification_matches_flat_bytes() {
        let _test_env = crate::test_env::write();
        let grouped = std::collections::BTreeMap::from([
            (
                "http://a.example/A".to_string(),
                vec!["S1".to_string(), "S1".to_string(), "S2".to_string()],
            ),
            (
                "http://z.example/A".to_string(),
                vec!["S1".to_string(), "S3".to_string()],
            ),
        ]);
        let flat = super::flatten_grouped_subsumptions(grouped.clone());
        let grouped_json = super::GroupedJsonTaxonomy {
            iris: vec![
                std::sync::Arc::from("S1"),
                std::sync::Arc::from("S2"),
                std::sync::Arc::from("S3"),
                std::sync::Arc::from("http://a.example/A"),
                std::sync::Arc::from("http://z.example/A"),
            ],
            rows: std::collections::BTreeMap::from([(3, vec![0, 0, 1]), (4, vec![0, 2])]),
            reachability_graph: None,
        };
        let classification = super::Classification {
            approximate: None,
            consistent: true,
            subsumptions: flat,
            unsatisfiable: vec!["http://example.org/B".into()],
            dropped: 2,
        };
        let expected = classification.to_json();
        let grouped = super::JsonClassification {
            classification: super::Classification {
                approximate: None,
                consistent: true,
                subsumptions: Vec::new(),
                unsatisfiable: vec!["http://example.org/B".into()],
                dropped: 2,
            },
            grouped_subsumptions: Some(grouped_json),
        };
        let mut actual = Vec::new();
        grouped.write_json(&mut actual).unwrap();
        assert_eq!(actual, expected);
    }

    #[test]
    fn graph_json_preserves_closure_for_all_three_node_graphs_and_name_aliases() {
        let _test_env = crate::test_env::write();
        fn closure(value: &serde_json::Value, names: &[&str]) -> std::collections::BTreeSet<(String, String)> {
            let mut edges: std::collections::BTreeSet<_> = value["subsumptions"].as_array().unwrap()
                .iter().map(|p| (p[0].as_str().unwrap().to_owned(), p[1].as_str().unwrap().to_owned())).collect();
            for &name in names { edges.insert((name.to_owned(), name.to_owned())); }
            for &middle in names {
                for &left in names {
                    for &right in names {
                        if edges.contains(&(left.to_owned(), middle.to_owned()))
                            && edges.contains(&(middle.to_owned(), right.to_owned())) {
                            edges.insert((left.to_owned(), right.to_owned()));
                        }
                    }
                }
            }
            edges
        }
        for names in [["urn:A", "urn:B", "urn:π"], ["urn:A", "urn:A", "urn:quote\"\n"]] {
            for bits in 0u32..512 {
                let graph: Vec<Vec<u32>> = (0..3).map(|a| (0..3)
                    .filter(|b| bits & (1 << (a * 3 + b)) != 0).collect()).collect();
                let result = super::JsonClassification {
                    classification: super::Classification {
                        approximate: None,
                        consistent: true, subsumptions: vec![], unsatisfiable: vec!["urn:Bottom".into()], dropped: 0,
                    },
                    grouped_subsumptions: Some(super::GroupedJsonTaxonomy {
                        iris: names.iter().map(|s| std::sync::Arc::from(*s)).collect(),
                        rows: std::collections::BTreeMap::new(), reachability_graph: Some(graph),
                    }),
                };
                let mut expanded = Vec::new();
                let mut compact = Vec::new();
                result.write_json(&mut expanded).unwrap();
                result.write_graph_json(&mut compact).unwrap();
                let before: serde_json::Value = serde_json::from_slice(&expanded).unwrap();
                let after: serde_json::Value = serde_json::from_slice(&compact).unwrap();
                assert_eq!(closure(&before, &names), closure(&after, &names), "graph {bits}");
                for field in ["consistent", "unsatisfiable", "dropped"] { assert_eq!(before[field], after[field]); }
                assert!(before.get("subsumptions_are_graph_edges").is_none());
                assert_eq!(after["subsumptions_are_graph_edges"], true);
            }
        }
    }

    #[test]
    fn graph_json_preserves_materialized_fallbacks() {
        let _test_env = crate::test_env::write();
        for grouped in [false, true] {
            let result = super::JsonClassification {
                classification: super::Classification {
                    approximate: None,
                    consistent: true, subsumptions: vec![["urn:A".into(), "urn:B".into()]],
                    unsatisfiable: vec![], dropped: 0,
                },
                grouped_subsumptions: grouped.then(|| super::GroupedJsonTaxonomy {
                    iris: vec![std::sync::Arc::from("urn:A"), std::sync::Arc::from("urn:B")],
                    rows: std::collections::BTreeMap::from([(0, vec![1])]), reachability_graph: None,
                }),
            };
            let mut expanded = Vec::new();
            let mut compact = Vec::new();
            result.write_json(&mut expanded).unwrap();
            result.write_graph_json(&mut compact).unwrap();
            let before: serde_json::Value = serde_json::from_slice(&expanded).unwrap();
            let mut after: serde_json::Value = serde_json::from_slice(&compact).unwrap();
            assert_eq!(after.as_object_mut().unwrap().remove("subsumptions_are_graph_edges"), Some(true.into()));
            assert_eq!(before, after);
        }
    }

    #[test]
    fn graph_json_keeps_long_chain_output_linear() {
        let _test_env = crate::test_env::write();
        let n = 128;
        let result = super::JsonClassification {
            classification: super::Classification { approximate: None, consistent: true, subsumptions: vec![], unsatisfiable: vec![], dropped: 0 },
            grouped_subsumptions: Some(super::GroupedJsonTaxonomy {
                iris: (0..n).map(|i| std::sync::Arc::from(format!("urn:long-chain:{i:04}"))).collect(),
                rows: std::collections::BTreeMap::new(),
                reachability_graph: Some((0..n).map(|i| if i + 1 < n { vec![(i + 1) as u32] } else { vec![] }).collect()),
            }),
        };
        let mut expanded = Vec::new();
        let mut compact = Vec::new();
        result.write_json(&mut expanded).unwrap();
        result.write_graph_json(&mut compact).unwrap();
        let before: serde_json::Value = serde_json::from_slice(&expanded).unwrap();
        let after: serde_json::Value = serde_json::from_slice(&compact).unwrap();
        assert_eq!(before["subsumptions"].as_array().unwrap().len(), n * (n - 1) / 2);
        assert_eq!(after["subsumptions"].as_array().unwrap().len(), n - 1);
        assert!(compact.len() * 50 < expanded.len());
    }

    #[test]
    fn reachability_graph_json_matches_materialized_closure() {
        let _test_env = crate::test_env::write();
        let iris = vec![
            std::sync::Arc::from("A"),
            std::sync::Arc::from("B"),
            std::sync::Arc::from("C"),
        ];
        let graph = super::GroupedJsonTaxonomy {
            iris,
            rows: std::collections::BTreeMap::new(),
            reachability_graph: Some(vec![vec![1], vec![2], vec![]]),
        };
        let streamed = super::JsonClassification {
            classification: super::Classification {
                approximate: None,
                consistent: true,
                subsumptions: Vec::new(),
                unsatisfiable: Vec::new(),
                dropped: 0,
            },
            grouped_subsumptions: Some(graph),
        };
        let materialized = super::Classification {
            approximate: None,
            consistent: true,
            subsumptions: vec![
                ["A".into(), "B".into()],
                ["A".into(), "C".into()],
                ["B".into(), "C".into()],
            ],
            unsatisfiable: Vec::new(),
            dropped: 0,
        };
        let mut actual = Vec::new();
        streamed.write_json(&mut actual).unwrap();
        assert_eq!(actual, materialized.to_json());
    }

    #[test]
    fn reachability_graph_json_handles_cycles_without_reflexive_pairs() {
        let _test_env = crate::test_env::write();
        let graph = super::GroupedJsonTaxonomy {
            iris: vec![
                std::sync::Arc::from("A"),
                std::sync::Arc::from("B"),
                std::sync::Arc::from("C"),
            ],
            rows: std::collections::BTreeMap::new(),
            reachability_graph: Some(vec![vec![1], vec![0, 2], vec![]]),
        };
        let streamed = super::JsonClassification {
            classification: super::Classification {
                approximate: None,
                consistent: true,
                subsumptions: Vec::new(),
                unsatisfiable: Vec::new(),
                dropped: 0,
            },
            grouped_subsumptions: Some(graph),
        };
        let materialized = super::Classification {
            approximate: None,
            consistent: true,
            subsumptions: vec![
                ["A".into(), "B".into()],
                ["A".into(), "C".into()],
                ["B".into(), "A".into()],
                ["B".into(), "C".into()],
            ],
            unsatisfiable: Vec::new(),
            dropped: 0,
        };
        let mut actual = Vec::new();
        streamed.write_json(&mut actual).unwrap();
        assert_eq!(actual, materialized.to_json());
    }

    #[test]
    fn json_iri_ids_share_repeated_values_and_reorder_fallbacks() {
        let _test_env = crate::test_env::write();
        let map = std::collections::BTreeMap::from([
            ("local:a".to_string(), "http://z.example/Z".to_string()),
            ("local:b".to_string(), "http://z.example/Z".to_string()),
        ]);
        let mut ids = super::JsonIriIds::new(&map);
        let z = ids.id("local:a");
        assert_eq!(z, ids.id("local:b"));
        let a = ids.id("http://a.example/A");
        let grouped = ids.finish(std::collections::BTreeMap::from([(z, vec![a, a])]));
        assert_eq!(
            grouped
                .iris
                .iter()
                .map(|iri| iri.as_ref())
                .collect::<Vec<_>>(),
            vec!["http://a.example/A", "http://z.example/Z"]
        );
        assert_eq!(
            grouped.rows,
            std::collections::BTreeMap::from([(1, vec![0, 0])])
        );
    }

    /// Regression: the in-process CB fast path published a resource-truncated
    /// (incomplete) closure as a complete taxonomy — the forked worker declines
    /// that state with exit 4, and the fast path must decline it too.
    #[test]
    fn inproc_engine_declines_an_incomplete_reasoner() {
        let _test_env = crate::test_env::write();
        let mut r = Reasoner::new(&[]);
        r.saturate();
        assert!(
            inproc_engine_out(&mut r).is_some(),
            "a complete closure must publish"
        );
        // Force the resource-backstop state the engine workers report.
        r.absorb(Vec::new(), false, true, 0);
        assert!(
            inproc_engine_out(&mut r).is_none(),
            "a resource-truncated closure must defer to the forked path, not publish"
        );
    }

    /// Regression: the in-process path hard-coded `dropped: 0`, hiding the
    /// reasoner's unsupported-clause count from the output contract.
    #[test]
    fn inproc_engine_reports_the_real_dropped_count() {
        let _test_env = crate::test_env::write();
        use crate::json_io::{JAtom, JClause, JTerm};
        // An `aux` term is unsupported by the CB reasoner: the clause is
        // dropped and counted.
        let clauses = vec![JClause {
            body: vec![],
            head: vec![JAtom::Concept {
                concept: "A".into(),
                term: JTerm::Aux {
                    root: "a0".into(),
                    label: vec![],
                },
            }],
        }];
        let mut r = Reasoner::new(&clauses);
        r.saturate();
        let out = inproc_engine_out(&mut r).expect("complete closure publishes");
        assert_eq!(out.dropped, 1, "the dropped count must be forwarded");
    }

    #[test]
    fn explicit_tableau_race_is_not_shadowed_by_elc_portfolio() {
        let _test_env = crate::test_env::write();
        assert!(use_elc_portfolio(true, true, false, false));
        assert!(!use_elc_portfolio(true, true, false, true));
        assert!(!use_elc_portfolio(true, true, true, false));
        assert!(!use_elc_portfolio(false, true, false, false));
    }

    #[test]
    fn atomic_inproc_elc_admits_structured_and_small_flat_exact_el() {
        let _test_env = crate::test_env::write();
        use crate::frontend::profile::OntologyProfile;
        use crate::routing::Route;
        let mut profile = OntologyProfile::default();
        profile.source.logical_axioms = 100;
        profile.source.distinct_classes = 50;
        assert!(use_atomic_inproc_elc(Route::Elc, &profile));
        assert!(use_atomic_inproc_elc(
            Route::CertifiedElProduction,
            &profile
        ));
        assert!(!use_atomic_inproc_elc(Route::ProductionAll, &profile));
        profile.source.distinct_classes = 90;
        profile.source.file_bytes = super::INPROC_ELC_MAX - 1;
        assert!(use_atomic_inproc_elc(Route::Elc, &profile));
        profile.source.intersections = 2;
        profile.source.max_concept_depth = 2;
        assert!(use_atomic_inproc_elc(Route::Elc, &profile));
        // Declaration-only properties do not add role completion work.
        profile.source.distinct_object_properties = 2;
        profile.source.distinct_data_properties = 1;
        assert!(use_atomic_inproc_elc(Route::Elc, &profile));
        profile.source.rbox_axioms = 1;
        assert!(!use_atomic_inproc_elc(Route::Elc, &profile));
        profile.source.rbox_axioms = 0;
        profile.source.abox_axioms = 1;
        assert!(!use_atomic_inproc_elc(Route::Elc, &profile));
        profile.source.abox_axioms = 0;
        profile.source.file_bytes = super::INPROC_ELC_MAX;
        assert!(!use_atomic_inproc_elc(Route::Elc, &profile));
        profile.source.file_bytes = super::INPROC_ELC_MAX - 1;
        profile.source.existentials = 1;
        assert!(!use_atomic_inproc_elc(Route::Elc, &profile));
    }

    #[test]
    fn bottom_recognition_is_namespace_exact() {
        let _test_env = crate::test_env::write();
        assert!(is_bottom("owl:Nothing"));
        assert!(is_bottom("http://www.w3.org/2002/07/owl#Nothing"));
        assert!(is_bottom("\u{22A5}"));
        assert!(!is_bottom("Nothing"));
        assert!(!is_bottom("http://example.org#Nothing"));
    }

    #[test]
    fn grouped_subsumption_order_matches_global_pair_sort() {
        let _test_env = crate::test_env::write();
        use std::collections::BTreeMap;

        // One row represents aliases that mapped to the same full subject;
        // duplicates must be retained because the previous global sort kept
        // them too.
        let grouped = BTreeMap::from([
            (
                "http://z.example/A".to_string(),
                vec!["S3".to_string(), "S1".to_string()],
            ),
            (
                "http://a.example/A".to_string(),
                vec!["S2".to_string(), "S1".to_string(), "S1".to_string()],
            ),
        ]);
        let mut global: Vec<[String; 2]> = grouped
            .iter()
            .flat_map(|(subject, supers)| {
                supers
                    .iter()
                    .map(|superclass| [subject.clone(), superclass.clone()])
            })
            .collect();
        global.sort();
        assert_eq!(flatten_grouped_subsumptions(grouped), global);
    }

    #[test]
    fn composite_layout_uses_source_individuals_before_nominal_clause_augmentation() {
        let _test_env = crate::test_env::write();
        // Owner-major packing: the layout is the width of the function field.
        let mut profile = crate::frontend::profile::OntologyProfile::default();
        profile.clauses.individual_term_symbols = 0;
        profile.source.distinct_individuals = 18_055;
        assert_eq!(composite_layout(&profile), Some(17));
        // Fresh nominals of the Nom rule must fit beside a tiny source ABox.
        profile.source.distinct_individuals = 2;
        assert_eq!(composite_layout(&profile), Some(19));

        profile.source.distinct_individuals = 129_647;
        assert_eq!(composite_layout(&profile), Some(15));

        profile.clauses.function_term_symbols = 130_303;
        profile.source.distinct_individuals = 18_055;
        assert_eq!(composite_layout(&profile), Some(17));
        // Fresh nominals of the Nom rule must fit beside a tiny source ABox.
        profile.source.distinct_individuals = 2;
        assert_eq!(composite_layout(&profile), Some(17));
    }

    #[test]
    fn production_saturation_rss_override_only_tightens_the_default() {
        let _test_env = crate::test_env::write();
        assert_eq!(
            production_saturation_rss_override(Some("13.5")),
            Some("13.5")
        );
        assert_eq!(production_saturation_rss_override(Some("14")), Some("14"));
        assert_eq!(production_saturation_rss_override(Some("14.1")), None);
        assert_eq!(production_saturation_rss_override(Some("18")), None);
        assert_eq!(production_saturation_rss_override(Some("0")), None);
        assert_eq!(production_saturation_rss_override(Some("NaN")), None);
        assert_eq!(production_saturation_rss_override(Some("nonsense")), None);
        assert_eq!(production_saturation_rss_override(None), None);
    }
}

#[cfg(test)]
mod finite_cover_gate_tests {
    use super::finite_cover_certificate_mode;
    use std::ffi::OsString;

    fn mode(vars: &[(&str, &str)]) -> bool {
        let vars: Vec<(String, OsString)> =
            vars.iter().map(|(k, v)| (k.to_string(), OsString::from(v))).collect();
        finite_cover_certificate_mode(|key| {
            vars.iter().find(|(k, _)| k == key).map(|(_, v)| v.clone())
        })
    }

    #[test]
    fn finite_cover_declines_when_certificates_or_a_model_are_consumed() {
        let _test_env = crate::test_env::read();
        assert!(!mode(&[]));
        assert!(mode(&[("KM_LEAN_CHECKERS", "/some/dir")]));
        assert!(mode(&[("KM_REQUIRE_LEAN_CHECKERS", "1")]));
        assert!(mode(&[("KM_CB_LEAN_REQUIRED", "1")]));
        assert!(mode(&[("KM_CB_CERT_BUNDLE", "/x")]));
        // `--export-model`
        assert!(mode(&[("KM_EXPORT_MODEL_ACTIVE", "1")]));
        // realization's own ABox capture: the route answers, no model recorded
        assert!(!mode(&[("KM_EXPORT_MODEL_ACTIVE", "1"), ("KM_EXPORT_ABOX_ONLY", "1")]));
        // `--export-model` together with realization stays declined
        assert!(mode(&[("KM_EXPORT_MODEL_ACTIVE", "1"), ("KM_LEAN_CHECKERS", "/d"), ("KM_EXPORT_ABOX_ONLY", "1")]));
        assert!(!mode(&[("KM_LEAN_CHECKERS", "")]));
    }

    #[test]
    fn same_taxonomy_closure_compares_unsat_and_transitive_preorder() {
        let mk = |subs: &[(&str, &str)], unsat: &[&str]| super::Classification {
            consistent: true,
            subsumptions: subs
                .iter()
                .map(|(a, b)| [(*a).to_string(), (*b).to_string()])
                .collect(),
            unsatisfiable: unsat.iter().map(|s| (*s).to_string()).collect(),
            dropped: 0,
            approximate: None,
        };
        let direct = mk(&[("A", "B"), ("B", "C")], &["U"]);
        let closed = mk(
            &[
                ("A", "B"),
                ("B", "C"),
                ("A", "C"),
                ("A", "http://www.w3.org/2002/07/owl#Thing"),
                ("U", "A"),
            ],
            &["U"],
        );
        assert!(super::same_taxonomy_closure(&direct, &closed));
        // Extra non-implied subsumption fails closed.
        let stronger = mk(&[("A", "B"), ("B", "C"), ("B", "A")], &["U"]);
        assert!(!super::same_taxonomy_closure(&direct, &stronger));
        // Extra top-equivalence `owl:Thing <= C` fails closed.
        let top_eq = mk(
            &[
                ("A", "B"),
                ("B", "C"),
                ("http://www.w3.org/2002/07/owl#Thing", "C"),
            ],
            &["U"],
        );
        assert!(!super::same_taxonomy_closure(&direct, &top_eq));
        // Different unsatisfiable set fails closed.
        let more_unsat = mk(&[("A", "B"), ("B", "C")], &["U", "A"]);
        assert!(!super::same_taxonomy_closure(&direct, &more_unsat));
    }

    #[test]
    fn strip_fresh_classes_contracts_paths_through_fresh_nodes_before_filtering() {
        let mut cls = super::Classification {
            consistent: true,
            subsumptions: vec![
                ["A".into(), "urn:km:internal:f1".into()],
                ["urn:km:internal:f1".into(), "urn:km:internal:f2".into()],
                ["urn:km:internal:f2".into(), "B".into()],
                ["urn:km:internal:f2".into(), "http://www.w3.org/2002/07/owl#Thing".into()],
                ["http://www.w3.org/2002/07/owl#Thing".into(), "urn:km:internal:ftop".into()],
                ["urn:km:internal:ftop".into(), "TopEq".into()],
                ["SubOfBad".into(), "Bad".into()],
                ["Bad".into(), "urn:km:internal:funsat".into()],
            ],
            unsatisfiable: vec!["urn:km:internal:funsat".into()],
            dropped: 0,
            approximate: None,
        };
        super::strip_fresh_classes(&mut cls, |name| name.starts_with("urn:km:internal:"));
        assert!(cls
            .subsumptions
            .iter()
            .all(|[a, b]| !a.starts_with("urn:km:internal:") && !b.starts_with("urn:km:internal:")));
        assert!(cls.subsumptions.contains(&["A".into(), "B".into()]));
        assert!(cls
            .subsumptions
            .contains(&["http://www.w3.org/2002/07/owl#Thing".into(), "TopEq".into()]));
        assert!(!cls
            .subsumptions
            .contains(&["A".into(), "http://www.w3.org/2002/07/owl#Thing".into()]));
        assert_eq!(cls.unsatisfiable, vec!["Bad".to_string(), "SubOfBad".to_string()]);
    }

    #[test]
    fn closed_enumerations_exact_in_strong_handles_exact_absolute_iris() {
        let mut told = std::collections::BTreeMap::new();
        told.insert(
            "http://ex.org/t#X".to_string(),
            vec!["http://ex.org/t#P".to_string()],
        );
        let mk = |subs: &[(&str, &str)], unsat: &[&str]| super::Classification {
            consistent: true,
            subsumptions: subs
                .iter()
                .map(|(a, b)| [(*a).to_string(), (*b).to_string()])
                .collect(),
            unsatisfiable: unsat.iter().map(|u| (*u).to_string()).collect(),
            dropped: 0,
            approximate: None,
        };
        let x = "http://ex.org/t#X";
        let p = "http://ex.org/t#P";
        let super_p = "http://ex.org/t#SuperP";
        let q = "http://ex.org/t#Q";
        let other = "http://ex.org/t#Other";
        let c = "http://ex.org/t#C";
        // Exact told + transitive superclass passes.
        let ok = mk(&[(x, p), (x, super_p), (p, super_p)], &[]);
        assert!(super::closed_enumerations_exact_in_strong(&ok, &told, None));
        // Spurious extra superclass on X must fail closed.
        let extra = mk(&[(x, p), (x, q)], &[]);
        assert!(!super::closed_enumerations_exact_in_strong(&extra, &told, None));
        // X becoming unsatisfiable must fail closed.
        let unsat_x = mk(&[], &[x]);
        assert!(!super::closed_enumerations_exact_in_strong(&unsat_x, &told, None));
        // Satisfiable class subsumed by X must fail closed.
        let sub_of_x = mk(&[(c, x)], &[]);
        assert!(!super::closed_enumerations_exact_in_strong(&sub_of_x, &told, None));
        // A21-1a: full IRI `<owl:Thing>` (abs IRI `"owl:Thing"`) must NOT be skipped as builtin owl:Thing.
        let owl_thing_spurious = mk(&[(x, p), (x, "owl:Thing")], &[]);
        assert!(!super::closed_enumerations_exact_in_strong(
            &owl_thing_spurious,
            &told,
            None
        ));
        // A21-1b/d: full IRI `<tag:P>` (abs IRI `"tag:P"`) must NOT alias P or pull Other into allowed.
        let tag_p_spurious = mk(&[(x, p), (x, "tag:P"), (x, other), ("tag:P", other)], &[]);
        assert!(!super::closed_enumerations_exact_in_strong(
            &tag_p_spurious,
            &told,
            None
        ));
        // A21-1c: full IRI `<tag:X>` (abs IRI `"tag:X"`) must NOT be skipped as self-edge X <= X.
        let tag_x_spurious = mk(&[(x, p), (x, "tag:X")], &[]);
        assert!(!super::closed_enumerations_exact_in_strong(
            &tag_x_spurious,
            &told,
            None
        ));
    }

    #[test]
    fn has_builtin_or_data_rule_atom_ignores_comments_annotations_and_iris() {
        let ann_only = "\u{feff}\
Prefix(:=<http://ex.org/t#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Ontology(<http://ex.org/t>
  # BuiltInAtom DataPropertyAtom in comment
  Annotation(rdfs:comment \"BuiltInAtom and DataPropertyAtom\")
  AnnotationAssertion(rdfs:label :BuiltInAtom \"DataPropertyAtom\")
  Declaration(Class(:BuiltInAtom))
  DLSafeRule(
    Annotation(rdfs:comment \"BuiltInAtom\")
    Body(ClassAtom(:BuiltInAtom Variable(:x)))
    Head(ClassAtom(:DataPropertyAtom Variable(:x)))
  )
)";
        assert!(!super::has_builtin_or_data_rule_atom(ann_only));

        let real_builtin = r#"
Prefix(:=<http://ex.org/t#>)
Ontology(<http://ex.org/t>
  DLSafeRule(
    Body(ClassAtom(:A Variable(:x)) BuiltInAtom(<http://ex.org/bi#f> Variable(:x)))
    Head(ClassAtom(:B Variable(:x)))
  )
)"#;
        assert!(super::has_builtin_or_data_rule_atom(real_builtin));

        let real_data_prop = r#"
Prefix(:=<http://ex.org/t#>)
Ontology(<http://ex.org/t>
  DLSafeRule(
    Body(DataPropertyAtom(:dp Variable(:x) Variable(:v)))
    Head(ClassAtom(:B Variable(:x)))
  )
)"#;
        assert!(super::has_builtin_or_data_rule_atom(real_data_prop));
    }

    #[test]
    fn rule_probe_does_not_leak_source_data_or_enumerations_removed() {
        // Witness for a62 OLDER #1: outer `lenient::rewrite` skips `:idleDp`
        // while the data-reading `DLSafeRule` is present (so line-3213 outer
        // cleanup does not run); the rule-free sandwich probe strips `:idleDp`
        // and sets `KM_SOURCE_DATA_OR_ENUMERATIONS_REMOVED=1` inside
        // `EnvironmentGuard`. After classification finishes (even on refusal),
        // the process env must remain clean.
        let _lock = crate::test_env::write();
        let _len = crate::test_env::EnvVar::set("KM_LENIENT", "1");
        let _free = crate::test_env::EnvVar::set("KM_UNKNOWN_DATATYPES", "free");
        let _full = crate::test_env::EnvVar::set(
            crate::frontend::conformance::tolerate::FULL_REPAIR_ENV,
            "1",
        );
        let _removed = crate::test_env::EnvVar::remove("KM_SOURCE_DATA_OR_ENUMERATIONS_REMOVED");
        let _threads = crate::test_env::EnvVar::set("KM_THREADS", "1");

        let ofn = r#"Prefix(:=<http://example.org/a62o1#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a62o1>
  Declaration(Class(:Trig))
  Declaration(Class(:Hit))
  Declaration(DataProperty(:idleDp))
  FunctionalDataProperty(:idleDp)
  Declaration(NamedIndividual(:t0))
  DataPropertyRange(:idleDp xsd:date)
  DataPropertyAssertion(:idleDp :t0 "2020-01-01"^^xsd:date)
  ClassAssertion(:Trig :t0)
  SubClassOf(:Hit ObjectOneOf(:t0))
  DLSafeRule(Body(ClassAtom(:Trig Variable(:x)) DataPropertyAtom(:idleDp Variable(:x) Variable(:v))) Head(ClassAtom(:Hit Variable(:x))))
)"#;
        let tmp = super::tmpfile::TempPath::new("-r4-older1-leak.ofn");
        std::fs::write(tmp.path(), ofn).expect("write witness");
        let cfg = super::Config::from_env();
        let _ = super::classify(&cfg, tmp.path());
        assert!(
            std::env::var_os("KM_SOURCE_DATA_OR_ENUMERATIONS_REMOVED").is_none(),
            "KM_SOURCE_DATA_OR_ENUMERATIONS_REMOVED leaked out of rule probe"
        );
    }

    #[test]
    fn cb_base_ieee_eligible_respects_interval_and_source_size_caps() {
        let _lock = crate::test_env::write();
        let _no = crate::test_env::EnvVar::remove("KM_NO_IEEE_THRESHOLDS");
        let _force = crate::test_env::EnvVar::remove("KM_FORCE_IEEE_THRESHOLDS");

        let mut meta = super::frontend_run::Meta {
            ieee_thresholds_intervals: 1,
            ..Default::default()
        };
        meta.profile.source.file_bytes = 2_048;
        assert!(super::cb_base_ieee_eligible(&meta));

        // Zero intervals or more than CB_BASE_MAX_INTERVALS never re-parse.
        meta.ieee_thresholds_intervals = 0;
        assert!(!super::cb_base_ieee_eligible(&meta));
        meta.ieee_thresholds_intervals =
            crate::frontend::datatypes::ieee_thresholds::CB_BASE_MAX_INTERVALS;
        assert!(super::cb_base_ieee_eligible(&meta));
        meta.ieee_thresholds_intervals =
            crate::frontend::datatypes::ieee_thresholds::CB_BASE_MAX_INTERVALS + 1;
        assert!(!super::cb_base_ieee_eligible(&meta));

        // Multi-megabyte prepared ontologies (e.g. large BioPortal inputs with
        // a single float range) must not pay a multi-second `ofn` re-parse.
        meta.ieee_thresholds_intervals = 1;
        meta.profile.source.file_bytes = super::CB_BASE_IEEE_MAX_SOURCE_BYTES;
        assert!(super::cb_base_ieee_eligible(&meta));
        meta.profile.source.file_bytes = super::CB_BASE_IEEE_MAX_SOURCE_BYTES + 1;
        assert!(!super::cb_base_ieee_eligible(&meta));
    }
}
