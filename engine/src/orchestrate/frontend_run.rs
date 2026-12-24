//! Frontend invocation: spawn the `ofn` worker in `--meta` split mode so the
//! (up to ~580 MB) clause set streams straight to a temp file and never enters
//! this process's memory. Port of `owl_classify.run_ofn_split`.

use std::collections::BTreeMap;
use std::fs::File;
use std::io::{Read, Seek, SeekFrom};
use std::path::Path;
use std::process::{Command, Stdio};

use super::tmpfile::TempPath;
use super::{Config, OrchestrateError};

/// Side data from `ofn --meta` (everything needed to map engine output back to
/// OWL, minus the clauses). Mirrors `bin/ofn.rs`'s `Meta`.
#[derive(Clone, Debug, Default, serde::Deserialize)]
pub struct Meta {
    pub iri_map: BTreeMap<String, String>,
    pub named: Vec<String>,
    /// Short names of every declared class (`FrontendResult::declared`).
    /// The publication coverage guard (`orchestrate::undeclared_coverage`)
    /// requires every worker answer to carry a row for each of them.
    #[serde(default)]
    pub declared: Vec<String>,
    pub el_rbox_safe: bool,
    #[serde(default)]
    pub abox_inconsistent: bool,
    #[serde(default)]
    pub asserted_classes: Vec<String>,
    #[serde(default)]
    pub profile: crate::frontend::profile::OntologyProfile,
    #[serde(default = "manual_route")]
    pub route: String,
    /// Data-property assertions the clause set does not carry (see
    /// `FrontendResult::uncarried_data_assertions`).
    #[serde(default)]
    pub uncarried_data_assertions: u64,
    /// Non-neutral source axioms the clause set does not represent (see
    /// `FrontendResult::dropped_source_axioms`).
    #[serde(default, skip_serializing_if = "std::collections::BTreeMap::is_empty")]
    pub dropped_source_axioms: std::collections::BTreeMap<String, u64>,
    /// Constructs the selected mechanism represents only approximately (see
    /// `FrontendResult::route_approximations`); read only on a forced route.
    #[serde(default, skip_serializing_if = "std::collections::BTreeMap::is_empty")]
    pub route_approximations: std::collections::BTreeMap<String, u64>,
    /// See `FrontendResult::one_sorted_data_successors`.
    #[serde(default)]
    pub one_sorted_data_successors: bool,
    /// See `FrontendResult::ieee_thresholds_intervals`.
    #[serde(default)]
    pub ieee_thresholds_intervals: usize,
    #[serde(default)]
    pub rbox: Vec<Vec<String>>,
    #[serde(default)]
    pub data_roles: Vec<String>,
    #[serde(default)]
    pub nominal_abox: crate::json_io::NominalAboxMeta,
    #[serde(default)]
    pub separable_abox_export: Option<crate::frontend::SeparableAboxExport>,
    #[serde(default)]
    pub synthetic: crate::frontend::synthetic::SyntheticEntities,
    #[serde(default)]
    pub synthetic_classes: Vec<String>,
    #[serde(default)]
    pub ground_private_classes: Vec<String>,
    #[serde(default)]
    pub synthetic_individuals: Vec<String>,
    #[serde(default)]
    pub synthetic_roles: Vec<String>,
}

fn manual_route() -> String {
    "manual".to_string()
}

/// Returns the clauses temp file (caller owns it; reasoners read it as stdin)
/// and the parsed meta. The meta temp file is unlinked before returning.
/// The clauses temp file the reasoners consume (`{clauses, cardinalities,
/// rules}` — matches `cli::OfnClausesOnly` exactly, the format the `ofn`
/// subprocess writes).
/// Below this ontology-file size, run the frontend IN-PROCESS (call
/// `ofn_to_clauses` directly) instead of forking the `ofn` subprocess. Measured:
/// on trivial onts the subprocess fork/exec + meta round-trip is ~15-25 ms of
/// the ~0.12 s total — the difference between a WIN and a tie against Konclude on
/// the ~125 near-tie onts. Kept SMALL so the frontend's transient parse peak
/// (multi-GB on the giants) stays isolated in the subprocess: at 4 MB the
/// in-process transient peak is only tens of MB and is freed before the engine
/// runs, so the classify RSS high-water-mark is unaffected.
const IN_PROCESS_OFN_MAX: u64 = 4 << 20;
/// Retain a parsed general-HT input across the frontend/solver boundary only
/// for the measured small-source band.  Large sources that pass the lexical
/// EL screen can still select general HT after full profiling; retaining their
/// typed input makes a declined in-process attempt coexist with the automatic
/// fallback and sharply raises both wall time and peak RSS.  They keep the
/// established serialized, isolated worker path instead.
const IN_PROCESS_GENERAL_HT_MAX: usize = 2 << 20;

fn ht_typed_handoff_candidate(route: Option<crate::routing::Route>, source_bytes: usize) -> bool {
    match route {
        Some(crate::routing::Route::HtShoq) => true,
        Some(crate::routing::Route::HtGeneral | crate::routing::Route::HtBridge) => {
            source_bytes < IN_PROCESS_GENERAL_HT_MAX
        }
        Some(crate::routing::Route::Manual)
            if std::env::var("KM_MECHANISM").as_deref() == Ok("ht")
                && std::env::var("KM_HT_ONLY").as_deref() == Ok("bridge") =>
        {
            source_bytes <= 8 * 1024 * 1024
        }
        _ => false,
    }
}
/// Upper source size for the in-process frontend on the exact-EL band.
/// The 4 MiB to 60 MB band was screened end to end under explicit threshold
/// experiments: every exact
/// EL member dropped both worker boundaries (frontend subprocess and EL
/// completion subprocess), and its summed process-tree peak stayed flat or
/// fell because the orchestrator no longer sits beside a child that holds
/// the same clause set. Non-EL members retain freed frontend heap beside a
/// CB or HT child instead, so they keep the isolated frontend:
/// `source_looks_exact_el` separates the two cases before parsing.
const MEASURED_IN_PROCESS_EL_OFN_MAX: u64 = 60_000_000;

/// Functional-syntax constructor names that put a source outside the exact
/// EL completion route or on an identity-bearing ABox family that the
/// completion route never serves. Inverse, symmetric, transitive, and
/// chained object properties stay admitted: the EL route accepts them when
/// the relevance slice proves them inert, and every measured exact-EL band
/// member uses at least one of them.
const NON_EL_CONSTRUCTORS: &[&str] = &[
    "ObjectUnionOf",
    "ObjectComplementOf",
    "ObjectAllValuesFrom",
    "ObjectMinCardinality",
    "ObjectMaxCardinality",
    "ObjectExactCardinality",
    "ObjectOneOf",
    "ObjectHasValue",
    "ObjectHasSelf",
    "FunctionalObjectProperty",
    "InverseFunctionalObjectProperty",
    "AsymmetricObjectProperty",
    "IrreflexiveObjectProperty",
    "ReflexiveObjectProperty",
    "DisjointObjectProperties",
    "SameIndividual",
    "DifferentIndividuals",
    "NegativeObjectPropertyAssertion",
    "HasKey",
    "DLSafeRule",
    "Import",
];

/// One-pass lexical screen for the measured exact-EL band. Every functional
/// syntax constructor is the identifier that immediately precedes an opening
/// parenthesis, so the scan jumps between parentheses and inspects only the
/// identifier behind each one. A source is admitted when no identifier names
/// a non-EL constructor and none starts with `Data` (data properties,
/// datatypes, and concrete-domain restrictions). The screen fails closed: a
/// rejected source keeps the isolated frontend and produces byte-identical
/// output through that established path, so a false rejection costs only the
/// worker boundaries it would have removed.
fn source_looks_exact_el(text: &str) -> bool {
    let bytes = text.as_bytes();
    let mut cursor = 0usize;
    while let Some(offset) = text[cursor..].find('(') {
        let paren = cursor + offset;
        let mut start = paren;
        while start > cursor
            && (bytes[start - 1].is_ascii_alphanumeric() || bytes[start - 1] == b'_')
        {
            start -= 1;
        }
        let identifier = &bytes[start..paren];
        if !identifier.is_empty()
            && (identifier.starts_with(b"Data")
                || NON_EL_CONSTRUCTORS
                    .iter()
                    .any(|token| token.as_bytes() == identifier))
        {
            return false;
        }
        cursor = paren + 1;
    }
    true
}

/// The measured exact-EL band between the unconditional small in-process
/// bound and the screened upper size.
fn in_process_el_band(source_bytes: u64) -> bool {
    (IN_PROCESS_OFN_MAX..MEASURED_IN_PROCESS_EL_OFN_MAX).contains(&source_bytes)
}
const GIANT_IN_PROCESS_OFN_MIN: u64 = 300 << 20;
const GIANT_IN_PROCESS_OFN_MAX: u64 = 600 << 20;

fn giant_source_uses_certified_rbox(path: &Path) -> std::io::Result<bool> {
    const TOKENS: &[&[u8]] = &[
        b"InverseObjectProperties(",
        b"SymmetricObjectProperty(",
        b"TransitiveObjectProperty(",
    ];
    const CHUNK: usize = 64 << 10;
    const TAIL: u64 = 1 << 20;
    let overlap = TOKENS.iter().map(|token| token.len()).max().unwrap() - 1;
    let mut file = File::open(path)?;
    let len = file.metadata()?.len();
    if len > TAIL {
        file.seek(SeekFrom::End(-(TAIL as i64)))?;
        let mut tail = Vec::with_capacity(TAIL as usize);
        file.read_to_end(&mut tail)?;
        if TOKENS
            .iter()
            .any(|token| tail.windows(token.len()).any(|window| window == *token))
        {
            return Ok(true);
        }
        file.seek(SeekFrom::Start(0))?;
    }
    let mut buffer = vec![0; CHUNK + overlap];
    let mut carried = 0;
    loop {
        let read = file.read(&mut buffer[carried..])?;
        let available = carried + read;
        if TOKENS.iter().any(|token| {
            buffer[..available]
                .windows(token.len())
                .any(|window| window == *token)
        }) {
            return Ok(true);
        }
        if read == 0 {
            return Ok(false);
        }
        carried = overlap.min(available);
        buffer.copy_within(available - carried..available, 0);
    }
}

fn use_in_process_ofn(path: &Path, source_bytes: u64) -> bool {
    if let Some(max) = std::env::var("KM_INPROC_OFN_MAX")
        .ok()
        .and_then(|value| value.parse().ok())
    {
        return source_bytes < max;
    }
    if source_bytes < IN_PROCESS_OFN_MAX {
        return true;
    }
    GIANT_IN_PROCESS_OFN_MIN <= source_bytes
        && source_bytes < GIANT_IN_PROCESS_OFN_MAX
        && !giant_source_uses_certified_rbox(path).unwrap_or(true)
}

/// In-process port of the `ofn --meta` subprocess: parse + clausify directly,
/// write the clauses file the engine reads, and return the parsed `Meta`. The
/// clause set is dropped before returning, so no frontend memory is held during
/// the engine run. `ofn_to_clauses` is the SAME function the subprocess calls,
/// so the output is byte-for-byte identical.
/// Returns the parsed meta, the typed clause vector when the selected exact
/// EL leaf consumes it in process, and otherwise the compact EL sidecar for
/// an exact EL worker (the same `--elc-binary` handoff the subprocess
/// frontend writes). Every other route reads the serialized JSON file.
/// The in-process frontend's input for the positive-EL ABox certificate,
/// keyed by the clause file it was also written to (see `run_ofn_in_process`).
static POSITIVE_EL_INPUT: std::sync::Mutex<Option<(std::path::PathBuf, crate::json_io::JInput)>> =
    std::sync::Mutex::new(None);

/// Take the stored frontend input when it belongs to `clauses_path`. Any
/// other stored value is released.
pub(crate) fn take_positive_el_input(clauses_path: &Path) -> Option<crate::json_io::JInput> {
    let stored = POSITIVE_EL_INPUT.lock().unwrap_or_else(|e| e.into_inner()).take()?;
    (stored.0 == clauses_path).then_some(stored.1)
}

/// The in-process frontend's input for a small `production_all` source,
/// keyed by the clause file it was also written to. The stages that would
/// parse that file again right after the frontend (the in-process engine's
/// decline test, the hypertableau worker's conversion) take this value
/// instead: parsing `write_jinput_json`'s output yields the same value
/// (`positive_el_input_round_trips`). Temporary names are never reused in a
/// process, so a stored value cannot belong to another file's content.
static RECENT_INPUT: std::sync::Mutex<Option<(std::path::PathBuf, crate::json_io::JInput)>> =
    std::sync::Mutex::new(None);

/// Source size up to which the frontend input is kept for the next stage.
const RECENT_INPUT_SOURCE_MAX: usize = 8 << 20;

/// Take the stored frontend input when it belongs to `clauses_path`. Any
/// other stored value is released.
pub(crate) fn take_recent_input(clauses_path: &Path) -> Option<crate::json_io::JInput> {
    let stored = RECENT_INPUT.lock().unwrap_or_else(|e| e.into_inner()).take()?;
    (stored.0 == clauses_path).then_some(stored.1)
}

/// Give back an input taken with [`take_recent_input`] and not consumed.
pub(crate) fn restore_recent_input(clauses_path: &Path, input: crate::json_io::JInput) {
    *RECENT_INPUT.lock().unwrap_or_else(|e| e.into_inner()) =
        Some((clauses_path.to_path_buf(), input));
}

fn run_ofn_in_process(
    text: &str,
    clauses_path: &Path,
) -> Result<(Meta, Option<crate::json_io::JInput>, Option<TempPath>), OrchestrateError> {
    let abort_on_uncarried = !data_assertions_as_class_requested()
        && std::env::var_os("KM_KEEP_CLAUSES").is_none();
    let result = match crate::frontend::ofn_to_clauses_for_classifier_pass(text, abort_on_uncarried) {
        Ok(r) => r,
        Err(e) => return Err(OrchestrateError::OutOfFragment(e.0)),
    };
    let export_active = std::env::var_os("KM_EXPORT_MODEL_ACTIVE").is_some();
    let meta = Meta {
        iri_map: result.iri_map,
        named: result.named,
        declared: result.declared.clone(),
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
        rbox: if export_active {
            result.rbox.clone()
        } else {
            Vec::new()
        },
        data_roles: if export_active {
            result.data_roles.clone()
        } else {
            Vec::new()
        },
        nominal_abox: if export_active {
            result.nominal_abox.clone()
        } else {
            crate::json_io::NominalAboxMeta::default()
        },
        separable_abox_export: result.separable_abox_export,
        synthetic: result.synthetic,
        synthetic_classes: result.synthetic_classes,
        ground_private_classes: result.ground_private_classes,
        synthetic_individuals: result.synthetic_individuals,
        synthetic_roles: result.synthetic_roles,
    };
    if crate::konclude_ht::bridge::ht_cert_dir().is_some() {
        crate::konclude_ht::bridge::ht_cert_set_iri_map(
            meta.iri_map.iter().map(|(k, v)| (k.clone(), v.clone())).collect(),
        );
    }
    let mut out = crate::json_io::JInput {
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
    if abort_on_uncarried
        && (meta.uncarried_data_assertions > 0
            || (meta.named.is_empty() && out.clauses.is_empty()))
    {
        // The subprocess frontend always emits a clauses file; the in-process
        // fast path must do the same. Downstream code (rule consistency, CB
        // and HT workers, the positive-EL ABox certificate) opens clauses_path
        // unconditionally, so an early return without writing it produced
        // "No such file or directory" on empty or data-only ontologies when
        // the reference stage was unavailable.
        let f = File::create(clauses_path)?;
        let mut w = std::io::BufWriter::with_capacity(1 << 20, f);
        crate::json_io::write_jinput_json(&mut w, &out)?;
        std::io::Write::flush(&mut w)?;
        return Ok((meta, None, None));
    }
    if let Some(dir) = std::env::var_os("KM_KEEP_CLAUSES").filter(|d| !d.is_empty()) {
        let dir_path = Path::new(&dir);
        let out_file = dir_path.join("clauses.json");
        if !out_file.exists() {
            std::fs::create_dir_all(dir_path)?;
            let f = File::create(out_file)?;
            let mut w = std::io::BufWriter::with_capacity(1 << 20, f);
            crate::json_io::write_jinput_json(&mut w, &out)?;
            std::io::Write::flush(&mut w)?;
        }
    }
    // Retain this representation only when the selected leaf consumes it
    // directly. Dropping every other input preserves the old frontend lifetime
    // and avoids making parser allocations part of the classifier high-water.
    let selected_route = meta.route.parse::<crate::routing::Route>().ok();
    let cacheable_el = std::env::var_os("KM_NO_INPROC_ELC").is_none()
        && std::env::var_os("KM_EL_ABOX_CHECK").is_none()
        && meta.el_rbox_safe
        && !meta.profile.positive_el_abox_materializable
        && selected_route.is_some_and(|route| super::use_atomic_inproc_elc(route, &meta.profile));
    let cacheable_ht = std::env::var_os("KM_NO_INPROC_HT").is_none()
        && ht_typed_handoff_candidate(selected_route, text.len());
    let cacheable = cacheable_el || cacheable_ht;
    // The subprocess JSON path rebuilds an exactly-sized outer clause vector.
    // Match that footprint before retaining frontend-owned clauses across the
    // phase boundary; spare parser growth capacity otherwise survives into EL
    // completion and raises the classify process's high-water mark.
    if cacheable {
        out.clauses.shrink_to_fit();
    }
    // Exact Elc consumes `out` directly. CertifiedElProduction also consumes
    // it directly and recursively reruns this frontend under ProductionAll if
    // its certificate declines, so neither needs an eager serialized copy.
    //
    // An exact EL leaf that is NOT retained in process (the flat and
    // unstructured members of the band) still runs the isolated EL worker.
    // Mirror `cli::run_ofn`: hand that worker the compact typed-clause
    // sidecar instead of a JSON stream it would have to re-parse, and skip
    // the JSON entirely under the same conditions the subprocess frontend
    // uses (no positive-ABox materialization, no rules, no ABox check).
    let binary_sidecar = !cacheable
        && selected_route == Some(crate::routing::Route::Elc)
        && meta.el_rbox_safe
        && !meta.profile.positive_el_abox_materializable
        && meta.profile.source.rule_axioms == 0
        && std::env::var_os("KM_EL_ABOX_CHECK").is_none();
    let mut elc_binary = None;
    if binary_sidecar {
        let sidecar = TempPath::new(".elc.bin");
        let f = File::create(sidecar.path())?;
        let mut w = std::io::BufWriter::with_capacity(1 << 20, f);
        crate::json_io::write_elc_binary(&mut w, &out.clauses)?;
        std::io::Write::flush(&mut w)?;
        elc_binary = Some(sidecar);
    } else if !cacheable {
        let f = File::create(clauses_path)?;
        let mut w = std::io::BufWriter::with_capacity(1 << 20, f);
        crate::json_io::write_jinput_json(&mut w, &out)?;
        std::io::Write::flush(&mut w)?;
        // The positive-EL ABox certificate reads exactly this serialized
        // input back right after the frontend (and reloads the file only if
        // its merged attempt declines). Hand over the value just written
        // instead of re-parsing it: parsing `write_jinput_json`'s output
        // yields this same value (`positive_el_input_round_trips` below).
        if meta.profile.positive_el_abox_materializable
            || std::env::var_os("KM_EL_ABOX_CHECK").is_some()
        {
            *POSITIVE_EL_INPUT.lock().unwrap_or_else(|e| e.into_inner()) =
                Some((clauses_path.to_path_buf(), out));
            return Ok((meta, None, elc_binary));
        }
        if selected_route == Some(crate::routing::Route::ProductionAll)
            && text.len() <= RECENT_INPUT_SOURCE_MAX
            && std::env::var_os("KM_NO_RECENT_INPUT").is_none()
        {
            restore_recent_input(clauses_path, out);
            return Ok((meta, None, elc_binary));
        }
    }
    let cached = cacheable.then_some(out);
    Ok((meta, cached, elc_binary))
}

pub fn run_ofn_split(cfg: &Config, ont: &Path) -> Result<(TempPath, Meta), OrchestrateError> {
    let (clauses, meta, _cached, _elc_binary) = run_ofn_split_cached(cfg, ont)?;
    Ok((clauses, meta))
}

/// Split frontend output while retaining the already-built typed input for the
/// small in-process path. The serialized file remains authoritative for every
/// subprocess fallback; callers consume the cache only when the selected
/// classifier also runs in this process.
pub fn run_ofn_split_cached(
    cfg: &Config,
    ont: &Path,
) -> Result<
    (
        TempPath,
        Meta,
        Option<crate::json_io::JInput>,
        Option<TempPath>,
    ),
    OrchestrateError,
> {
    // Both passes below close the same positive ABox on finite-rule inputs;
    // the second reads the first's closure (`frontend::pass_cache`).
    crate::frontend::with_pass_cache(|| run_ofn_split_cached_passes(cfg, ont))
}

fn run_ofn_split_cached_passes(
    cfg: &Config,
    ont: &Path,
) -> Result<
    (
        TempPath,
        Meta,
        Option<crate::json_io::JInput>,
        Option<TempPath>,
    ),
    OrchestrateError,
> {
    let mut result = run_ofn_split_cached_once(cfg, ont)?;
    // OWL 2 Direct Semantics: `DataPropertyAssertion(p a v)` holds iff `a` is
    // an instance of `DataHasValue(p v)`. The frontend carries positive data
    // assertions as those class assertions only on request, so that inputs
    // whose assertions are certified irrelevant keep their clause output.
    // When it reports assertions it did not carry, and the drop is not
    // certified harmless, re-run it with the conversion for this whole
    // classification (the key is restored by the caller's environment guard).
    // Whatever stays uncarried after that (negative assertions, a literal
    // vocabulary above the cap) is published as dropped axioms.
    // The conversion may wait only for a schedule that carries the
    // assertions itself: the automatic bounded bridge-first attempts, which
    // re-run this frontend in full when they decline. On a forced route the
    // frontend's early return for uncarried assertions also leaves `named`
    // empty, but no such attempt follows.
    let automatic_requested =
        std::env::var("KM_ROUTE").as_deref() == Ok(crate::routing::Route::Auto.as_str());
    let deferred_for_bounded_bridge = result.1.named.is_empty()
        && std::env::var_os("KM_NO_BOUNDED_BRIDGE_SHORT_CIRCUIT").is_none()
        && result
            .1
            .route
            .parse::<crate::routing::Route>()
            .ok()
            .is_some_and(|route| {
                super::bounded_bridge_first_scheduled(automatic_requested, route, &result.1.profile)
            });
    if result.1.uncarried_data_assertions > 0
        && !data_assertions_as_class_requested()
        && !deferred_for_bounded_bridge
    {
        if std::env::var_os("KM_TIMING").is_some() {
            eprintln!(
                "KM_TIMING frontend: {} data-property assertion(s) not carried; \
                 re-running with the DataHasValue conversion",
                result.1.uncarried_data_assertions
            );
        }
        std::env::set_var("KM_DATA_ASSERTION_AS_CLASS", "1");
        result = run_ofn_split_cached_once(cfg, ont)?;
        if std::env::var_os("KM_TIMING").is_some() && result.1.uncarried_data_assertions > 0 {
            eprintln!(
                "KM_TIMING frontend: {} data-property assertion(s) stay uncarried after the conversion",
                result.1.uncarried_data_assertions
            );
        }
    }
    super::UNCARRIED_DATA_ASSERTIONS.with(|u| u.set(result.1.uncarried_data_assertions));
    let dropped_source: u64 = result.1.dropped_source_axioms.values().sum();
    if std::env::var_os("KM_TIMING").is_some() && dropped_source > 0 {
        eprintln!(
            "KM_TIMING frontend: {} source axiom(s) not represented: {:?}",
            dropped_source, result.1.dropped_source_axioms
        );
    }
    super::DROPPED_SOURCE_AXIOMS.with(|u| u.set(dropped_source));
    super::DROPPED_SOURCE_DETAIL.with(|d| d.borrow_mut().clone_from(&result.1.dropped_source_axioms));
    super::ROUTE_APPROXIMATIONS.with(|d| d.borrow_mut().clone_from(&result.1.route_approximations));
    super::ONE_SORTED_DATA_SUCCESSORS.with(|u| u.set(result.1.one_sorted_data_successors));
    if result.1.one_sorted_data_successors {
        // A one-sorted stream is stronger than the source (see above).
        super::anytime::poison("one-sorted clause stream");
    }
    Ok(result)
}

fn data_assertions_as_class_requested() -> bool {
    std::env::var_os("KM_DATA_ASSERTION_AS_CLASS").is_some_and(|value| value != "0")
}

fn run_ofn_split_cached_once(
    cfg: &Config,
    ont: &Path,
) -> Result<
    (
        TempPath,
        Meta,
        Option<crate::json_io::JInput>,
        Option<TempPath>,
    ),
    OrchestrateError,
> {
    // Trust holds only for the registered file itself, read unconverted.
    let trusted = super::is_trusted_rewrite(ont);
    let prepared = super::input::prepare_for_reasoning(ont)?;
    let trusted = trusted && prepared.path() == ont;
    let ont = prepared.path();
    let clauses = TempPath::new(".clauses.json");

    // In-process fast path for small ontologies (avoids the ofn subprocess).
    // Very large inputs in the measured band also benefit: structured exact-EL
    // leaves can pass their already-built clauses directly to completion, while
    // the two certified-EL controls preserve their isolated completion route.
    // Any failure falls through to the subprocess path below (identical output).
    let source_bytes = std::fs::metadata(ont).map(|m| m.len()).unwrap_or(0);
    let small = use_in_process_ofn(ont, source_bytes);
    // Above the small bound, the measured exact-EL band is admitted only
    // after the lexical screen. The explicit size override keeps its
    // unscreened meaning for experiments.
    let screened_el_band = !small
        && std::env::var_os("KM_INPROC_OFN_MAX").is_none()
        && in_process_el_band(source_bytes);
    if (small || screened_el_band) && std::env::var_os("KM_NO_INPROC_OFN").is_none() {
        let timing = std::env::var_os("KM_TIMING").is_some();
        let t_read = std::time::Instant::now();
        if let Ok(text) = std::fs::read_to_string(ont) {
            let read_s = t_read.elapsed().as_secs_f64();
            let t_screen = std::time::Instant::now();
            let admitted = !screened_el_band || source_looks_exact_el(&text);
            let screen_s = t_screen.elapsed().as_secs_f64();
            if admitted {
                let t_parse = std::time::Instant::now();
                let frontend = || run_ofn_in_process(&text, clauses.path());
                let parsed = if trusted {
                    crate::frontend::with_trusted_rewrite(frontend)
                } else {
                    frontend()
                };
                match parsed {
                    Ok((meta, cached, elc_binary)) => {
                        drop(text);
                        crate::mem::release_transient_heap();
                        if timing {
                            eprintln!(
                                "KM_TIMING in-process frontend: read={read_s:.2}s screen={screen_s:.2}s \
                                 parse+clausify+handoff={:.2}s cached={} sidecar={}",
                                t_parse.elapsed().as_secs_f64(),
                                cached.is_some(),
                                elc_binary.is_some()
                            );
                        }
                        return Ok((clauses, meta, cached, elc_binary));
                    }
                    // OutOfFragment is a real verdict (not a transient failure): surface it
                    // exactly as the subprocess exit-3 path does, don't silently retry.
                    Err(e @ OrchestrateError::OutOfFragment(_)) => return Err(e),
                    Err(_) => { /* fall through to the subprocess path */ }
                }
            } else if timing {
                eprintln!(
                    "KM_TIMING in-process frontend declined by the exact-EL screen: bytes={source_bytes} screen={screen_s:.2}s"
                );
            }
        }
    }

    let meta = TempPath::new(".meta.json");
    let elc_binary = TempPath::new(".elc.bin");
    let stderr = TempPath::new(".ofn.err");

    // This process blocks in `status()` while the isolated frontend parses.
    // A declined in-process attempt above, or the caller's outer frontend on
    // the recursive probe and fallback routes, leaves freed pages here that
    // the process-tree watchdog would otherwise count beside the child.
    crate::mem::release_transient_heap();
    let keep_clauses_dir = std::env::var_os("KM_KEEP_CLAUSES")
        .filter(|d| !d.is_empty() && !Path::new(d).join("clauses.json").exists());
    let (ofn_prog, ofn_pre) = cfg.ofn_cmd();
    let mut command = Command::new(&ofn_prog);
    command
        .args(&ofn_pre)
        .arg(ont)
        .arg("--meta")
        .arg(meta.path());
    if keep_clauses_dir.is_none() {
        command.arg("--elc-binary").arg(elc_binary.path());
    }
    // When this classification's own `check_user_source` accepted exactly the
    // bytes now in this file (byte equality with the retained copy, never a
    // hash or a flag), hand the worker those bytes on stdin. It parses them
    // without validating them again, instead of re-reading the file and
    // repeating the check: on ore_ont_12567 and 12128 the repeat was 3.5 s of
    // the worker's 14 s. Anything else (no cache, lenient rewrite, converted
    // input, a file that changed) leaves the worker on its own validation.
    let validated_source = (!trusted && std::env::var_os("KM_NO_VALIDATED_STDIN").is_none())
        .then(|| std::fs::read_to_string(ont).ok())
        .flatten()
        .filter(|text| crate::frontend::conformance::cached_user_source_accepted(text));
    if validated_source.is_some() {
        command.arg("--source-stdin");
    }
    command
        .stdin(if validated_source.is_some() { Stdio::piped() } else { Stdio::null() })
        .stdout(File::create(clauses.path())?)
        .stderr(File::create(stderr.path())?)
        .env(crate::frontend::CLASSIFIER_EXTENDED_ATOMIC_ABOX_ENV, "1");
    // The worker skips re-validation only for exactly this registered file.
    if trusted {
        command.env(super::TRUSTED_REWRITE_ENV, ont);
    } else {
        command.env_remove(super::TRUSTED_REWRITE_ENV);
    }
    crate::frontend::synthetic::attach_to_command(&mut command);
    crate::mem::release_code_pages();
    let mut child = command.spawn().map_err(|e| OrchestrateError::Spawn {
        bin: "ofn".into(),
        source: e,
    })?;
    let feeder = match (validated_source, child.stdin.take()) {
        (Some(text), Some(mut stdin)) => Some(std::thread::spawn(move || {
            // A worker that exits early closes the pipe; its status reports why.
            let _ = std::io::Write::write_all(&mut stdin, text.as_bytes());
        })),
        _ => None,
    };
    let status = child.wait().map_err(|e| OrchestrateError::Spawn {
        bin: "ofn".into(),
        source: e,
    })?;
    if let Some(feeder) = feeder {
        let _ = feeder.join();
    }

    let code = crate::orchestrate::engine_run::exit_status_code(&status);
    if code == 3 {
        let msg = std::fs::read_to_string(stderr.path()).unwrap_or_default();
        let msg = msg.trim();
        return Err(OrchestrateError::OutOfFragment(if msg.is_empty() {
            "out of fragment".into()
        } else {
            msg.into()
        }));
    }
    if code != 0 {
        let msg = std::fs::read_to_string(stderr.path()).unwrap_or_default();
        return Err(OrchestrateError::Worker {
            bin: "ofn".into(),
            code,
            stderr: msg,
        });
    }
    if let Some(dir) = keep_clauses_dir {
        let dir_path = Path::new(&dir);
        std::fs::create_dir_all(dir_path)?;
        std::fs::copy(clauses.path(), dir_path.join("clauses.json"))?;
    }
    // Read the whole meta file and parse with `from_slice`, NOT
    // `from_reader(File)`: serde_json's reader path is unbuffered here and
    // parses a large meta (ore_ont_10073: 21 MB, 473k iri_map entries) ~14 s
    // vs <1 s from a slice — it was the dominant cost of the frontend phase on
    // large ontologies (19 s → 5 s).
    let meta_bytes = std::fs::read(meta.path())?;
    let meta_parsed: Meta = serde_json::from_slice(&meta_bytes)?;
    // Certificate mode: the graph writer names classes by the same map as
    // the in-process path (without it, it wrote internal local names, which
    // the checker cannot resolve: ore_ont_2397 left every witness unnamed).
    if crate::konclude_ht::bridge::ht_cert_dir().is_some() {
        crate::konclude_ht::bridge::ht_cert_set_iri_map(
            meta_parsed.iri_map.iter().map(|(k, v)| (k.clone(), v.clone())).collect(),
        );
    }
    let elc_binary = std::fs::metadata(elc_binary.path())
        .ok()
        .filter(|metadata| metadata.len() > 8)
        .map(|_| elc_binary);
    Ok((clauses, meta_parsed, None, elc_binary))
}

/// Produce the normalised clause vector and `Meta` for the Lean EL reference
/// stage under the automatic route's frontend configuration.
pub fn run_ofn_for_reference(
    cfg: &Config,
    ont: &Path,
) -> Result<(Vec<crate::json_io::JClause>, Meta), OrchestrateError> {
    let prepared = super::input::prepare_for_reasoning(ont)?;
    let text = std::fs::read_to_string(prepared.path())?;
    let _env_guard = crate::routing::EnvironmentGuard::capture();
    std::env::set_var("KM_ROUTE", crate::routing::Route::Auto.as_str());
    if let Ok(result) = crate::frontend::ofn_to_clauses_for_classifier(&text) {
        if result.uncarried_data_assertions == 0 {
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
                rbox: result.rbox,
                nominal_abox: result.nominal_abox,
                data_roles: result.data_roles,
                separable_abox_export: result.separable_abox_export,
                synthetic: result.synthetic,
                synthetic_classes: result.synthetic_classes,
                ground_private_classes: result.ground_private_classes,
                synthetic_individuals: result.synthetic_individuals,
                synthetic_roles: result.synthetic_roles,
            };
            return Ok((result.clauses, meta));
        }
    }
    let _ = cfg;
    Err(OrchestrateError::OutOfFragment(
        "frontend failed for reference stage".into(),
    ))
}

/// Run `ofn` once with `KM_ABSORB` forced on/off, streaming the (full) clause
/// set to a temp file (the engine ignores the extra meta keys). Used by the
/// absorption portfolio to obtain the *plain* clause set. Port of
/// `_ofn_clauses_file`; returns None on any failure.
pub fn run_ofn_plain(cfg: &Config, ont: &Path, absorb: bool) -> Option<TempPath> {
    run_ofn_plain_with_ieee(cfg, ont, absorb, false)
}

/// Like [`run_ofn_plain`], optionally disabling IEEE monotone threshold
/// rewriting in the spawned `ofn` probe so CB fallback arms stay on the
/// negation-free base cell encoding for small interval counts.
pub fn run_ofn_plain_with_ieee(
    cfg: &Config,
    ont: &Path,
    absorb: bool,
    suppress_ieee_thresholds: bool,
) -> Option<TempPath> {
    let prepared = super::input::prepare_for_reasoning(ont).ok()?;
    let ont = prepared.path();
    let clauses = TempPath::new(".clauses.json");
    let (ofn_prog, ofn_pre) = cfg.ofn_cmd();
    // The plain probe runs inside the CB arm of a race. When another arm
    // wins, the discarded CB arm must not keep the (single) CPU busy re-parsing
    // the source, nor hold up the race's scope join until the parse ends.
    let mut command = Command::new(&ofn_prog);
    command
        .args(&ofn_pre)
        .arg(ont)
        .stdin(Stdio::null())
        .stdout(File::create(clauses.path()).ok()?)
        .stderr(Stdio::null())
        .env_remove(crate::frontend::CLASSIFIER_EXTENDED_ATOMIC_ABOX_ENV)
        .env("KM_ABSORB", if absorb { "1" } else { "0" });
    if suppress_ieee_thresholds {
        command.env("KM_NO_IEEE_THRESHOLDS", "1");
    }
    crate::frontend::synthetic::attach_to_command(&mut command);
    let status = crate::orchestrate::engine_run::status_cancellable(&mut command)?;
    if status.code() == Some(0) {
        Some(clauses)
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::{
        giant_source_uses_certified_rbox, ht_typed_handoff_candidate, in_process_el_band,
        run_ofn_in_process, source_looks_exact_el, use_in_process_ofn, TempPath,
        IN_PROCESS_GENERAL_HT_MAX, IN_PROCESS_OFN_MAX, MEASURED_IN_PROCESS_EL_OFN_MAX,
    };

    /// The positive-EL handoff passes on the value `write_jinput_json` just
    /// wrote. It must equal what parsing that output yields (compared through
    /// serde's canonical encoding) for frontend inputs of that shape.
    #[test]
    fn positive_el_input_round_trips() {
        let _test_env = crate::test_env::write();
        // The handoff depends on KM_ROUTE and KM_NO_INPROC_ELC, which other
        // tests set while they hold this lock.
        let _environment_lock = crate::frontend::lock_test_environment();
        let sources = [
            "Prefix(:=<http://e/>)\nOntology(\nSubClassOf(:A ObjectSomeValuesFrom(:r :B))\n\
             SubClassOf(ObjectIntersectionOf(:B :C) :D)\nSubObjectPropertyOf(:r :s)\n\
             ClassAssertion(:A :a)\nClassAssertion(:C :b)\nObjectPropertyAssertion(:r :a :b)\n\
             ObjectPropertyAssertion(:s :b :c)\n)\n",
            "Prefix(:=<http://e/>)\nOntology(\nEquivalentClasses(:A ObjectIntersectionOf(:B ObjectSomeValuesFrom(:r :C)))\n\
             TransitiveObjectProperty(:r)\nClassAssertion(:B :x)\nObjectPropertyAssertion(:r :x :y)\n\
             ClassAssertion(:C :y)\nSameIndividual(:y :z)\nDifferentIndividuals(:x :w)\n)\n",
            "Prefix(:=<http://e/>)\nPrefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)\nOntology(\n\
             Declaration(Class(:A))\nAnnotationAssertion(rdfs:label :A \"a\")\nObjectPropertyDomain(:r :A)\n\
             DisjointClasses(:A :B)\nClassAssertion(ObjectSomeValuesFrom(:r owl:Thing) :i)\n)\n",
        ];
        for source in sources {
            let clauses = TempPath::new(".clauses.json");
            let (_, cached, _) = run_ofn_in_process(source, clauses.path()).expect("frontend parses");
            let input = cached
                .or_else(|| super::take_positive_el_input(clauses.path()))
                .unwrap_or_else(|| {
                    serde_json::from_slice(&std::fs::read(clauses.path()).unwrap()).unwrap()
                });
            let mut written = Vec::new();
            crate::json_io::write_jinput_json(&mut written, &input).unwrap();
            let parsed: crate::json_io::JInput = serde_json::from_slice(&written).unwrap();
            assert_eq!(
                serde_json::to_vec(&input).unwrap(),
                serde_json::to_vec(&parsed).unwrap(),
                "{source}"
            );
        }
    }

    #[test]
    fn general_ht_typed_handoff_is_bounded_but_shoq_is_not() {
        let _test_env = crate::test_env::write();
        use crate::routing::Route;

        assert!(ht_typed_handoff_candidate(
            Some(Route::HtGeneral),
            IN_PROCESS_GENERAL_HT_MAX - 1,
        ));
        assert!(!ht_typed_handoff_candidate(
            Some(Route::HtGeneral),
            IN_PROCESS_GENERAL_HT_MAX,
        ));
        assert!(ht_typed_handoff_candidate(
            Some(Route::HtShoq),
            IN_PROCESS_GENERAL_HT_MAX,
        ));
        assert!(ht_typed_handoff_candidate(
            Some(Route::HtBridge),
            IN_PROCESS_GENERAL_HT_MAX - 1,
        ));
        assert!(!ht_typed_handoff_candidate(
            Some(Route::HtBridge),
            IN_PROCESS_GENERAL_HT_MAX,
        ));
        assert!(!ht_typed_handoff_candidate(Some(Route::Elc), 1));
    }

    #[test]
    fn exact_el_screen_admits_inverse_rich_el_and_rejects_non_el_constructors() {
        let _test_env = crate::test_env::write();
        assert!(source_looks_exact_el(
            "Ontology(SubClassOf(<A> ObjectSomeValuesFrom(<r> <B>)) \
             SubClassOf(ObjectIntersectionOf(<A> <B>) <C>) \
             InverseObjectProperties(<r> <s>) TransitiveObjectProperty(<r>) \
             SymmetricObjectProperty(<s>) \
             SubObjectPropertyOf(ObjectPropertyChain(<r> <s>) <t>) \
             ClassAssertion(<A> <a>) ObjectPropertyAssertion(<r> <a> <b>) \
             DisjointClasses(<A> <B>) EquivalentClasses(<C> <D>))"
        ));
        for source in [
            "Ontology(SubClassOf(<A> ObjectUnionOf(<B> <C>)))",
            "Ontology(SubClassOf(<A> ObjectComplementOf(<B>)))",
            "Ontology(SubClassOf(<A> ObjectAllValuesFrom(<r> <B>)))",
            "Ontology(SubClassOf(<A> ObjectMaxCardinality(1 <r>)))",
            "Ontology(SubClassOf(<A> ObjectOneOf(<a>)))",
            "Ontology(FunctionalObjectProperty(<r>))",
            "Ontology(Declaration(DataProperty(<p>)))",
            "Ontology(Declaration(Datatype(<d>)))",
            "Ontology(SubClassOf(<A> DataSomeValuesFrom(<p> xsd:integer)))",
            "Ontology(DifferentIndividuals(<a> <b>))",
            "Ontology(SameIndividual(<a> <b>))",
            "Ontology(Import(<http://example.org/o>))",
            "Ontology(DLSafeRule(Body() Head()))",
        ] {
            assert!(!source_looks_exact_el(source), "{source}");
        }
        // Identifiers are matched whole and only in constructor position: a
        // class named after a constructor is still an ordinary class.
        assert!(source_looks_exact_el(
            "Ontology(SubClassOf(<ObjectUnionOf> <B>) SubClassOf(<x:ObjectUnionOfThing> <B>))"
        ));
        assert!(source_looks_exact_el(""));
    }

    #[test]
    fn in_process_el_band_sits_between_the_small_and_giant_bounds() {
        let _test_env = crate::test_env::write();
        assert!(!in_process_el_band(IN_PROCESS_OFN_MAX - 1));
        assert!(in_process_el_band(IN_PROCESS_OFN_MAX));
        assert!(in_process_el_band(MEASURED_IN_PROCESS_EL_OFN_MAX - 1));
        assert!(!in_process_el_band(MEASURED_IN_PROCESS_EL_OFN_MAX));
        // The size rule alone never admits the band: the screen decides.
        let path = TempPath::new(".ofn");
        assert!(use_in_process_ofn(path.path(), IN_PROCESS_OFN_MAX - 1));
        assert!(!use_in_process_ofn(path.path(), IN_PROCESS_OFN_MAX));
        assert!(!use_in_process_ofn(
            path.path(),
            MEASURED_IN_PROCESS_EL_OFN_MAX - 1
        ));
    }

    #[test]
    fn in_process_frontend_retains_flat_el_with_unused_punned_properties() {
        let _test_env = crate::test_env::write();
        let _environment_lock = crate::frontend::lock_test_environment();
        let _guard = crate::routing::EnvironmentGuard::capture();
        struct RestoreInprocElc(Option<std::ffi::OsString>);
        impl Drop for RestoreInprocElc {
            fn drop(&mut self) {
                match &self.0 {
                    Some(value) => std::env::set_var("KM_NO_INPROC_ELC", value),
                    None => std::env::remove_var("KM_NO_INPROC_ELC"),
                }
            }
        }
        let _inproc_guard = RestoreInprocElc(std::env::var_os("KM_NO_INPROC_ELC"));
        std::env::set_var("KM_ROUTE", "elc");
        std::env::remove_var("KM_EL_ABOX_CHECK");
        for declaration in ["ObjectProperty", "DataProperty"] {
            let source = format!(
                "Ontology(Declaration(Class(<urn:A>)) Declaration(Class(<urn:B>)) \
                 Declaration({declaration}(<urn:B>)) SubClassOf(<urn:A> <urn:B>))"
            );
            std::env::remove_var("KM_NO_INPROC_ELC");
            let clauses = TempPath::new(".clauses.json");
            let (meta, cached, sidecar) =
                run_ofn_in_process(&source, clauses.path()).expect("frontend parses");
            assert_eq!(meta.route, "elc");
            assert!(meta.el_rbox_safe);
            assert_eq!(meta.profile.source.logical_axioms, 1);
            assert_eq!(meta.profile.source.rbox_axioms, 0);
            assert_eq!(meta.profile.source.existentials, 0);
            assert_eq!(meta.profile.source.distinct_object_properties,
                u64::from(declaration == "ObjectProperty"));
            assert_eq!(meta.profile.source.distinct_data_properties,
                u64::from(declaration == "DataProperty"));
            let cached = cached.expect("unused declarations retain the typed EL input");
            assert!(sidecar.is_none());
            assert!(!clauses.path().exists());

            // Exercise the unchanged isolated worker's actual binary handoff
            // on the same source, and compare every clause with the typed input.
            std::env::set_var("KM_NO_INPROC_ELC", "1");
            let worker_clauses = TempPath::new(".clauses.json");
            let (_, worker_cached, worker_sidecar) =
                run_ofn_in_process(&source, worker_clauses.path()).expect("worker frontend parses");
            assert!(worker_cached.is_none());
            let worker_sidecar = worker_sidecar.expect("isolated EL binary handoff");
            let decoded = crate::json_io::decode_elc_binary(
                &std::fs::read(worker_sidecar.path()).unwrap())
                .unwrap().expect("EL binary header");
            assert!(cached.clauses == decoded, "typed and worker clauses differ");
        }
    }

    #[test]
    fn in_process_frontend_writes_the_el_binary_sidecar_for_an_uncached_el_route() {
        let _test_env = crate::test_env::write();
        let _environment_lock = crate::frontend::lock_test_environment();
        let _guard = crate::routing::EnvironmentGuard::capture();
        std::env::set_var("KM_ROUTE", "elc");
        std::env::remove_var("KM_EL_ABOX_CHECK");
        std::env::remove_var("KM_NO_INPROC_ELC");
        // Five declared classes over three axioms sit below the structured
        // ratio, and the existential excludes the small flat admission, so
        // the exact EL leaf is not retained in process. The worker boundary
        // must then receive the compact handoff, not a JSON stream.
        let source = "Ontology(Declaration(Class(<urn:A>)) Declaration(Class(<urn:B>)) \
                      Declaration(Class(<urn:C>)) Declaration(Class(<urn:D>)) Declaration(Class(<urn:E>)) \
                      SubClassOf(<urn:A> ObjectSomeValuesFrom(<urn:r> <urn:B>)) \
                      SubClassOf(ObjectSomeValuesFrom(<urn:r> <urn:B>) <urn:C>) SubClassOf(<urn:D> <urn:E>))";
        let clauses = TempPath::new(".clauses.json");
        let (meta, cached, sidecar) =
            run_ofn_in_process(source, clauses.path()).expect("frontend parses");
        assert_eq!(meta.route, "elc");
        assert!(meta.el_rbox_safe);
        assert!(cached.is_none());
        let sidecar = sidecar.expect("an uncached exact EL leaf writes the binary sidecar");
        assert!(!clauses.path().exists());
        let bytes = std::fs::read(sidecar.path()).unwrap();
        let decoded = crate::json_io::decode_elc_binary(&bytes)
            .unwrap()
            .expect("compact EL handoff header");
        assert!(!decoded.is_empty());
    }

    #[test]
    fn in_process_frontend_retains_the_selected_shoq_input() {
        let _test_env = crate::test_env::write();
        let _environment_lock = crate::frontend::lock_test_environment();
        let _guard = crate::routing::EnvironmentGuard::capture();
        // Route selection itself has a separate profile regression test. This
        // fixture exercises the typed-handoff contract of a selected leaf.
        std::env::set_var("KM_ROUTE", "ht_shoq");
        std::env::remove_var("KM_NO_INPROC_HT");
        let source = "Ontology(Declaration(Class(<urn:A>)) Declaration(ObjectProperty(<urn:r>)) \
                      EquivalentClasses(<urn:A> ObjectExactCardinality(128 <urn:r>)))";
        let clauses = TempPath::new(".clauses.json");
        let (meta, cached, sidecar) =
            run_ofn_in_process(source, clauses.path()).expect("frontend parses");
        assert_eq!(meta.route, "ht_shoq");
        assert!(cached.is_some(), "SHOQ must cross the typed handoff");
        assert!(sidecar.is_none());
        assert!(!clauses.path().exists());
    }

    #[test]
    fn in_process_frontend_retains_the_selected_general_ht_input() {
        let _test_env = crate::test_env::write();
        let _environment_lock = crate::frontend::lock_test_environment();
        let _guard = crate::routing::EnvironmentGuard::capture();
        std::env::set_var("KM_ROUTE", "ht_general");
        std::env::remove_var("KM_NO_INPROC_HT");
        let source = "Ontology(Declaration(Class(<urn:A>)) Declaration(Class(<urn:B>)) \
                      SubClassOf(<urn:A> ObjectComplementOf(<urn:B>)))";
        let clauses = TempPath::new(".clauses.json");
        let (meta, cached, sidecar) =
            run_ofn_in_process(source, clauses.path()).expect("frontend parses");
        assert_eq!(meta.route, "ht_general");
        assert!(cached.is_some(), "general HT must cross the typed handoff");
        assert!(sidecar.is_none());
        assert!(!clauses.path().exists());
    }

    #[test]
    fn in_process_frontend_retains_the_selected_bridge_input() {
        let _test_env = crate::test_env::write();
        let _environment_lock = crate::frontend::lock_test_environment();
        let _guard = crate::routing::EnvironmentGuard::capture();
        std::env::set_var("KM_ROUTE", "ht_bridge");
        std::env::remove_var("KM_NO_INPROC_HT");
        let source = "Ontology(Declaration(Class(<urn:A>)) Declaration(Class(<urn:B>)) \
                      SubClassOf(<urn:A> <urn:B>))";
        let clauses = TempPath::new(".clauses.json");
        let (meta, cached, sidecar) =
            run_ofn_in_process(source, clauses.path()).expect("frontend parses");
        assert_eq!(meta.route, "ht_bridge");
        assert!(cached.is_some(), "bridge must cross the typed handoff");
        assert!(sidecar.is_none());
        assert!(!clauses.path().exists());
    }

    #[test]
    fn giant_rbox_scan_detects_tokens_across_chunk_boundaries() {
        let _test_env = crate::test_env::write();
        let path = TempPath::new(".ofn");
        let token = b"TransitiveObjectProperty(";
        let mut input = vec![b'x'; (64 << 10) - token.len() / 2];
        input.extend_from_slice(token);
        input.extend_from_slice(b"<urn:r>)");
        std::fs::write(path.path(), input).unwrap();
        assert!(giant_source_uses_certified_rbox(path.path()).unwrap());
    }

    #[test]
    fn giant_rbox_scan_accepts_plain_el_source() {
        let _test_env = crate::test_env::write();
        let path = TempPath::new(".ofn");
        std::fs::write(
            path.path(),
            b"Ontology(SubClassOf(<urn:A> ObjectSomeValuesFrom(<urn:r> <urn:B>)))",
        )
        .unwrap();
        assert!(!giant_source_uses_certified_rbox(path.path()).unwrap());
    }

    #[test]
    fn giant_rbox_scan_checks_tail_then_full_source() {
        let _test_env = crate::test_env::write();
        let tail_path = TempPath::new(".ofn");
        let mut tail_input = vec![b'x'; (1 << 20) + 4096];
        tail_input.extend_from_slice(b"InverseObjectProperties(<urn:r> <urn:s>)");
        std::fs::write(tail_path.path(), tail_input).unwrap();
        assert!(giant_source_uses_certified_rbox(tail_path.path()).unwrap());

        let prefix_path = TempPath::new(".ofn");
        let mut prefix_input = b"SymmetricObjectProperty(<urn:r>)".to_vec();
        prefix_input.resize((1 << 20) + 4096, b'x');
        std::fs::write(prefix_path.path(), prefix_input).unwrap();
        assert!(giant_source_uses_certified_rbox(prefix_path.path()).unwrap());
    }
}
