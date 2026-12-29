//! `km classify --export-model FILE [--export-model-budget SECONDS]`: a model of
//! the ontology over source names, as JSON lines (`docs/MODEL-EXPORT.md`).
//!
//! When `--export-model` is active during `km classify`, the answering route
//! records its terminal saturation or completion state directly (`el-canonical`
//! from `elcomplete` or `flat_nf1`, `ht-bridge` from `konclude_ht::bridge`,
//! `cb-horn` from `Reasoner::saturate_inner`) and `finish_and_write` formats
//! that captured state without re-parsing or re-classifying the ontology.
//! When `export` is called standalone (e.g., from unit tests), it runs the
//! answering route once under `KM_EXPORT_MODEL_ACTIVE=1` and writes the model.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

use super::config::Config;
use super::{cb_to_ht, frontend_run, OrchestrateError};

/// Serialized model payload written by a worker subprocess (when
/// `KM_WORKER_MODEL_OUT` is set) or held in memory by an in-process worker.
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub(crate) enum WorkerModelPayload {
    El(Result<crate::elcomplete::ElModel, String>),
    Bridge(Result<crate::konclude_ht::bridge::BridgeExportModel, String>),
    Cb(Result<crate::engine::CbExportModel, String>),
    Declined(String),
}

/// A model over internal (clause-stream) names, before the source mapping.
#[derive(Clone, Debug)]
pub(crate) struct RawModel {
    pub route: &'static str,
    /// Internal context or node name per element (for the `context` field).
    pub contexts: Vec<String>,
    pub labels: Vec<Vec<String>>,
    pub edges: Vec<(usize, String, usize)>,
    /// `(element, blocker)` for a finite representation with blocking.
    pub blocked: Vec<(usize, usize)>,
    /// Whether every satisfiable class witness satisfies only its entailed
    /// superclasses.
    pub witness_exact: bool,
    /// Per-class exactness override when individual witnesses differ.
    pub witness_exact_by_class: BTreeMap<String, bool>,
    /// Named class (internal name) to its witness element.
    pub witnesses: BTreeMap<String, usize>,
    /// Additional split-witness elements for classes whose superclasses are
    /// separated across multiple elements (covering unions).
    pub extra_witnesses: Vec<(String, usize)>,
    /// The role closure a consumer must apply to the edges.
    pub closure: &'static str,
    /// Present when `--export-model-budget` expired before all per-class
    /// witnesses were constructed (`"status": "partial"`).
    pub partial_reason: Option<String>,
    /// Projected data-property assertions `(owner_iri, prop_iri, literal)` from
    /// `data_abox_projection` or `value_projection`.
    pub extra_values: Vec<(String, String, String)>,
    /// Consistency-only labels, edges, and blocked pairs (`base_comp` on
    /// `ht-bridge`, snapshotted before adjoining per-class witness roots and
    /// before unreachable-node pruning).
    pub base_labels: Vec<Vec<String>>,
    pub base_edges: Vec<(usize, String, usize)>,
    pub base_blocked: Vec<(usize, usize)>,
    /// True when the solver elided or quotiented the ABox during TBox
    /// classification and `apply_post_hooks` / `flat_nf1` attached individuals
    /// to shared TBox or universal elements.
    pub abox_elided: bool,
}

#[derive(Default)]
struct ExportSession {
    budget_secs: Option<f64>,
    inconsistent: bool,
    declined_reason: Option<String>,
    flat_nf1_state: Option<super::flat_nf1::FlatNf1ExportState>,
    flat_nf1_synthetic: crate::frontend::synthetic::SyntheticEntities,
    engine_meta: Option<frontend_run::Meta>,
    worker_model_path: Option<PathBuf>,
    worker_model_payload: Option<Arc<WorkerModelPayload>>,
    unsat_iris: Vec<String>,
    inproc_payload: Option<WorkerModelPayload>,
    projected_data_assertions: Vec<(String, String, String)>,
    abox_quotient_atomic: Option<Vec<(String, String)>>,
    abox_quotient_blocks: Option<Vec<(String, Vec<String>)>>,
    positive_abox_quotient_comps: Option<Vec<Vec<String>>>,
    mirror_specs: Option<Vec<(String, String, Option<String>)>>,
    resolved_model: Option<Result<Option<(RawModel, frontend_run::Meta)>, String>>,
}

static SESSION: Mutex<ExportSession> = Mutex::new(ExportSession {
    budget_secs: None,
    inconsistent: false,
    declined_reason: None,
    flat_nf1_state: None,
    flat_nf1_synthetic: crate::frontend::synthetic::SyntheticEntities {
        classes: BTreeSet::new(),
        individuals: BTreeSet::new(),
        roles: BTreeSet::new(),
        probe_classes: BTreeSet::new(),
        probe_fillers: BTreeSet::new(),
        ground_private_classes: BTreeSet::new(),
        ground_private_shorts: BTreeSet::new(),
        rule_part_classes: BTreeSet::new(),
        data_probe_datatypes: BTreeSet::new(),
        skolem_individuals: BTreeSet::new(),
    },
    engine_meta: None,
    worker_model_path: None,
    worker_model_payload: None,
    unsat_iris: Vec::new(),
    inproc_payload: None,
    projected_data_assertions: Vec::new(),
    abox_quotient_atomic: None,
    abox_quotient_blocks: None,
    positive_abox_quotient_comps: None,
    mirror_specs: None,
    resolved_model: None,
});

/// The classification answer of the session (named subsumptions and
/// unsatisfiable classes, source names), recorded only when it is exact:
/// consistent, nothing dropped, not approximate. A declined route structure
/// falls back to a finite-model search with the separations it implies.
static ANSWER: Mutex<Option<(Vec<[String; 2]>, Vec<String>)>> = Mutex::new(None);

/// Record the published answer for the export fallback (`finish_and_write`).
pub(crate) fn record_answer(subsumptions: Vec<[String; 2]>, unsatisfiable: Vec<String>) {
    *ANSWER.lock().unwrap_or_else(|e| e.into_inner()) = Some((subsumptions, unsatisfiable));
}

/// Arm model export before `km classify` runs so the answering route captures
/// its live state directly.
pub fn begin_session(budget_secs: Option<f64>) {
    *ANSWER.lock().unwrap_or_else(|e| e.into_inner()) = None;
    let mut g = SESSION.lock().unwrap_or_else(|e| e.into_inner());
    *g = ExportSession {
        budget_secs,
        ..Default::default()
    };
    std::env::set_var("KM_EXPORT_MODEL_ACTIVE", "1");
    if let Some(b) = budget_secs {
        std::env::set_var("KM_EXPORT_MODEL_BUDGET_S", b.to_string());
    } else {
        std::env::remove_var("KM_EXPORT_MODEL_BUDGET_S");
    }
}

pub(crate) fn write_worker_model_payload_if_requested(payload: &WorkerModelPayload) {
    if let Some(path) = std::env::var_os("KM_WORKER_MODEL_OUT") {
        if let Ok(file) = std::fs::File::create(path) {
            let mut w = std::io::BufWriter::new(file);
            let _ = serde_json::to_writer(&mut w, payload);
            let _ = w.flush();
        }
    } else if std::env::var_os("KM_EXPORT_MODEL_ACTIVE").is_some() {
        let mut g = SESSION.lock().unwrap_or_else(|e| e.into_inner());
        g.inproc_payload = Some(payload.clone());
    }
}

pub(crate) fn take_inproc_worker_payload() -> Option<WorkerModelPayload> {
    if std::env::var_os("KM_EXPORT_MODEL_ACTIVE").is_none() {
        return None;
    }
    let mut g = SESSION.lock().unwrap_or_else(|e| e.into_inner());
    g.inproc_payload.take()
}

pub(crate) fn worker_model_sidecar_if_exists(stdout_path: &Path) -> Option<PathBuf> {
    if std::env::var_os("KM_EXPORT_MODEL_ACTIVE").is_none() {
        return None;
    }
    let mut p = stdout_path.as_os_str().to_os_string();
    p.push(".model");
    let pb = PathBuf::from(p);
    pb.is_file().then_some(pb)
}

pub(crate) fn record_flat_nf1_state(state: super::flat_nf1::FlatNf1ExportState) {
    let synthetic = crate::frontend::synthetic::current();
    let mut g = SESSION.lock().unwrap_or_else(|e| e.into_inner());
    g.flat_nf1_state = Some(state);
    g.flat_nf1_synthetic = synthetic;
}

pub(crate) fn record_inconsistent() {
    if std::env::var_os("KM_EXPORT_MODEL_ACTIVE").is_none() {
        return;
    }
    let mut g = SESSION.lock().unwrap_or_else(|e| e.into_inner());
    g.inconsistent = true;
}

pub(crate) fn record_declined(reason: String) {
    let mut g = SESSION.lock().unwrap_or_else(|e| e.into_inner());
    g.declined_reason = Some(reason);
}

pub(crate) fn record_engine_out(
    meta: frontend_run::Meta,
    worker_model_path: Option<PathBuf>,
    worker_model_payload: Option<Arc<WorkerModelPayload>>,
    unsat_iris: &[String],
) {
    let mut g = SESSION.lock().unwrap_or_else(|e| e.into_inner());
    g.inconsistent = false;
    g.declined_reason = None;
    g.engine_meta = Some(meta);
    g.worker_model_path = worker_model_path;
    g.worker_model_payload =
        worker_model_payload.or_else(|| g.inproc_payload.take().map(Arc::new));
    g.unsat_iris = unsat_iris.to_vec();
}

pub(crate) fn record_symbolic_source_export(meta: frontend_run::Meta, consistent: bool) {
    let mut g = SESSION.lock().unwrap_or_else(|e| e.into_inner());
    if !consistent {
        g.inconsistent = true;
    } else {
        g.inconsistent = false;
        g.declined_reason = None;
        g.engine_meta = Some(meta);
        g.worker_model_payload = g.inproc_payload.take().map(Arc::new);
    }
}

pub(crate) fn record_projected_data_assertions(values: Vec<(String, String, String)>) {
    let mut g = SESSION.lock().unwrap_or_else(|e| e.into_inner());
    g.projected_data_assertions = values;
}

pub(crate) fn append_projected_data_assertions(values: &[(String, String, String)]) {
    if std::env::var_os("KM_EXPORT_MODEL_ACTIVE").is_none() || values.is_empty() {
        return;
    }
    let mut g = SESSION.lock().unwrap_or_else(|e| e.into_inner());
    g.projected_data_assertions.extend_from_slice(values);
    g.projected_data_assertions.sort();
    g.projected_data_assertions.dedup();
}

pub(crate) fn record_abox_quotient_atomic(pairs: Vec<(String, String)>) {
    let mut g = SESSION.lock().unwrap_or_else(|e| e.into_inner());
    g.abox_quotient_atomic = Some(pairs);
    g.abox_quotient_blocks = None;
}

pub(crate) fn record_abox_quotient_blocks(blocks: Vec<(String, Vec<String>)>) {
    let mut g = SESSION.lock().unwrap_or_else(|e| e.into_inner());
    g.abox_quotient_blocks = Some(blocks);
    g.abox_quotient_atomic = None;
}

pub(crate) fn clear_abox_quotient() {
    let mut g = SESSION.lock().unwrap_or_else(|e| e.into_inner());
    g.abox_quotient_atomic = None;
    g.abox_quotient_blocks = None;
}

pub(crate) fn record_positive_abox_quotient_components(comps: Vec<Vec<String>>) {
    let mut g = SESSION.lock().unwrap_or_else(|e| e.into_inner());
    g.positive_abox_quotient_comps = Some(comps);
}

pub(crate) fn clear_positive_abox_quotient() {
    let mut g = SESSION.lock().unwrap_or_else(|e| e.into_inner());
    g.positive_abox_quotient_comps = None;
}

pub(crate) fn record_mirror_spec(specs: Vec<(String, String, Option<String>)>) {
    let mut g = SESSION.lock().unwrap_or_else(|e| e.into_inner());
    g.mirror_specs = Some(specs);
}

fn line<W: Write>(w: &mut W, value: serde_json::Value) -> std::io::Result<()> {
    serde_json::to_writer(&mut *w, &value)?;
    w.write_all(b"\n")
}

fn build_raw_model_from_el(
    m: crate::elcomplete::ElModel,
    rbox: &[Vec<String>],
) -> Result<Option<RawModel>, String> {
    if m.inconsistent {
        return Ok(None);
    }
    let mut edge_set: HashSet<(usize, String, usize)> = m.edges.into_iter().collect();
    crate::engine::close_edges_under_rbox_rows(rbox, m.contexts.len(), &mut edge_set)?;
    let mut edges: Vec<(usize, String, usize)> = edge_set.into_iter().collect();
    edges.sort();
    let witnesses: BTreeMap<String, usize> = m
        .contexts
        .iter()
        .enumerate()
        .map(|(i, c)| (c.clone(), i))
        .collect();
    let witness_exact_by_class = witnesses.keys().map(|k| (k.clone(), true)).collect();
    Ok(Some(RawModel {
        route: "el-canonical",
        contexts: m.contexts,
        labels: m.labels,
        edges,
        blocked: Vec::new(),
        witness_exact: true,
        witness_exact_by_class,
        witnesses,
        extra_witnesses: Vec::new(),
        closure: "none: the edges of each role are its extension (sub-roles lifted, chains and transitivity composed)",
        partial_reason: m.partial_reason,
        extra_values: Vec::new(),
        base_labels: Vec::new(),
        base_edges: Vec::new(),
        base_blocked: Vec::new(),
        abox_elided: false,
    }))
}

fn build_raw_model_from_cb(m: crate::engine::CbExportModel) -> Option<RawModel> {
    if m.inconsistent {
        return None;
    }
    let witnesses: BTreeMap<String, usize> = m
        .contexts
        .iter()
        .enumerate()
        .map(|(i, c)| (c.clone(), i))
        .collect();
    let witness_exact_by_class = witnesses.keys().map(|k| (k.clone(), true)).collect();
    Some(RawModel {
        route: "cb-horn",
        contexts: m.contexts,
        labels: m.labels,
        edges: m.edges,
        blocked: Vec::new(),
        witness_exact: true,
        witness_exact_by_class,
        witnesses,
        extra_witnesses: Vec::new(),
        closure: "none: the edges of each role are closed under the RBox (sub-roles, inverses, symmetry, reflexivity, transitivity, and role chains)",
        partial_reason: m.partial_reason,
        extra_values: Vec::new(),
        base_labels: Vec::new(),
        base_edges: Vec::new(),
        base_blocked: Vec::new(),
        abox_elided: false,
    })
}

fn build_raw_model_from_bridge(
    mut bm: crate::konclude_ht::bridge::BridgeExportModel,
    rbox: &[Vec<String>],
    nominal_abox: &crate::json_io::NominalAboxMeta,
) -> Result<Option<RawModel>, String> {
    if bm.inconsistent {
        return Ok(None);
    }
    if !nominal_abox.same.is_empty() {
        for target_labels in [&mut bm.labels, &mut bm.base_labels] {
            let mut changed = true;
            while changed {
                changed = false;
                for (a, b) in &nominal_abox.same {
                    let na = format!("__nom__{a}");
                    let nb = format!("__nom__{b}");
                    for lbl in target_labels.iter_mut() {
                        let has_a = lbl.contains(&na);
                        let has_b = lbl.contains(&nb);
                        if has_a && !has_b {
                            lbl.push(nb.clone());
                            lbl.sort();
                            changed = true;
                        } else if has_b && !has_a {
                            lbl.push(na.clone());
                            lbl.sort();
                            changed = true;
                        }
                    }
                }
            }
        }
    }
    // An edge whose end is not an element (seen when harvested components
    // are merged; `tests/export_model_edge_bounds.rs`) would make the writer
    // index past the element list. Such a raw model is not a structure at all:
    // decline the export instead of panicking.
    let n = bm.contexts.len();
    #[cfg(debug_assertions)]
    {
        for &(e, b) in &bm.blocked {
            debug_assert!(
                e < n && b < n,
                "bridge export blocked pair ({e}, {b}) out of bounds for labels.len()={n}"
            );
        }
    }
    if bm.labels.len() != n
        || bm.edges.iter().any(|(f, _, t)| *f >= n || *t >= n)
        || bm.blocked.iter().any(|(e, b)| *e >= n || *b >= n)
    {
        return Err(format!(
            "bridge export model has an edge or blocked pair outside its {n} elements (harvested components disagree)"
        ));
    }
    let nb = bm.base_labels.len();
    #[cfg(debug_assertions)]
    {
        for &(e, b) in &bm.base_blocked {
            debug_assert!(
                e < nb && b < nb,
                "bridge export base_blocked pair ({e}, {b}) out of bounds for base_labels.len()={nb}"
            );
        }
    }
    if bm.base_edges.iter().any(|(f, _, t)| *f >= nb || *t >= nb)
        || bm.base_blocked.iter().any(|(e, b)| *e >= nb || *b >= nb)
    {
        return Err(format!(
            "bridge export base model has an edge or blocked pair outside its {nb} elements"
        ));
    }
    let mut edge_set: HashSet<(usize, String, usize)> = bm.edges.into_iter().collect();
    crate::engine::close_edges_under_rbox_rows(rbox, bm.contexts.len(), &mut edge_set)?;
    let mut edges: Vec<(usize, String, usize)> = edge_set.into_iter().collect();
    edges.sort();

    let base_edges = if !bm.base_labels.is_empty() {
        let mut base_edge_set: HashSet<(usize, String, usize)> =
            bm.base_edges.into_iter().collect();
        crate::engine::close_edges_under_rbox_rows(rbox, bm.base_labels.len(), &mut base_edge_set)?;
        let mut v: Vec<(usize, String, usize)> = base_edge_set.into_iter().collect();
        v.sort();
        v
    } else {
        Vec::new()
    };

    let mut witnesses = BTreeMap::new();
    let mut extra_witnesses = Vec::new();
    let mut witness_exact_by_class = BTreeMap::new();
    let mut all_exact = true;
    for (cname, elem_idx, exact) in bm.class_witnesses {
        if let std::collections::btree_map::Entry::Vacant(e) = witnesses.entry(cname.clone()) {
            e.insert(elem_idx);
            witness_exact_by_class.insert(cname, exact);
        } else {
            extra_witnesses.push((cname, elem_idx));
        }
        if !exact {
            all_exact = false;
        }
    }
    let closure = if bm.blocked.is_empty() {
        "none: the edges of each role are closed under the RBox (sub-roles, inverses, symmetry, reflexivity, transitivity, and role chains)"
    } else {
        "unravelling of blocked nodes along blocker edges, closed under the RBox"
    };
    Ok(Some(RawModel {
        route: "ht-bridge",
        contexts: bm.contexts,
        labels: bm.labels,
        edges,
        blocked: bm.blocked,
        witness_exact: all_exact,
        witness_exact_by_class,
        witnesses,
        extra_witnesses,
        closure,
        partial_reason: bm.partial_reason,
        extra_values: Vec::new(),
        base_labels: bm.base_labels,
        base_edges,
        base_blocked: bm.base_blocked,
        abox_elided: false,
    }))
}

const OWL_THING_IRI: &str = "http://www.w3.org/2002/07/owl#Thing";
const OWL_NOTHING_IRI: &str = "http://www.w3.org/2002/07/owl#Nothing";

/// Whether an internal class short name represents builtin `owl:Thing` or
/// `owl:Nothing`, taking `iri_map` into account so user classes with resolved
/// IRI `"owl:Thing"` / `"owl:Nothing"` (from `<owl:Thing>` / `<owl:Nothing>`)
/// are never confused with the OWL builtins.
fn is_builtin_class_short(short: &str, iri_map: &BTreeMap<String, String>) -> bool {
    if matches!(short, "⊤" | "⊥" | OWL_THING_IRI | OWL_NOTHING_IRI) {
        return true;
    }
    match iri_map.get(short).map(String::as_str) {
        Some(full) => full == OWL_THING_IRI || full == OWL_NOTHING_IRI,
        None => matches!(short, "owl:Thing" | "Thing" | "owl:Nothing" | "Nothing"),
    }
}

fn build_raw_model_from_flat_nf1(
    state: super::flat_nf1::FlatNf1ExportState,
    synthetic: crate::frontend::synthetic::SyntheticEntities,
) -> Result<(RawModel, frontend_run::Meta), String> {
    let n_classes = state.names.len();
    let is_bottom = |s: &str| matches!(s, "⊥" | OWL_NOTHING_IRI);
    let is_top = |s: &str| matches!(s, "⊤" | OWL_THING_IRI);
    let top_id = (0..n_classes).find(|&i| is_top(state.names[i].as_ref()));

    let mut seen = vec![0u32; n_classes];
    let mut gen = 0u32;
    let mut stack: Vec<u32> = Vec::new();
    let has_union_rules = !state.union_rules.is_empty();

    let mut close_classes = |seeds: &[u32]| -> (Vec<u32>, bool) {
        gen = gen.wrapping_add(1);
        if gen == 0 {
            seen.fill(0);
            gen = 1;
        }
        let mut reached: Vec<u32> = Vec::new();
        stack.clear();
        for &s in seeds {
            if (s as usize) < n_classes && seen[s as usize] != gen {
                seen[s as usize] = gen;
                reached.push(s);
                stack.push(s);
            }
        }
        if let Some(tid) = top_id {
            if seen[tid] != gen {
                seen[tid] = gen;
                reached.push(tid as u32);
                stack.push(tid as u32);
            }
        }
        let mut chose_disjunct = false;
        loop {
            while let Some(cur) = stack.pop() {
                if let Some(sups) = state.outgoing.get(cur as usize) {
                    for &nxt in sups {
                        if (nxt as usize) < n_classes && seen[nxt as usize] != gen {
                            seen[nxt as usize] = gen;
                            reached.push(nxt);
                            stack.push(nxt);
                        }
                    }
                }
            }
            if !has_union_rules {
                break;
            }
            let mut added_alt = false;
            for (defined, alternatives) in &state.union_rules {
                if (*defined as usize) < n_classes
                    && seen[*defined as usize] == gen
                    && !alternatives
                        .iter()
                        .any(|&alt| (alt as usize) < n_classes && seen[alt as usize] == gen)
                {
                    if let Some(&alt) = alternatives.first() {
                        if (alt as usize) < n_classes && seen[alt as usize] != gen {
                            seen[alt as usize] = gen;
                            reached.push(alt);
                            stack.push(alt);
                            added_alt = true;
                            chose_disjunct = true;
                        }
                    }
                }
            }
            if !added_alt {
                break;
            }
        }
        (reached, !chose_disjunct)
    };

    let need_elem_reached = !state.existentials.is_empty();
    let mut contexts: Vec<String> = Vec::with_capacity(n_classes + 1);
    let mut labels: Vec<Vec<String>> = Vec::with_capacity(n_classes + 1);
    let mut elem_reached: Vec<Vec<u32>> =
        Vec::with_capacity(if need_elem_reached { n_classes + 1 } else { 0 });
    let mut class_to_elem: Vec<Option<usize>> = vec![None; n_classes];
    let mut witnesses: BTreeMap<String, usize> = BTreeMap::new();
    let mut witness_exact_by_class: BTreeMap<String, bool> = BTreeMap::new();
    let mut all_exact = true;

    // Ensure element 0 is `⊤`
    let top_seeds: Vec<u32> = top_id.map(|i| vec![i as u32]).unwrap_or_default();
    let (top_reached, _) = close_classes(&top_seeds);
    contexts.push("⊤".to_string());
    labels.push(
        top_reached
            .iter()
            .map(|&id| state.names[id as usize].to_string())
            .collect(),
    );
    if need_elem_reached {
        elem_reached.push(top_reached);
    }
    if let Some(tid) = top_id {
        class_to_elem[tid] = Some(0);
    }

    for cid in 0..n_classes {
        let cname = state.names[cid].as_ref();
        if is_bottom(cname) || is_top(cname) {
            continue;
        }
        let (reached, is_exact) = close_classes(&[cid as u32]);
        if reached.iter().any(|&id| is_bottom(state.names[id as usize].as_ref())) {
            continue;
        }
        if !is_exact {
            all_exact = false;
        }
        let u = contexts.len();
        contexts.push(cname.to_string());
        labels.push(
            reached
                .iter()
                .map(|&id| state.names[id as usize].to_string())
                .collect(),
        );
        if need_elem_reached {
            elem_reached.push(reached);
        }
        class_to_elem[cid] = Some(u);
        witnesses.insert(cname.to_string(), u);
        if !is_exact {
            witness_exact_by_class.insert(cname.to_string(), false);
        }
    }

    let mut edge_set: HashSet<(usize, String, usize)> = HashSet::new();

    if !state.individuals.is_empty() {
        if state.class_assertions.is_empty() && state.existential_assertions.is_empty() {
            // `classify_reader` with positive separable ABox: 1 universal positive element
            let u_abox = contexts.len();
            contexts.push(format!("__nom__{}", state.individuals[0]));
            let mut lbl: Vec<String> = state
                .names
                .iter()
                .map(|s| s.to_string())
                .filter(|s| !is_bottom(s) && !is_top(s))
                .collect();
            for ind in &state.individuals {
                lbl.push(format!("__nom__{ind}"));
            }
            lbl.sort();
            lbl.dedup();
            labels.push(lbl);
            if need_elem_reached {
                elem_reached.push(Vec::new());
            }
            for r_name in &state.role_names {
                edge_set.insert((u_abox, r_name.to_string(), u_abox));
            }
        } else {
            let mut ind_classes: HashMap<&str, Vec<u32>> = HashMap::new();
            for (ind, cid) in &state.class_assertions {
                ind_classes.entry(ind.as_str()).or_default().push(*cid);
            }
            let mut ind_exists: HashMap<&str, Vec<(&str, u32)>> = HashMap::new();
            for (ind, r_name, fid) in &state.existential_assertions {
                ind_exists
                    .entry(ind.as_str())
                    .or_default()
                    .push((r_name.as_str(), *fid));
            }
            for ind in &state.individuals {
                let seeds = ind_classes.get(ind.as_str()).map(Vec::as_slice).unwrap_or(&[]);
                let (reached, _) = close_classes(seeds);
                let u_ind = contexts.len();
                contexts.push(format!("__nom__{ind}"));
                let mut lbl: Vec<String> = reached
                    .iter()
                    .map(|&id| state.names[id as usize].to_string())
                    .collect();
                lbl.push(format!("__nom__{ind}"));
                lbl.sort();
                lbl.dedup();
                labels.push(lbl);
                if need_elem_reached {
                    elem_reached.push(reached);
                }
                if let Some(exs) = ind_exists.get(ind.as_str()) {
                    for &(r_name, fid) in exs {
                        if let Some(Some(f_elem)) = class_to_elem.get(fid as usize) {
                            edge_set.insert((u_ind, r_name.to_string(), *f_elem));
                        }
                    }
                }
            }
        }
    }

    // Add existential edges for every element whose `reached` contains `sub_id`
    if need_elem_reached {
        let mut by_sub: HashMap<u32, Vec<(&str, u32)>> = HashMap::new();
        for (sub_id, r_name, filler_id) in &state.existentials {
            by_sub
                .entry(*sub_id)
                .or_default()
                .push((r_name.as_str(), *filler_id));
        }
        for (u, reached) in elem_reached.iter().enumerate() {
            for &cid in reached {
                if let Some(exs) = by_sub.get(&cid) {
                    for &(r_name, fid) in exs {
                        if let Some(Some(f_elem)) = class_to_elem.get(fid as usize) {
                            edge_set.insert((u, r_name.to_string(), *f_elem));
                        }
                    }
                }
            }
        }
    }

    crate::engine::close_edges_under_rbox_rows(&state.rbox_rows, contexts.len(), &mut edge_set)?;
    let mut edges: Vec<(usize, String, usize)> = edge_set.into_iter().collect();
    edges.sort();

    let mut iri_map = BTreeMap::new();
    let mut named = Vec::with_capacity(state.names.len());
    for n in &state.names {
        let s = n.to_string();
        if !is_bottom(&s) && !is_top(&s) {
            iri_map.insert(s.clone(), s.clone());
            named.push(s);
        }
    }
    for r in &state.role_names {
        let rs = r.to_string();
        iri_map.insert(rs.clone(), rs);
    }
    for ind in &state.individuals {
        iri_map.insert(ind.clone(), ind.clone());
    }
    let synthetic_classes: Vec<String> = synthetic.classes.iter().cloned().collect();
    let ground_private_classes: Vec<String> = synthetic.ground_private_classes.iter().cloned().collect();
    let synthetic_individuals: Vec<String> = synthetic.individuals.iter().cloned().collect();
    let synthetic_roles: Vec<String> = synthetic.roles.iter().cloned().collect();
    let meta = frontend_run::Meta {
        iri_map,
        named: named.clone(),
        declared: named,
        el_rbox_safe: true,
        rbox: state.rbox_rows,
        synthetic,
        synthetic_classes,
        ground_private_classes,
        synthetic_individuals,
        synthetic_roles,
        ..Default::default()
    };
    let raw = RawModel {
        route: "el-canonical",
        contexts,
        labels,
        edges,
        blocked: Vec::new(),
        witness_exact: all_exact,
        witness_exact_by_class,
        witnesses,
        extra_witnesses: Vec::new(),
        closure: "none: the edges of each role are its extension (sub-roles lifted, chains and transitivity composed)",
        partial_reason: None,
        extra_values: Vec::new(),
        base_labels: Vec::new(),
        base_edges: Vec::new(),
        base_blocked: Vec::new(),
        abox_elided: !state.individuals.is_empty(),
    };
    Ok((raw, meta))
}

fn duplicate_elements_batch(
    raw: &mut RawModel,
    copies: Vec<(usize, String, Vec<String>)>,
) -> Vec<usize> {
    if copies.is_empty() {
        return Vec::new();
    }
    let mut src_to_new: HashMap<usize, Vec<usize>> = HashMap::new();
    let mut base_labels: HashMap<usize, Vec<String>> = HashMap::new();
    let mut out_indices = Vec::with_capacity(copies.len());
    for (src_elem, new_context, extra_labels) in copies {
        let base = base_labels.entry(src_elem).or_insert_with(|| {
            raw.labels[src_elem]
                .iter()
                .filter(|s| !s.starts_with(NOMINAL_PREFIX))
                .cloned()
                .collect()
        });
        let u_new = raw.contexts.len();
        raw.contexts.push(new_context);
        let mut lbl = base.clone();
        lbl.extend(extra_labels);
        lbl.sort();
        lbl.dedup();
        raw.labels.push(lbl);
        src_to_new.entry(src_elem).or_default().push(u_new);
        out_indices.push(u_new);
    }
    let n_edges = raw.edges.len();
    let mut new_edges: Vec<(usize, String, usize)> = Vec::new();
    for i in 0..n_edges {
        let (f, ref r, t) = raw.edges[i];
        if f == t {
            if let Some(news) = src_to_new.get(&f) {
                for &u_new in news {
                    new_edges.push((u_new, r.clone(), u_new));
                }
            }
        } else {
            if let Some(news) = src_to_new.get(&f) {
                for &u_new in news {
                    new_edges.push((u_new, r.clone(), t));
                }
            }
            if let Some(news) = src_to_new.get(&t) {
                for &u_new in news {
                    new_edges.push((f, r.clone(), u_new));
                }
            }
        }
    }
    raw.edges.extend(new_edges);
    let n_blocked = raw.blocked.len();
    for i in 0..n_blocked {
        let (e, b) = raw.blocked[i];
        if let Some(news) = src_to_new.get(&e) {
            for &u_new in news {
                raw.blocked.push((u_new, b));
            }
        }
    }
    out_indices
}

fn apply_post_hooks(
    raw: &mut RawModel,
    meta: &mut frontend_run::Meta,
    unsat_iris: &[String],
    projected_data_assertions: &[(String, String, String)],
    abox_quotient_atomic: Option<&[(String, String)]>,
    abox_quotient_blocks: Option<&[(String, Vec<String>)]>,
    positive_abox_quotient_comps: Option<&[Vec<String>]>,
    mirror_specs: Option<&[(String, String, Option<String>)]>,
) -> Result<(), String> {
    let unsat_set: HashSet<&str> = unsat_iris.iter().map(String::as_str).collect();
    let mut sep_projected_data_assertions: Vec<(String, String, String)> = Vec::new();

    // 1. Separable ABox elided by `omit_separable_abox` in `frontend/mod.rs`
    if let Some(mut sep) = meta.separable_abox_export.take() {
        if !sep.atomic_individual_classes.is_empty()
            || sep.top_identity_separable
            || (sep.positive_separable && !sep.ind_components.is_empty())
            || !sep.existential_assertions.is_empty()
            || !sep.inert_probes.is_empty()
            || !sep.inert_extra_individuals.is_empty()
        {
            raw.abox_elided = true;
        }
        sep_projected_data_assertions = std::mem::take(&mut sep.projected_data_assertions);
        let mut need_rbox_close = false;
        if !sep.atomic_individual_classes.is_empty() {
            let mut label_first_elem: Option<HashMap<String, usize>> = None;
            let mut class_cache: HashMap<String, usize> = HashMap::new();
            let mut touched_elems: Vec<usize> = Vec::new();
            for (ind_short, class_short) in sep.atomic_individual_classes {
                let elem = if let Some(&cached) = class_cache.get(&class_short) {
                    cached
                } else {
                    let found = raw
                        .witnesses
                        .get(&class_short)
                        .copied()
                        .or_else(|| {
                            let idx = label_first_elem.get_or_insert_with(|| {
                                let mut m = HashMap::new();
                                for (u, lbl) in raw.labels.iter().enumerate() {
                                    for c in lbl {
                                        m.entry(c.clone()).or_insert(u);
                                    }
                                }
                                m
                            });
                            idx.get(&class_short).copied()
                        })
                        .unwrap_or(0);
                    class_cache.insert(class_short.clone(), found);
                    found
                };
                raw.labels[elem].push(format!("{NOMINAL_PREFIX}{ind_short}"));
                touched_elems.push(elem);
            }
            touched_elems.sort_unstable();
            touched_elems.dedup();
            for elem in touched_elems {
                raw.labels[elem].sort();
                raw.labels[elem].dedup();
            }
        } else if sep.top_identity_separable {
            let copies: Vec<(usize, String, Vec<String>)> = sep
                .ind_components
                .into_iter()
                .filter(|comp| !comp.is_empty())
                .map(|comp| {
                    let ctx_name = format!("{NOMINAL_PREFIX}{}", comp[0]);
                    let noms = comp.into_iter().map(|i| format!("{NOMINAL_PREFIX}{i}")).collect();
                    (0, ctx_name, noms)
                })
                .collect();
            duplicate_elements_batch(raw, copies);
        } else if sep.positive_separable && !sep.ind_components.is_empty() {
            let sat_classes: Vec<String> = meta
                .named
                .iter()
                .chain(meta.declared.iter())
                .filter(|s| {
                    !is_builtin_class_short(s.as_str(), &meta.iri_map)
                        && !meta
                            .iri_map
                            .get(*s)
                            .is_some_and(|iri| iri.starts_with("_:") || unsat_set.contains(iri.as_str()))
                })
                .cloned()
                .collect::<BTreeSet<_>>()
                .into_iter()
                .collect();
            let start_u = raw.contexts.len();
            for comp in sep.ind_components {
                if comp.is_empty() {
                    continue;
                }
                let mut lbl = sat_classes.clone();
                for ind in &comp {
                    lbl.push(format!("{NOMINAL_PREFIX}{ind}"));
                }
                lbl.sort();
                lbl.dedup();
                raw.contexts.push(format!("{NOMINAL_PREFIX}{}", comp[0]));
                raw.labels.push(lbl);
            }
            let end_u = raw.contexts.len();
            for u1 in start_u..end_u {
                for u2 in start_u..end_u {
                    for r in &sep.object_roles {
                        raw.edges.push((u1, r.clone(), u2));
                    }
                }
            }
            need_rbox_close = true;
        } else if !sep.existential_assertions.is_empty() {
            let mut by_ind: BTreeMap<String, Vec<(String, String)>> = BTreeMap::new();
            for (ind, role, filler) in sep.existential_assertions {
                by_ind.entry(ind).or_default().push((role, filler));
            }
            let mut ordered_assertions = Vec::with_capacity(by_ind.len());
            let mut copies = Vec::with_capacity(by_ind.len());
            for (ind, assertions) in by_ind {
                copies.push((
                    0,
                    format!("{NOMINAL_PREFIX}{ind}"),
                    vec![format!("{NOMINAL_PREFIX}{ind}")],
                ));
                ordered_assertions.push(assertions);
            }
            let new_elems = duplicate_elements_batch(raw, copies);
            let mut label_first_elem: Option<HashMap<String, usize>> = None;
            let mut filler_cache: HashMap<String, usize> = HashMap::new();
            for (u_ind, assertions) in new_elems.into_iter().zip(ordered_assertions) {
                for (role, filler) in assertions {
                    let w = if let Some(&cached) = filler_cache.get(&filler) {
                        cached
                    } else {
                        let found = raw
                            .witnesses
                            .get(&filler)
                            .copied()
                            .or_else(|| {
                                let idx = label_first_elem.get_or_insert_with(|| {
                                    let mut m = HashMap::new();
                                    for (u, lbl) in raw.labels.iter().enumerate() {
                                        for c in lbl {
                                            m.entry(c.clone()).or_insert(u);
                                        }
                                    }
                                    m
                                });
                                idx.get(&filler).copied()
                            })
                            .unwrap_or(0);
                        filler_cache.insert(filler.clone(), found);
                        found
                    };
                    raw.edges.push((u_ind, role, w));
                }
            }
            need_rbox_close = true;
        } else if !sep.inert_probes.is_empty() || !sep.inert_extra_individuals.is_empty() {
            if raw.contexts.is_empty() {
                return Err(
                    "inert-role ABox model export received an empty domain".to_string(),
                );
            }
            let mut ind_names = Vec::with_capacity(
                sep.inert_probes.len() + sep.inert_extra_individuals.len(),
            );
            let mut copies = Vec::with_capacity(
                sep.inert_probes.len() + sep.inert_extra_individuals.len(),
            );
            let mut label_first_elem: Option<HashMap<String, usize>> = None;
            let mut probe_cache: HashMap<String, usize> = HashMap::new();
            for (ind, probe) in sep.inert_probes {
                let w = if let Some(&cached) = probe_cache.get(&probe) {
                    cached
                } else {
                    let found = raw
                        .witnesses
                        .get(&probe)
                        .copied()
                        .or_else(|| {
                            let idx = label_first_elem.get_or_insert_with(|| {
                                let mut m = HashMap::new();
                                for (u, lbl) in raw.labels.iter().enumerate() {
                                    for c in lbl {
                                        m.entry(c.clone()).or_insert(u);
                                    }
                                }
                                m
                            });
                            idx.get(&probe).copied()
                        })
                        .ok_or_else(|| {
                            "inert-role ABox model export missing witness for an internal ABox consistency probe"
                                .to_string()
                        })?;
                    probe_cache.insert(probe.clone(), found);
                    found
                };
                copies.push((
                    w,
                    format!("{NOMINAL_PREFIX}{ind}"),
                    vec![format!("{NOMINAL_PREFIX}{ind}")],
                ));
                ind_names.push(ind);
            }
            for ind in sep.inert_extra_individuals {
                copies.push((
                    0,
                    format!("{NOMINAL_PREFIX}{ind}"),
                    vec![format!("{NOMINAL_PREFIX}{ind}")],
                ));
                ind_names.push(ind);
            }
            let new_elems = duplicate_elements_batch(raw, copies);
            let ind_to_elem: HashMap<String, usize> =
                ind_names.into_iter().zip(new_elems).collect();
            for (role, s, t) in sep.inert_role_assertions {
                if let (Some(&su), Some(&tu)) = (ind_to_elem.get(&s), ind_to_elem.get(&t)) {
                    raw.edges.push((su, role, tu));
                }
            }
            need_rbox_close = true;
        }
        if need_rbox_close {
            let mut edge_set: HashSet<(usize, String, usize)> = raw.edges.drain(..).collect();
            crate::engine::close_edges_under_rbox_rows(
                &meta.rbox,
                raw.contexts.len(),
                &mut edge_set,
            )?;
            raw.edges = edge_set.into_iter().collect();
            raw.edges.sort();
        }
    }

    // 2. `positive_abox_quotient`: expand `<urn:km:positive-abox-quotient>` into
    //    the source `SameIndividual` equivalence classes.
    if let Some(comps) = positive_abox_quotient_comps {
        raw.abox_elided = true;
        if !comps.is_empty() {
            for list in &comps[..] {
                for iri in list {
                    meta.iri_map.entry(iri.clone()).or_insert_with(|| iri.clone());
                }
            }
            let merged_shorts: HashSet<&str> = meta
                .synthetic_individuals
                .iter()
                .map(String::as_str)
                .collect();
            let is_merged_marker = |s: &str| {
                if s == "__km_abox_merged" || s == "__nom____km_abox_merged" {
                    return true;
                }
                let base = s.strip_prefix(NOMINAL_PREFIX).unwrap_or(s);
                if merged_shorts.contains(base)
                    || meta.synthetic.individuals.contains(base)
                    || base == super::positive_abox_quotient::MERGED_IRI
                {
                    return true;
                }
                meta.iri_map.get(base).is_some_and(|full| {
                    meta.synthetic.individuals.contains(full.as_str())
                        || full == super::positive_abox_quotient::MERGED_IRI
                })
            };
            let merged_elem = (0..raw.contexts.len())
                .find(|&u| {
                    is_merged_marker(&raw.contexts[u])
                        || raw.labels[u].iter().any(|c| is_merged_marker(c))
                })
                .unwrap_or(0);
            for u in 0..raw.contexts.len() {
                raw.labels[u].retain(|c| !is_merged_marker(c));
                if is_merged_marker(&raw.contexts[u]) && !comps[0].is_empty() {
                    raw.contexts[u] = format!("{NOMINAL_PREFIX}{}", comps[0][0]);
                }
            }
            for iri in &comps[0] {
                let nom = format!("{NOMINAL_PREFIX}{iri}");
                if !raw.labels[merged_elem].contains(&nom) {
                    raw.labels[merged_elem].push(nom);
                }
            }
            if comps.len() > 1 {
                let mut copy_elems = vec![merged_elem];
                let copies: Vec<(usize, String, Vec<String>)> = comps[1..]
                    .iter()
                    .filter(|comp| !comp.is_empty())
                    .map(|comp| {
                        (
                            merged_elem,
                            format!("{NOMINAL_PREFIX}{}", comp[0]),
                            comp.iter().map(|i| format!("{NOMINAL_PREFIX}{i}")).collect(),
                        )
                    })
                    .collect();
                copy_elems.extend(duplicate_elements_batch(raw, copies));
                let self_roles: Vec<String> = raw
                    .edges
                    .iter()
                    .filter_map(|(f, r, t)| {
                        (*f == merged_elem && *t == merged_elem).then(|| r.clone())
                    })
                    .collect();
                for &u1 in &copy_elems {
                    for &u2 in &copy_elems {
                        if u1 != u2 {
                            for r in &self_roles {
                                raw.edges.push((u1, r.clone(), u2));
                            }
                        }
                    }
                }
                raw.edges.sort();
                raw.edges.dedup();
            }
        }
    }

    // 3. `abox_quotient`: attach atomic-mode individuals or expand block representatives.
    if let Some(pairs) = abox_quotient_atomic {
        raw.abox_elided = true;
        let mut full_to_short: HashMap<String, String> = HashMap::new();
        for (short, full) in &meta.iri_map {
            full_to_short.insert(full.clone(), short.clone());
        }
        let mut label_first_elem: Option<HashMap<String, usize>> = None;
        let mut class_elem_cache: HashMap<String, usize> = HashMap::new();
        let mut touched_elems: Vec<usize> = Vec::new();
        for (ind_iri, class_iri) in pairs {
            let elem = if let Some(&cached) = class_elem_cache.get(class_iri.as_str()) {
                cached
            } else {
                let short_opt = full_to_short.get(class_iri.as_str()).map(String::as_str);
                let found = short_opt
                    .and_then(|s| raw.witnesses.get(s).copied())
                    .or_else(|| raw.witnesses.get(class_iri.as_str()).copied())
                    .or_else(|| {
                        if matches!(class_iri.as_str(), "⊤" | OWL_THING_IRI) {
                            return Some(0);
                        }
                        let idx = label_first_elem.get_or_insert_with(|| {
                            let mut m = HashMap::new();
                            for (u, lbl) in raw.labels.iter().enumerate() {
                                for c in lbl {
                                    m.entry(c.clone()).or_insert(u);
                                }
                            }
                            m
                        });
                        short_opt
                            .and_then(|s| idx.get(s).copied())
                            .or_else(|| idx.get(class_iri.as_str()).copied())
                    })
                    .unwrap_or(0);
                class_elem_cache.insert(class_iri.clone(), found);
                found
            };
            meta.iri_map
                .entry(ind_iri.clone())
                .or_insert_with(|| ind_iri.clone());
            raw.labels[elem].push(format!("{NOMINAL_PREFIX}{ind_iri}"));
            touched_elems.push(elem);
        }
        touched_elems.sort_unstable();
        touched_elems.dedup();
        for elem in touched_elems {
            raw.labels[elem].sort();
            raw.labels[elem].dedup();
        }
    } else if let Some(blocks) = abox_quotient_blocks {
        raw.abox_elided = true;
        let block_map: HashMap<&str, &[String]> = blocks
            .iter()
            .map(|(rep, members)| (rep.as_str(), members.as_slice()))
            .collect();
        for (_, members) in blocks {
            for m in members {
                meta.iri_map.entry(m.clone()).or_insert_with(|| m.clone());
            }
        }
        for u in 0..raw.labels.len() {
            let mut extra: Vec<String> = Vec::new();
            for name in raw.labels[u]
                .iter()
                .chain(std::iter::once(&raw.contexts[u]))
            {
                if let Some(short) = name.strip_prefix(NOMINAL_PREFIX) {
                    let full = meta
                        .iri_map
                        .get(short)
                        .map(String::as_str)
                        .unwrap_or(short);
                    if let Some(members) = block_map.get(full) {
                        for m in *members {
                            extra.push(format!("{NOMINAL_PREFIX}{m}"));
                        }
                    }
                }
            }
            if !extra.is_empty() {
                raw.labels[u].extend(extra);
                raw.labels[u].sort();
                raw.labels[u].dedup();
            }
        }
    } else if !meta.nominal_abox.individuals.is_empty()
        && raw.route != "ht-bridge"
        && !raw
            .labels
            .iter()
            .any(|lbl| lbl.iter().any(|c| c.starts_with(NOMINAL_PREFIX)))
    {
        raw.abox_elided = true;
        let mut ctx_idx: HashMap<String, usize> = HashMap::default();
        for (i, c) in raw.contexts.iter().enumerate() {
            ctx_idx.entry(c.clone()).or_insert(i);
        }
        let mut touched_elems: Vec<usize> = Vec::new();
        let mut new_individual_elems = false;
        for entry in &meta.nominal_abox.individuals {
            if entry.assertion_markers.len() <= 1
                && meta.nominal_abox.role_assertions.is_empty()
                && meta.nominal_abox.different.is_empty()
            {
                let elem = entry
                    .assertion_markers
                    .first()
                    .and_then(|c| {
                        raw.witnesses
                            .get(c.as_str())
                            .copied()
                            .or_else(|| ctx_idx.get(c.as_str()).copied())
                            .or_else(|| {
                                raw.labels
                                    .iter()
                                    .position(|lbl| lbl.binary_search(c).is_ok())
                            })
                    })
                    .unwrap_or(0);
                raw.labels[elem].push(format!("{NOMINAL_PREFIX}{}", entry.individual));
                touched_elems.push(elem);
            } else {
                let mut lbl: Vec<String> = vec![format!("{NOMINAL_PREFIX}{}", entry.individual)];
                // `None`: a self-loop of the witness, which the individual's
                // element repeats on itself (an `r(w, w)` edge comes from
                // `HasSelf` or a reflexive role; `r(x, w)` satisfies neither).
                let mut extra_out: Vec<(String, Option<usize>)> = Vec::new();
                for c in &entry.assertion_markers {
                    lbl.push(c.clone());
                    if let Some(w_elem) = raw
                        .witnesses
                        .get(c.as_str())
                        .copied()
                        .or_else(|| ctx_idx.get(c.as_str()).copied())
                    {
                        for wc in &raw.labels[w_elem] {
                            if !wc.starts_with(NOMINAL_PREFIX) {
                                lbl.push(wc.clone());
                            }
                        }
                        for (u, r, v) in &raw.edges {
                            if *u == w_elem {
                                extra_out.push((r.clone(), (*v != w_elem).then_some(*v)));
                            }
                        }
                    }
                }
                lbl.sort();
                lbl.dedup();
                let u_new = raw.contexts.len();
                raw.contexts
                    .push(format!("{NOMINAL_PREFIX}{}", entry.individual));
                raw.labels.push(lbl);
                for (r, v) in extra_out {
                    raw.edges.push((u_new, r, v.unwrap_or(u_new)));
                }
                new_individual_elems = true;
            }
        }
        if new_individual_elems {
            // The new elements need the RBox closure every other element has
            // (reflexive roles, inverses, chains).
            let mut edge_set: HashSet<(usize, String, usize)> = raw.edges.drain(..).collect();
            crate::engine::close_edges_under_rbox_rows(&meta.rbox, raw.contexts.len(), &mut edge_set)?;
            raw.edges = edge_set.into_iter().collect();
            raw.edges.sort();
        }
        touched_elems.sort_unstable();
        touched_elems.dedup();
        for elem in touched_elems {
            raw.labels[elem].sort();
            raw.labels[elem].dedup();
        }
    }

    // 4. `data_abox_projection` / `value_projection`: attach projected data-property assertions.
    if !projected_data_assertions.is_empty() || !sep_projected_data_assertions.is_empty() {
        let mut all_projected: Vec<(String, String, String)> = projected_data_assertions.to_vec();
        if !sep_projected_data_assertions.is_empty() {
            all_projected.extend(sep_projected_data_assertions);
            all_projected.sort();
            all_projected.dedup();
        }
        let mut present_owners: HashSet<String> = HashSet::new();
        for u in 0..raw.contexts.len() {
            for name in raw.labels[u].iter().chain(std::iter::once(&raw.contexts[u])) {
                if let Some(short) = name.strip_prefix(NOMINAL_PREFIX) {
                    let full = meta
                        .iri_map
                        .get(short)
                        .cloned()
                        .unwrap_or_else(|| short.to_string());
                    present_owners.insert(full);
                    present_owners.insert(short.to_string());
                }
            }
        }
        let mut missing_owners: Vec<String> = Vec::new();
        for (owner_iri, prop_iri, _) in &all_projected {
            meta.iri_map
                .entry(owner_iri.clone())
                .or_insert_with(|| owner_iri.clone());
            meta.iri_map
                .entry(prop_iri.clone())
                .or_insert_with(|| prop_iri.clone());
            if !present_owners.contains(owner_iri.as_str()) {
                present_owners.insert(owner_iri.clone());
                missing_owners.push(owner_iri.clone());
            }
        }
        if !missing_owners.is_empty() {
            let top_elem = raw
                .witnesses
                .get("⊤")
                .or_else(|| {
                    is_builtin_class_short("owl:Thing", &meta.iri_map)
                        .then(|| raw.witnesses.get("owl:Thing"))
                        .flatten()
                })
                .or_else(|| {
                    is_builtin_class_short("Thing", &meta.iri_map)
                        .then(|| raw.witnesses.get("Thing"))
                        .flatten()
                })
                .copied()
                .or_else(|| {
                    raw.contexts.iter().position(|c| {
                        c == "⊤"
                            || (matches!(c.as_str(), "owl:Thing" | "Thing")
                                && is_builtin_class_short(c, &meta.iri_map))
                    })
                });
            let top_labels: Vec<String> = top_elem
                .and_then(|u| raw.labels.get(u))
                .map(|lbl| {
                    lbl.iter()
                        .filter(|s| !s.starts_with(NOMINAL_PREFIX))
                        .cloned()
                        .collect()
                })
                .unwrap_or_default();
            let mut one_refl: HashSet<(usize, String, usize)> = HashSet::default();
            let _ = crate::engine::close_edges_under_rbox_rows(&meta.rbox, 1, &mut one_refl);
            let mut refl_roles: Vec<String> = one_refl.into_iter().map(|(_, r, _)| r).collect();
            refl_roles.sort();
            refl_roles.dedup();
            let has_base = !raw.base_labels.is_empty();
            for ind in missing_owners {
                let nom_tok = format!("{NOMINAL_PREFIX}{ind}");
                let mut lbl = top_labels.clone();
                lbl.push(nom_tok.clone());
                lbl.sort();
                lbl.dedup();
                let u_new = raw.contexts.len();
                raw.contexts.push(nom_tok);
                raw.labels.push(lbl.clone());
                for r in &refl_roles {
                    raw.edges.push((u_new, r.clone(), u_new));
                }
                if has_base {
                    let b_new = raw.base_labels.len();
                    raw.base_labels.push(lbl);
                    for r in &refl_roles {
                        raw.base_edges.push((b_new, r.clone(), b_new));
                    }
                }
            }
        }
        raw.extra_values.extend(all_projected);
    }

    // 5. `mirror`: reconstruct private negative-existential definitions `N_F ≡ ¬∃R.F`.
    if let Some(specs) = mirror_specs {
        let synthetic_class_shorts: HashSet<&str> =
            meta.synthetic_classes.iter().map(String::as_str).collect();
        let is_proxy = |s: &str| {
            synthetic_class_shorts.contains(s)
                || meta.synthetic.classes.contains(s)
                || meta
                    .iri_map
                    .get(s)
                    .is_some_and(|u| meta.synthetic.classes.contains(u.as_str()))
        };
        meta.named.retain(|s| !is_proxy(s));
        meta.declared.retain(|s| !is_proxy(s));
        raw.witnesses.retain(|k, _| !is_proxy(k));
        raw.witness_exact_by_class.retain(|k, _| !is_proxy(k));
        for lbl in &mut raw.labels {
            lbl.retain(|c| !is_proxy(c));
        }

        let u_iso = raw.contexts.len();
        raw.contexts.push("__mirror_isolated".to_string());
        raw.labels.push(Vec::new());

        let n_elems = raw.contexts.len();
        let blocked_map: HashMap<usize, usize> = raw.blocked.iter().copied().collect();
        let resolve_b = |start: usize| -> usize {
            let mut cur = start;
            let mut hops = 0;
            while let Some(&nxt) = blocked_map.get(&cur) {
                if nxt == cur || hops > n_elems {
                    break;
                }
                cur = nxt;
                hops += 1;
            }
            cur
        };

        let mut full_to_short: HashMap<String, String> = HashMap::new();
        for (short, full) in &meta.iri_map {
            full_to_short.insert(full.clone(), short.clone());
        }
        let mut out_by_role: HashMap<String, Vec<Vec<usize>>> = HashMap::new();
        for (f, r, t) in &raw.edges {
            let full_r = meta.iri_map.get(r).cloned().unwrap_or_else(|| r.clone());
            out_by_role
                .entry(full_r)
                .or_insert_with(|| vec![Vec::new(); n_elems])[*f]
                .push(*t);
        }
        let label_sets: Vec<HashSet<String>> = raw
            .labels
            .iter()
            .map(|lbl| {
                lbl.iter()
                    .map(|c| meta.iri_map.get(c).cloned().unwrap_or_else(|| c.clone()))
                    .collect()
            })
            .collect();

        let exact_iso = specs.len() == 1;
        let mut spec_shorts: Vec<String> = Vec::with_capacity(specs.len());
        for (neg_iri, role_iri, filler_opt) in specs {
            let neg_short = full_to_short
                .get(neg_iri)
                .cloned()
                .unwrap_or_else(|| neg_iri.clone());
            meta.iri_map
                .entry(neg_short.clone())
                .or_insert_with(|| neg_iri.clone());
            if !meta.named.contains(&neg_short) {
                meta.named.push(neg_short.clone());
            }
            if !meta.declared.contains(&neg_short) {
                meta.declared.push(neg_short.clone());
            }
            for u in 0..n_elems {
                let eff = resolve_b(u);
                let has_rf = match filler_opt {
                    None => false,
                    Some(f_iri) => {
                        let is_thing = f_iri == OWL_THING_IRI;
                        let check_src = |src: usize| -> bool {
                            out_by_role
                                .get(role_iri)
                                .and_then(|v| v.get(src))
                                .is_some_and(|succs| {
                                    succs.iter().any(|&dst| {
                                        is_thing || label_sets[dst].contains(f_iri)
                                    })
                                })
                        };
                        check_src(u) || (eff != u && check_src(eff))
                    }
                };
                if !has_rf {
                    raw.labels[u].push(neg_short.clone());
                }
            }
            raw.witnesses.insert(neg_short.clone(), u_iso);
            raw.witness_exact_by_class
                .insert(neg_short.clone(), exact_iso);
            spec_shorts.push(neg_short);
        }
        for lbl in &mut raw.labels {
            lbl.sort();
            lbl.dedup();
        }
        raw.witness_exact = false;
        for (k, v) in &mut raw.witness_exact_by_class {
            if !spec_shorts.iter().any(|neg_short| neg_short == k) {
                *v = false;
            }
        }
    }
    Ok(())
}

pub(crate) fn resolve_session_model(
    consume: bool,
) -> Result<Option<(RawModel, frontend_run::Meta)>, String> {
    if consume {
        std::env::remove_var("KM_EXPORT_MODEL_ACTIVE");
        std::env::remove_var("KM_EXPORT_MODEL_BUDGET_S");
        std::env::remove_var("KM_EXPORT_ABOX_ONLY");
    }
    let mut session = {
        let mut g = SESSION.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(cached) = g.resolved_model.take() {
            if !consume {
                g.resolved_model = Some(cached.clone());
            } else {
                *g = ExportSession::default();
            }
            return cached;
        }
        std::mem::take(&mut *g)
    };

    let resolved: Result<Option<(RawModel, frontend_run::Meta)>, String> = if session.inconsistent {
        Ok(None)
    } else if let Some(reason) = session.declined_reason.take() {
        Err(reason)
    } else if let Some(flat_state) = session.flat_nf1_state.take() {
        let flat_synth = std::mem::take(&mut session.flat_nf1_synthetic);
        build_raw_model_from_flat_nf1(flat_state, flat_synth).map(Some)
    } else if let Some(meta) = session.engine_meta.take() {
        let dropped: u64 = meta.dropped_source_axioms.values().sum();
        if dropped > 0 || meta.uncarried_data_assertions > 0 {
            Err("source ontology has dropped or uncarried axioms".to_string())
        } else if meta.abox_inconsistent {
            Ok(None)
        } else {
            let payload_opt: Option<WorkerModelPayload> =
                if let Some(p) = session.worker_model_payload.take() {
                    Some((*p).clone())
                } else if let Some(path) = session.worker_model_path.take() {
                    std::fs::File::open(&path)
                        .ok()
                        .and_then(|f| serde_json::from_reader(std::io::BufReader::new(f)).ok())
                } else {
                    session.inproc_payload.take()
                };
            match payload_opt {
                Some(WorkerModelPayload::El(res)) => res.and_then(|m| {
                    build_raw_model_from_el(m, &meta.rbox).map(|opt| opt.map(|raw| (raw, meta)))
                }),
                Some(WorkerModelPayload::Cb(res)) => {
                    res.map(|m| build_raw_model_from_cb(m).map(|raw| (raw, meta)))
                }
                Some(WorkerModelPayload::Bridge(res)) => res.and_then(|bm| {
                    build_raw_model_from_bridge(bm, &meta.rbox, &meta.nominal_abox)
                        .map(|opt| opt.map(|raw| (raw, meta)))
                }),
                Some(WorkerModelPayload::Declined(reason)) => Err(reason),
                None => Err("answering route did not record a model payload".to_string()),
            }
        }
    } else {
        Err("answering route did not record a model payload".to_string())
    };

    let resolved = match resolved {
        Ok(Some((mut raw, mut meta))) => apply_post_hooks(
            &mut raw,
            &mut meta,
            &session.unsat_iris,
            &session.projected_data_assertions,
            session.abox_quotient_atomic.as_deref(),
            session.abox_quotient_blocks.as_deref(),
            session.positive_abox_quotient_comps.as_deref(),
            session.mirror_specs.as_deref(),
        )
        .map(|()| Some((raw, meta))),
        other => other,
    };

    if !consume {
        let mut g = SESSION.lock().unwrap_or_else(|e| e.into_inner());
        g.resolved_model = Some(resolved.clone());
    }
    resolved
}

/// Finish the model export session captured during `km classify` and write it
/// to `out`. Never re-parses or re-classifies the ontology when the answering
/// route recorded its state.
pub fn finish_and_write(
    _cfg: &Config,
    ont: &Path,
    out: &Path,
) -> Result<String, OrchestrateError> {
    refuse_unchecked_model_publication()?;
    let search_budget = export_search_budget();
    let answer = ANSWER.lock().unwrap_or_else(|e| e.into_inner()).take();
    let resolved = resolve_session_model(true);
    let (bytes, status) = match resolved {
        Ok(Some((raw, meta))) => {
            let data_roles = meta.data_roles.clone();
            publish_checked(ont, &raw, &meta, &data_roles, search_budget)
        }
        Ok(None) => {
            let mut buf = Vec::new();
            line(
                &mut buf,
                serde_json::json!({"kind": "model", "format": "km-model-v1", "status": "inconsistent"}),
            )?;
            (buf, Ok("model export: the ontology is inconsistent, no model".to_string()))
        }
        Err(reason) => {
            // The answering route has no structure to offer. Which route
            // answers can depend on a race (the in-process CB engine or the
            // HT-first probe), so fall back to the finite-model search the
            // other routes use when their structure fails the check, with the
            // separations of the published answer. Only a model that passes
            // the check is published.
            match declined_fallback(ont, &reason, answer.as_ref(), search_budget) {
                Ok(published) => published,
                Err(why_not) => {
                    let reason = match why_not {
                        Some(w) => format!("{reason}; {w}"),
                        None => reason,
                    };
                    let mut buf = Vec::new();
                    line(
                        &mut buf,
                        serde_json::json!({"kind": "model", "format": "km-model-v1", "status": "declined", "reason": reason}),
                    )?;
                    (buf, Ok(format!("model export declined: {reason}")))
                }
            }
        }
    };
    let mut w = std::io::BufWriter::with_capacity(1 << 20, std::fs::File::create(out)?);
    w.write_all(&bytes)?;
    w.flush()?;
    status.map_err(OrchestrateError::OutOfFragment)
}

/// The structure `abox_rows::from_exported_model` reads from `raw`, as a
/// structure of its own: on `ht-bridge` the consistency completion
/// (`base_labels`, `base_edges`, `base_blocked`) when there is one, else the
/// primary structure. The two differ: the primary one is pruned to what the
/// witnesses reach, which is nothing when realization asks for the ABox only,
/// and it is the primary one that `write_model` renders. So the model check
/// of `raw` says nothing about the completion the consumer reads; the check
/// of this view does, and the consumer is given the view.
fn bound_view(raw: RawModel) -> RawModel {
    if raw.route != "ht-bridge" || raw.base_labels.is_empty() {
        return raw;
    }
    let contexts = raw
        .base_labels
        .iter()
        .map(|label| {
            label
                .iter()
                .find(|c| c.starts_with(NOMINAL_PREFIX))
                .or_else(|| label.first())
                .cloned()
                .unwrap_or_default()
        })
        .collect();
    RawModel {
        route: raw.route,
        contexts,
        labels: raw.base_labels,
        edges: raw.base_edges,
        blocked: raw.base_blocked,
        witness_exact: true,
        witness_exact_by_class: BTreeMap::new(),
        witnesses: BTreeMap::new(),
        extra_witnesses: Vec::new(),
        closure: raw.closure,
        partial_reason: raw.partial_reason,
        extra_values: raw.extra_values,
        base_labels: Vec::new(),
        base_edges: Vec::new(),
        base_blocked: Vec::new(),
        abox_elided: raw.abox_elided,
    }
}

/// `source` without its `DataPropertyAssertion` axioms, or `None` when it has
/// none. A character scan: string literals (with `\` escapes) and `<...>`
/// IRIs are skipped, so a parenthesis inside them does not end an axiom.
///
/// Used by [`verified_bound`]: when the remaining text has no data construct
/// at all (the model check refuses every other one), the data properties
/// occur in assertions only, and then every model of the remaining axioms
/// extends to a model of the source (interpret each data property by its
/// asserted pairs). So for a consistent source, an object property assertion
/// or an (in)equality of individuals follows from the source iff it follows
/// from the remaining axioms, and a model of those is a countermodel for the
/// source too.
fn without_data_assertions(source: &str) -> Option<String> {
    const HEAD: &str = "DataPropertyAssertion(";
    let bytes = source.as_bytes();
    let mut out = String::with_capacity(source.len());
    let (mut i, mut copied, mut removed) = (0usize, 0usize, false);
    while i < bytes.len() {
        match bytes[i] {
            b'"' => {
                i += 1;
                while i < bytes.len() && bytes[i] != b'"' {
                    i += if bytes[i] == b'\\' { 2 } else { 1 };
                }
                i += 1;
            }
            b'<' => {
                while i < bytes.len() && bytes[i] != b'>' {
                    i += 1;
                }
                i += 1;
            }
            b'D' if source[i..].starts_with(HEAD)
                && (i == 0 || !(bytes[i - 1].is_ascii_alphanumeric() || bytes[i - 1] == b'_' || bytes[i - 1] == b':')) =>
            {
                let start = i;
                let mut depth = 0usize;
                loop {
                    if i >= bytes.len() {
                        return None;
                    }
                    match bytes[i] {
                        b'"' => {
                            i += 1;
                            while i < bytes.len() && bytes[i] != b'"' {
                                i += if bytes[i] == b'\\' { 2 } else { 1 };
                            }
                        }
                        b'<' => {
                            while i < bytes.len() && bytes[i] != b'>' {
                                i += 1;
                            }
                        }
                        b'(' => depth += 1,
                        b')' => {
                            depth -= 1;
                            if depth == 0 {
                                break;
                            }
                        }
                        _ => {}
                    }
                    i += 1;
                }
                i += 1;
                out.push_str(source.get(copied..start)?);
                copied = i.min(bytes.len());
                removed = true;
            }
            _ => i += 1,
        }
    }
    if !removed {
        return None;
    }
    out.push_str(source.get(copied..)?);
    Some(out)
}

/// The structure `km classify --values` / `--different` may read as the model
/// `M_0` of its negative bounds (`abox_rows::from_exported_model`), with a
/// word for `KM_TIMING` saying why.
///
/// Those bounds conclude "not entailed" from `M_0` (an edge that `M_0` lacks,
/// two individuals `M_0` keeps apart or merges), which is sound only when
/// `M_0` is a model of the source. So a structure is handed on only when the
/// model check has accepted exactly what is handed on ([`bound_view`]):
///
/// * `model`: the check accepts the structure.
/// * `folded_model`: the structure has blocked elements, which stand for an
///   infinite unravelling the check cannot read; the finite structure with
///   every blocked element identified with its blocker (`fold_blocked`) passes
///   the check and is handed on in its place.
/// * `not_model`, `folded_not_model`, `unchecked` (data restrictions, the
///   universal role, anonymous individuals, other axioms the check does not
///   read): `None`, and the caller decides every row with the exact probes.
/// * `elided`: the ABox is not in the structure; the caller rebuilds the
///   named part from the source and does not read this structure as a model.
///
/// Data: the check reads no data values. When data properties occur in
/// `DataPropertyAssertion` axioms only, the object part of the structure is
/// checked against the source without those assertions
/// ([`without_data_assertions`] has the argument); any other data axiom
/// leaves the structure `unchecked`.
///
/// Until 2.1.3 the primary structure was checked while the consistency
/// completion was read, and only a structure proved not to be a model was
/// withheld: one the check could not decide (blocked elements, any data
/// value) was read as a model. `KM_REALIZE_UNCHECKED_BOUND` restores that for
/// comparisons (`unchecked_trusted`, `old_model`).
pub(crate) fn verified_bound(
    raw: RawModel,
    meta: &frontend_run::Meta,
    source: &str,
) -> (Option<RawModel>, &'static str) {
    use super::model_check::Verdict;
    if raw.abox_elided {
        return (Some(raw), "elided");
    }
    let timing = std::env::var_os("KM_TIMING").is_some();
    let render = |raw: &RawModel, values: bool| -> Result<String, String> {
        let mut buf = Vec::new();
        write_model(&mut buf, raw, meta, &meta.data_roles)
            .map_err(|e| format!("the structure cannot be rendered: {e}"))?;
        let text = String::from_utf8_lossy(&buf).into_owned();
        if values {
            return Ok(text);
        }
        Ok(text
            .lines()
            .filter(|l| !l.starts_with("{\"kind\":\"value\"") && !l.contains("\"kind\":\"value\""))
            .fold(String::with_capacity(text.len()), |mut acc, l| {
                acc.push_str(l);
                acc.push('\n');
                acc
            }))
    };
    if std::env::var_os("KM_REALIZE_UNCHECKED_BOUND").is_some() {
        let verdict = match render(&raw, true) {
            Ok(text) => super::model_check::check_export(source, &text),
            Err(e) => Verdict::Unchecked(e),
        };
        return match verdict {
            Verdict::NotModel(why) => {
                if timing {
                    eprintln!("KM_TIMING realize: exported structure is not a model ({why}); exact probes");
                }
                (None, "old_not_model")
            }
            Verdict::Model => (Some(raw), "old_model"),
            Verdict::Unchecked(reason) => {
                if timing {
                    eprintln!("KM_TIMING realize: exported structure cannot be checked ({reason})");
                }
                (Some(raw), "unchecked_trusted")
            }
        };
    }
    let reduct = without_data_assertions(source);
    let check = |raw: &RawModel| -> Verdict {
        let first = match render(raw, true) {
            Ok(text) => super::model_check::check_export(source, &text),
            Err(e) => Verdict::Unchecked(e),
        };
        if let (Verdict::Unchecked(_), Some(reduct)) = (&first, &reduct) {
            return match render(raw, false) {
                Ok(text) => super::model_check::check_export(reduct, &text),
                Err(e) => Verdict::Unchecked(e),
            };
        }
        first
    };
    let view = bound_view(raw);
    // Diagnostics: the structure the consumer would read, as an export.
    if let Some(path) = std::env::var_os("KM_REALIZE_DUMP_BOUND") {
        if let Ok(mut text) = render(&view, true) {
            // And as it is, with internal names (data cells, sorts, definers).
            for (i, label) in view.labels.iter().enumerate() {
                text.push_str(&serde_json::json!({"kind": "raw_element", "index": i, "labels": label}).to_string());
                text.push('\n');
            }
            for (f, r, t) in &view.edges {
                text.push_str(&serde_json::json!({"kind": "raw_edge", "from": f, "role": r, "to": t}).to_string());
                text.push('\n');
            }
            for (e, b) in &view.blocked {
                text.push_str(&serde_json::json!({"kind": "raw_blocked", "element": e, "blocker": b}).to_string());
                text.push('\n');
            }
            let _ = std::fs::write(path, text);
        }
    }
    // An individual on a data cell: no interpretation (the check would skip
    // the cell and, when no checked axiom names the individual, accept).
    if view.labels.iter().any(|label| {
        label.iter().any(|c| c.starts_with(NOMINAL_PREFIX))
            && label.iter().any(|c| c.starts_with("__dt__") || c == crate::frontend::sorts::DATA_SORT)
    }) {
        if timing {
            eprintln!("KM_TIMING realize: exported structure is not a model (an individual on a data value); exact probes");
        }
        return (None, "not_model");
    }
    match check(&view) {
        Verdict::Model => (Some(view), "model"),
        Verdict::NotModel(why) => {
            if timing {
                eprintln!("KM_TIMING realize: exported structure is not a model ({why}); exact probes");
            }
            (None, "not_model")
        }
        Verdict::Unchecked(reason) => {
            if timing {
                eprintln!("KM_TIMING realize: exported structure cannot be checked ({reason})");
            }
            if view.blocked.is_empty() {
                return (None, "unchecked");
            }
            match fold_blocked(&view, &meta.rbox) {
                Ok(folded) => match check(&folded) {
                    Verdict::Model => (Some(folded), "folded_model"),
                    Verdict::NotModel(why) => {
                        if timing {
                            eprintln!("KM_TIMING realize: folded structure is not a model ({why}); exact probes");
                        }
                        (None, "folded_not_model")
                    }
                    Verdict::Unchecked(reason) => {
                        if timing {
                            eprintln!("KM_TIMING realize: folded structure cannot be checked ({reason})");
                        }
                        (None, "unchecked")
                    }
                },
                Err(reason) => {
                    if timing {
                        eprintln!("KM_TIMING realize: the structure cannot be folded ({reason})");
                    }
                    (None, "unchecked")
                }
            }
        }
    }
}

/// Seconds the finite model search may take when an export fails its check
/// (`--export-model-budget`, else 5 s). Read before the session clears it.
fn export_search_budget() -> f64 {
    std::env::var("KM_EXPORT_MODEL_BUDGET_S")
        .ok()
        .and_then(|s| s.parse::<f64>().ok())
        .filter(|s| s.is_finite() && *s > 0.0)
        .unwrap_or(5.0)
        .min(60.0)
}

/// The functional-syntax text of the input (converted when it is OWL/XML,
/// RDF/XML or Turtle), which the model check reads.
fn source_text(ont: &Path) -> Result<String, String> {
    let prepared = super::input::prepare(ont).map_err(|e| e.to_string())?;
    std::fs::read_to_string(prepared.path()).map_err(|e| e.to_string())
}

/// Add fields to the header (first line) of a rendered export.
fn amend_header(bytes: &[u8], fields: &[(&str, serde_json::Value)]) -> Vec<u8> {
    let text = String::from_utf8_lossy(bytes);
    let (head, rest) = text.split_once('\n').unwrap_or((&text, ""));
    let Ok(serde_json::Value::Object(mut obj)) = serde_json::from_str::<serde_json::Value>(head) else {
        return bytes.to_vec();
    };
    for (k, v) in fields {
        obj.insert((*k).to_string(), v.clone());
    }
    let mut out = serde_json::to_vec(&serde_json::Value::Object(obj)).unwrap_or_default();
    out.push(b'\n');
    out.extend_from_slice(rest.as_bytes());
    out
}

/// A refusal: a `declined` header and the message for a nonzero exit.
fn refusal(message: String) -> (Vec<u8>, Result<String, String>) {
    let mut buf = Vec::new();
    let _ = line(
        &mut buf,
        serde_json::json!({"kind": "model", "format": "km-model-v1", "status": "declined", "reason": message}),
    );
    (buf, Err(format!("model export refused: {message}")))
}

/// A structure KM has but cannot verify: nothing of it is written. The file
/// holds a `declined` header with the reason and `"checked": false`; the
/// caller reports it and exits 0, as for a route without a structure.
fn unverified(route: &str, reason: &str) -> (Vec<u8>, Result<String, String>) {
    let message = format!(
        "the {route} structure cannot be verified against the source ({reason}); only a verified model is written"
    );
    let mut buf = Vec::new();
    let _ = line(
        &mut buf,
        serde_json::json!({"kind": "model", "format": "km-model-v1", "status": "declined",
            "reason": message, "checked": false, "check_note": reason}),
    );
    (buf, Ok(format!("model export declined: {message}")))
}

/// The finite structure a blocked export stands for when every blocked
/// element is identified with its blocker: the edges of a blocked element
/// move to its blocker, the element goes, and the edges are closed under the
/// RBox again. The unravelling the tableau argues with is infinite and is not
/// checked; this structure is finite, and it is published only when the model
/// check accepts it (`publish_checked`). `Err`: no such structure (a blocker
/// that is not an element, a blocked element that interprets an individual).
fn fold_blocked(raw: &RawModel, rbox: &[Vec<String>]) -> Result<RawModel, String> {
    let n = raw.contexts.len();
    if raw.labels.len() != n
        || raw.blocked.iter().any(|(e, b)| *e >= n || *b >= n)
        || raw.edges.iter().any(|(f, _, t)| *f >= n || *t >= n)
        || raw.witnesses.values().any(|e| *e >= n)
        || raw.extra_witnesses.iter().any(|(_, e)| *e >= n)
    {
        return Err(format!("a reference outside the {n} elements"));
    }
    let mut blocker: HashMap<usize, usize> = HashMap::new();
    for &(e, b) in &raw.blocked {
        if e == b {
            return Err(format!("element e{e} is blocked by a node that is not an element"));
        }
        if blocker.insert(e, b).is_some_and(|other| other != b) {
            return Err(format!("element e{e} has two blockers"));
        }
    }
    let mut target: Vec<usize> = (0..n).collect();
    for &e in blocker.keys() {
        let (mut cur, mut hops) = (e, 0usize);
        while let Some(&b) = blocker.get(&cur) {
            cur = b;
            hops += 1;
            if hops > n {
                return Err(format!("the blockers of e{e} form a cycle"));
            }
        }
        target[e] = cur;
        if raw.labels[e]
            .iter()
            .chain(std::iter::once(&raw.contexts[e]))
            .any(|c| c.starts_with(NOMINAL_PREFIX))
        {
            return Err(format!("the blocked element e{e} interprets an individual"));
        }
    }
    let mut new_index = vec![usize::MAX; n];
    let mut kept = 0usize;
    for i in 0..n {
        if target[i] == i {
            new_index[i] = kept;
            kept += 1;
        }
    }
    let map = |i: usize| new_index[target[i]];
    let mut edge_set: HashSet<(usize, String, usize)> =
        raw.edges.iter().map(|(f, r, t)| (map(*f), r.clone(), map(*t))).collect();
    crate::engine::close_edges_under_rbox_rows(rbox, kept, &mut edge_set)?;
    let mut edges: Vec<(usize, String, usize)> = edge_set.into_iter().collect();
    edges.sort();
    // A witness that moves to a blocker with other classes is no longer exact.
    let same_label = |e: usize| {
        let (a, b): (BTreeSet<&String>, BTreeSet<&String>) =
            (raw.labels[e].iter().collect(), raw.labels[target[e]].iter().collect());
        a == b
    };
    let mut witness_exact_by_class = raw.witness_exact_by_class.clone();
    let mut witness_exact = raw.witness_exact;
    let mut witnesses = BTreeMap::new();
    for (class, &e) in &raw.witnesses {
        if !same_label(e) {
            witness_exact_by_class.insert(class.clone(), false);
            witness_exact = false;
        }
        witnesses.insert(class.clone(), map(e));
    }
    let mut extra_witnesses: Vec<(String, usize)> = Vec::new();
    for (class, e) in &raw.extra_witnesses {
        let moved = (class.clone(), map(*e));
        if witnesses.get(class) != Some(&moved.1) && !extra_witnesses.contains(&moved) {
            extra_witnesses.push(moved);
        }
    }
    Ok(RawModel {
        route: raw.route,
        contexts: (0..n).filter(|&i| target[i] == i).map(|i| raw.contexts[i].clone()).collect(),
        labels: (0..n).filter(|&i| target[i] == i).map(|i| raw.labels[i].clone()).collect(),
        edges,
        blocked: Vec::new(),
        witness_exact,
        witness_exact_by_class,
        witnesses,
        extra_witnesses,
        closure: "none: the edges of each role are closed under the RBox (sub-roles, inverses, symmetry, reflexivity, transitivity, and role chains); blocked elements are identified with their blockers",
        partial_reason: raw.partial_reason.clone(),
        extra_values: raw.extra_values.clone(),
        // The base model has its own element numbers; the folded export
        // carries no auxiliary model.
        base_labels: Vec::new(),
        base_edges: Vec::new(),
        base_blocked: Vec::new(),
        abox_elided: raw.abox_elided,
    })
}

/// Check a structure against the source before it is published
/// (`model_check`), and write nothing that the check has not accepted.
///
/// * A model is published with `"checked": true`.
/// * A structure with blocked elements stands for an infinite unravelling,
///   which the check cannot read. Its finite folding (`fold_blocked`) is
///   checked instead and, when it is a model, published in its place with
///   `"blocked": 0` and `"folded"`: the number of elements identified.
/// * A structure that fails the check (as written, or folded) is replaced by
///   a finite model found by search (`finite_cover::search_model`) with the
///   same class separations, itself checked; when there is none, the export
///   is refused: the file holds a `declined` header and the caller exits
///   nonzero. For a structure with blocked elements the same header is a
///   decline (exit 0): the infinite model it stands for was not shown wrong.
/// * A structure the check cannot decide (data values, keys, rules, the
///   universal role, anonymous individuals, axioms the parser drops) is not
///   written either: `declined`, with the reason (`unverified`).
///
/// So a file with `"status": "ok"` or `"partial"` always has
/// `"checked": true`. Until 2.1.3 the second and the fourth case were written
/// as they were with `"checked": false`, and non-models were among them
/// (`tests/export_model_is_a_model.rs`).
fn publish_checked(
    ont: &Path,
    raw: &RawModel,
    meta: &frontend_run::Meta,
    data_roles: &[String],
    search_budget: f64,
) -> (Vec<u8>, Result<String, String>) {
    let started = std::time::Instant::now();
    let route = raw.route;
    let render = |model: &RawModel| -> Result<String, String> {
        let mut buf = Vec::new();
        write_model(&mut buf, model, meta, data_roles).map_err(|e| e.to_string())?;
        String::from_utf8(buf).map_err(|e| e.to_string())
    };
    let export = match render(raw) {
        Ok(export) => export,
        Err(e) => return refusal(format!("the {route} structure cannot be written ({e})")),
    };
    if export_status(&export) == "declined" {
        // `write_model` found a reference outside the elements.
        return (export.into_bytes(), Ok("model export declined: the structure refers to an element outside its elements".to_string()));
    }
    let summary = format!(
        "model export: route {route}{}, {} elements, {} edges",
        if raw.partial_reason.is_some() { " (partial)" } else { "" },
        raw.contexts.len(),
        raw.edges.len()
    );
    let text = match source_text(ont) {
        Ok(t) => t,
        Err(e) => return unverified(route, &format!("source not readable for the model check: {e}")),
    };
    use super::model_check::Verdict;
    let why = if raw.blocked.is_empty() {
        match super::model_check::check_export(&text, &export) {
            Verdict::Model => {
                let ms = started.elapsed().as_secs_f64() * 1e3;
                let out = amend_header(export.as_bytes(), &[("checked", true.into())]);
                return (out, Ok(format!("{summary}; checked against the source in {ms:.1} ms")));
            }
            Verdict::Unchecked(reason) => return unverified(route, &reason),
            Verdict::NotModel(why) => why,
        }
    } else {
        let blocked = raw.blocked.len();
        let folded = fold_blocked(raw, &meta.rbox).and_then(|folded| {
            let n = (folded.contexts.len(), folded.edges.len());
            render(&folded).map(|text| (text, n))
        });
        match folded {
            Err(e) => format!("its {blocked} blocked element(s) cannot be identified with their blockers: {e}"),
            Ok((folded, (elements, edges))) => match super::model_check::check_export(&text, &folded) {
                Verdict::Model => {
                    let ms = started.elapsed().as_secs_f64() * 1e3;
                    let out = amend_header(
                        folded.as_bytes(),
                        &[("checked", true.into()), ("folded", blocked.into())],
                    );
                    return (
                        out,
                        Ok(format!(
                            "model export: route {route}{}, {elements} elements, {edges} edges ({blocked} blocked element(s) identified with their blockers); checked against the source in {ms:.1} ms",
                            if raw.partial_reason.is_some() { " (partial)" } else { "" },
                        )),
                    );
                }
                Verdict::Unchecked(reason) => return unverified(route, &reason),
                Verdict::NotModel(why) => {
                    format!("with its {blocked} blocked element(s) identified with their blockers: {why}")
                }
            },
        }
    };
    eprintln!("model export: the {route} structure is not a model ({why}); searching a finite model");
    let separations = match export_separations(&text, &export) {
        Ok(s) => s,
        Err(e) => {
            return refusal(format!(
                "the {route} export is not a model of the ontology ({why}); no finite model searched ({e})"
            ))
        }
    };
    let status = export_status(&export);
    let replaced = format!("{route} export failed the model check: {why}");
    // A structure with blocked elements stands for an infinite model. That
    // its finite folding is not a model does not show that the route was
    // wrong, so without a searched model this is a decline, not a refusal.
    let infinite = !raw.blocked.is_empty();
    let problem = if infinite {
        format!(
            "the {route} structure has {} blocked element(s) and stands for an infinite model, which is not written; as a finite structure it is not a model of the ontology ({why})",
            raw.blocked.len()
        )
    } else {
        format!("the {route} export is not a model of the ontology ({why})")
    };
    match search_checked(&text, &separations, &status, &replaced, &problem, search_budget) {
        Ok((out, n)) => {
            let ms = started.elapsed().as_secs_f64() * 1e3;
            (
                out,
                Ok(format!(
                    "model export: route finite-search (the {route} structure was not a model), {n} elements; checked against the source in {ms:.1} ms"
                )),
            )
        }
        Err(message) if infinite => {
            let (out, _) = refusal(message.clone());
            (out, Ok(format!("model export declined: {message}")))
        }
        Err(message) => refusal(message),
    }
}

/// The fallback for a declined route structure: a finite model with an
/// instance of every satisfiable class of the source, separated from the
/// classes the published answer does not put above it, found within the
/// export budget and checked. `Err(None)`: no answer to take separations
/// from; `Err(Some(why))`: no checked model.
fn declined_fallback(
    ont: &Path,
    reason: &str,
    answer: Option<&(Vec<[String; 2]>, Vec<String>)>,
    search_budget: f64,
) -> Result<(Vec<u8>, Result<String, String>), Option<String>> {
    let (pairs, unsat) = answer.ok_or(None)?;
    let started = std::time::Instant::now();
    let text = source_text(ont).map_err(|e| Some(format!("no finite model searched (source: {e})")))?;
    let parsed = super::model_check::parse_source(&text).map_err(|e| Some(format!("no finite model searched ({e})")))?;
    let universe = super::model_check::source_classes(&parsed);
    // Internal classification answers already carry exact absolute IRIs.
    let unsat: BTreeSet<&str> = unsat.iter().map(String::as_str).collect();
    let mut supers: HashMap<&str, BTreeSet<&str>> = HashMap::new();
    for [a, b] in pairs {
        supers.entry(a.as_str()).or_default().insert(b.as_str());
    }
    let witnessed: Vec<&String> = universe.iter().filter(|c| !unsat.contains(c.as_str())).collect();
    if witnessed.len() > 300 || universe.len() > 2_000 {
        return Err(Some(format!(
            "no finite model searched ({} classes over {} is beyond the search bounds)",
            witnessed.len(),
            universe.len()
        )));
    }
    let separations: Vec<(String, Vec<String>)> = witnessed
        .iter()
        .map(|c| {
            let above = supers.get(c.as_str());
            let ds = universe
                .iter()
                .filter(|d| *d != *c && !above.is_some_and(|s| s.contains(d.as_str())))
                .cloned()
                .collect();
            ((*c).clone(), ds)
        })
        .collect();
    eprintln!("model export: the answering route declined its structure ({reason}); searching a finite model");
    let replaced = format!("the answering route declined its structure: {reason}");
    let problem = format!("the answering route declined its structure ({reason})");
    match search_checked(&text, &separations, "ok", &replaced, &problem, search_budget) {
        Ok((out, n)) => {
            let ms = started.elapsed().as_secs_f64() * 1e3;
            Ok((
                out,
                Ok(format!(
                    "model export: route finite-search (the answering route declined its structure), {n} elements; checked against the source in {ms:.1} ms"
                )),
            ))
        }
        Err(message) => Err(Some(format!("fallback: {message}"))),
    }
}

/// Search a finite model with `separations` within `search_budget`, render it
/// and check it against `text`. `Ok((rendered, elements))` only for a model
/// that passes the check; `Err(message)` otherwise, `problem` first.
fn search_checked(
    text: &str,
    separations: &[(String, Vec<String>)],
    status: &str,
    replaced: &str,
    problem: &str,
    search_budget: f64,
) -> Result<(Vec<u8>, usize), String> {
    // First a model with every separation the export claimed; when there is
    // none within the bounds (some ontologies separate two classes only in
    // infinite models), a model with an instance of every witnessed class,
    // whose missing separations the header lists.
    let begin = std::time::Instant::now();
    let full_deadline = begin + std::time::Duration::from_secs_f64(search_budget * 2.0 / 3.0);
    let found = match super::finite_cover::search_model(text, separations, 32, full_deadline, false) {
        Ok(None) => {
            let deadline = begin + std::time::Duration::from_secs_f64(search_budget);
            let size = (2 * separations.len()).clamp(4, 16);
            super::finite_cover::search_model(text, separations, size, deadline, true)
        }
        other => other,
    };
    let searched = match found {
        Ok(Some(m)) => m,
        Ok(None) => {
            return Err(format!(
                "{problem}, and no finite model of at most 32 elements with an instance of every witnessed class was found within {search_budget:.0} s"
            ))
        }
        Err(d) => return Err(format!("{problem}; the finite model search declines ({})", d.0)),
    };
    let out = render_searched(&searched, separations, status, replaced).map_err(|e| format!("{problem}; {e}"))?;
    let check_text = String::from_utf8_lossy(&out).into_owned();
    match super::model_check::check_export(text, &check_text) {
        super::model_check::Verdict::Model => Ok((out, searched.n)),
        other => Err(format!("{problem}, and the searched model does not pass the check either ({other:?})")),
    }
}

/// The header status (`ok` or `partial`) of a rendered export.
fn export_status(export: &str) -> String {
    export
        .lines()
        .next()
        .and_then(|l| serde_json::from_str::<serde_json::Value>(l).ok())
        .and_then(|v| v.get("status").and_then(|s| s.as_str()).map(str::to_string))
        .unwrap_or_else(|| "ok".to_string())
}

/// The class separations an export claims: for each witnessed class `C`, the
/// classes outside the intersection of the classes of its witness elements
/// (`docs/MODEL-EXPORT.md`, item 7), over the classes of the export and of
/// the source.
fn export_separations(source: &str, export: &str) -> Result<Vec<(String, Vec<String>)>, String> {
    let mut elem_classes: HashMap<String, BTreeSet<String>> = HashMap::new();
    let mut witness: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut universe: BTreeSet<String> = BTreeSet::new();
    for l in export.lines() {
        let Ok(v) = serde_json::from_str::<serde_json::Value>(l) else { continue };
        match v.get("kind").and_then(|k| k.as_str()) {
            Some("element") => {
                let cs: BTreeSet<String> = v
                    .get("classes")
                    .and_then(|c| c.as_array())
                    .map(|a| a.iter().filter_map(|x| x.as_str().map(str::to_string)).collect())
                    .unwrap_or_default();
                universe.extend(cs.iter().cloned());
                if let Some(id) = v.get("id").and_then(|x| x.as_str()) {
                    elem_classes.insert(id.to_string(), cs);
                }
            }
            Some("witness") => {
                if let (Some(c), Some(e)) = (
                    v.get("class").and_then(|x| x.as_str()),
                    v.get("element").and_then(|x| x.as_str()),
                ) {
                    witness.entry(c.to_string()).or_default().push(e.to_string());
                    universe.insert(c.to_string());
                }
            }
            _ => {}
        }
    }
    let parsed = super::model_check::parse_source(source)?;
    universe.extend(super::model_check::source_classes(&parsed));
    if witness.len() > 300 || universe.len() > 2_000 {
        return Err(format!(
            "{} witnessed classes over {} classes is beyond the search bounds",
            witness.len(),
            universe.len()
        ));
    }
    let mut out = Vec::new();
    for (c, elems) in witness {
        let mut supers: Option<BTreeSet<String>> = None;
        for e in elems {
            let cs = elem_classes.get(&e).cloned().unwrap_or_default();
            supers = Some(match supers {
                None => cs,
                Some(s) => s.intersection(&cs).cloned().collect(),
            });
        }
        let supers = supers.unwrap_or_default();
        let ds: Vec<String> = universe.iter().filter(|d| !supers.contains(*d) && **d != c).cloned().collect();
        out.push((c, ds));
    }
    Ok(out)
}

/// Render a searched model as `km-model-v1`, with witnesses that separate each
/// class as `separations` asks.
fn render_searched(
    m: &super::finite_cover::SearchedModel,
    separations: &[(String, Vec<String>)],
    status: &str,
    replaced: &str,
) -> Result<Vec<u8>, String> {
    let mut by_elem_inds: Vec<Vec<String>> = vec![Vec::new(); m.n];
    for (i, e) in &m.individuals {
        by_elem_inds[*e].push(i.clone());
    }
    let classes: Vec<BTreeSet<&str>> =
        m.labels.iter().map(|l| l.iter().map(String::as_str).collect()).collect();
    // witnesses: per class, elements in it chosen greedily until every
    // separated class is avoided by one of them
    let mut witness_lines: Vec<(String, usize, bool)> = Vec::new();
    let mut unseparated: Vec<[String; 2]> = Vec::new();
    for (c, ds) in separations {
        let members: Vec<usize> = (0..m.n).filter(|&d| classes[d].contains(c.as_str())).collect();
        let Some(&first) = members.iter().min_by_key(|&&d| (classes[d].len(), d)) else {
            return Err(format!("the searched model has no instance of {c}"));
        };
        let mut chosen = vec![first];
        let mut open: Vec<&String> = ds.iter().filter(|d| classes[first].contains(d.as_str())).collect();
        while !open.is_empty() {
            let best = members
                .iter()
                .copied()
                .filter(|d| !chosen.contains(d))
                .max_by_key(|&d| (open.iter().filter(|x| !classes[d].contains(x.as_str())).count(), std::cmp::Reverse(d)));
            match best {
                Some(d) if open.iter().any(|x| !classes[d].contains(x.as_str())) => {
                    open.retain(|x| classes[d].contains(x.as_str()));
                    chosen.push(d);
                }
                _ => {
                    unseparated.extend(open.iter().map(|d| [c.clone(), (*d).clone()]));
                    break;
                }
            }
        }
        let exact = chosen.len() == 1 && classes[chosen[0]].iter().all(|x| *x == c.as_str() || !ds.iter().any(|d| d == x));
        for d in chosen {
            witness_lines.push((c.clone(), d, exact));
        }
    }
    let exact_all = witness_lines.iter().all(|w| w.2);
    let status = if unseparated.is_empty() { status } else { "partial" };
    let mut buf = Vec::new();
    let mut header = serde_json::json!({
        "kind": "model",
        "format": "km-model-v1",
        "status": status,
        "route": "finite-search",
        "elements": m.n,
        "edges": m.edges.len(),
        "closure": "none: the edges of each role are its extension",
        "witness_exact": exact_all,
        "blocked": 0,
        "checked": true,
        "replaces": replaced,
    });
    if !unseparated.is_empty() {
        header["reason"] = format!(
            "no finite model of at most 32 elements found that separates every witnessed class from the classes the classification does not put above it; {} pair(s) unseparated",
            unseparated.len()
        )
        .into();
        header["unseparated_rows"] = serde_json::json!(unseparated);
    } else if status == "partial" {
        header["reason"] = "the replaced export was partial; the same classes are witnessed".into();
    }
    let io = |e: std::io::Error| e.to_string();
    line(&mut buf, header).map_err(io)?;
    for d in 0..m.n {
        let mut v = serde_json::json!({
            "kind": "element",
            "id": format!("e{d}"),
            "context": format!("__search_{d}"),
            "classes": m.labels[d],
        });
        if !by_elem_inds[d].is_empty() {
            v["individuals"] = serde_json::json!(by_elem_inds[d]);
        }
        line(&mut buf, v).map_err(io)?;
    }
    for (f, r, t) in &m.edges {
        line(&mut buf, serde_json::json!({"kind": "edge", "role": r, "from": format!("e{f}"), "to": format!("e{t}")}))
            .map_err(io)?;
    }
    for (d, inds) in by_elem_inds.iter().enumerate() {
        if inds.len() > 1 {
            line(&mut buf, serde_json::json!({"kind": "same", "individuals": inds, "element": format!("e{d}")}))
                .map_err(io)?;
        }
    }
    for (c, d, exact) in witness_lines {
        line(&mut buf, serde_json::json!({"kind": "witness", "class": c, "element": format!("e{d}"), "exact": exact}))
            .map_err(io)?;
    }
    Ok(buf)
}

fn parse_for_export(
    text: &str,
) -> Result<(frontend_run::Meta, crate::json_io::JInput), OrchestrateError> {
    if std::env::var_os("KM_ROUTE").is_none() {
        std::env::set_var("KM_ROUTE", crate::routing::Route::Auto.as_str());
    }
    let result = match crate::frontend::ofn_to_clauses_for_classifier(text) {
        Ok(r) => r,
        Err(e) => return Err(OrchestrateError::OutOfFragment(e.0)),
    };
    let meta = frontend_run::Meta {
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
        data_roles: result.data_roles.clone(),
        nominal_abox: result.nominal_abox.clone(),
        separable_abox_export: result.separable_abox_export,
        synthetic: result.synthetic,
        synthetic_classes: result.synthetic_classes,
        ground_private_classes: result.ground_private_classes,
        synthetic_individuals: result.synthetic_individuals,
        synthetic_roles: result.synthetic_roles,
    };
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
    Ok((meta, input))
}

// Keep both public writers fail-closed before resolving a retained candidate,
// reading a source, or creating/truncating the destination.
fn refuse_unchecked_model_publication() -> Result<(), OrchestrateError> {
    if super::classification_check::enabled() || super::finite_cover_check::enabled() {
        return Err(OrchestrateError::OutOfFragment(
            "Strict classification checking does not certify model export; no answer published".into(),
        ));
    }
    Ok(())
}

/// Write the export of `ont` to `out` standalone (used by unit tests or direct
/// library callers that did not call `begin_session` before `classify`).
pub fn export(cfg: &Config, ont: &Path, out: &Path) -> Result<String, OrchestrateError> {
    refuse_unchecked_model_publication()?;
    if std::env::var_os("KM_EXPORT_MODEL_ROUTE").is_none() {
        let _guard = crate::routing::EnvironmentGuard::capture();
        begin_session(None);
        let _ = super::classify_with_evidence_mode(cfg, ont, true)?;
        return finish_and_write(cfg, ont, out);
    }

    let _env_guard = crate::routing::EnvironmentGuard::capture();
    std::env::set_var("KM_NO_SEPARABLE_ABOX_ELISION", "1");
    std::env::set_var("KM_NO_FAST_SEPARABLE_ABOX_PARSE", "1");
    std::env::set_var("KM_DATA_ASSERTION_AS_CLASS", "1");
    std::env::set_var("KM_KEEP_BLANK_NAMES", "1");

    let search_budget = export_search_budget();
    let text = std::fs::read_to_string(ont)?;
    let (meta, input) = parse_for_export(&text)?;
    let mut w = Vec::new();
    let (bytes, status) = match raw_model(cfg, &text, &meta, &input) {
        Ok(Some(raw)) => publish_checked(ont, &raw, &meta, &input.data_roles, search_budget),
        Ok(None) => {
            line(
                &mut w,
                serde_json::json!({"kind": "model", "format": "km-model-v1", "status": "inconsistent"}),
            )?;
            (w, Ok("model export: the ontology is inconsistent, no model".to_string()))
        }
        Err(reason) => {
            line(
                &mut w,
                serde_json::json!({"kind": "model", "format": "km-model-v1", "status": "declined", "reason": reason}),
            )?;
            (w, Ok(format!("model export declined: {reason}")))
        }
    };
    std::fs::write(out, &bytes)?;
    status.map_err(OrchestrateError::OutOfFragment)
}

fn try_el_raw_model(
    text: &str,
    meta: &frontend_run::Meta,
    input: &crate::json_io::JInput,
) -> Option<Result<Option<RawModel>, String>> {
    let owned;
    let (el_meta, el_input) = if std::env::var_os("KM_NOMINALS").is_some() {
        let _guard = crate::routing::EnvironmentGuard::capture();
        std::env::remove_var("KM_NOMINALS");
        std::env::set_var("KM_ROUTE", "elc");
        owned = parse_for_export(text).ok()?;
        (&owned.0, &owned.1)
    } else {
        (meta, input)
    };
    let m =
        crate::elcomplete::el_model(el_input, el_meta.el_rbox_safe, el_meta.abox_inconsistent)?;
    let raw = match build_raw_model_from_el(m, &el_input.rbox) {
        Ok(r) => r,
        Err(e) => return Some(Err(e)),
    };
    if let Some(ref rm) = raw {
        if el_meta
            .asserted_classes
            .iter()
            .any(|c| !rm.witnesses.contains_key(c))
        {
            return Some(Ok(None));
        }
    }
    Some(Ok(raw))
}

fn try_cb_raw_model(
    text: &str,
    meta: &frontend_run::Meta,
    input: &crate::json_io::JInput,
) -> Result<Option<RawModel>, String> {
    let owned;
    let (cb_meta, cb_input) = if std::env::var_os("KM_NOMINALS").is_some() {
        let _guard = crate::routing::EnvironmentGuard::capture();
        std::env::remove_var("KM_NOMINALS");
        std::env::set_var("KM_ROUTE", "cb_plain16");
        owned = parse_for_export(text).map_err(|e| e.to_string())?;
        (&owned.0, &owned.1)
    } else {
        (meta, input)
    };
    let m = crate::engine::cb_model(cb_input, cb_meta.abox_inconsistent)?;
    let raw = build_raw_model_from_cb(m);
    if let Some(ref rm) = raw {
        if cb_meta
            .asserted_classes
            .iter()
            .any(|c| !rm.witnesses.contains_key(c))
        {
            return Ok(None);
        }
    }
    Ok(raw)
}

fn try_bridge_raw_model(
    text: &str,
    meta: &frontend_run::Meta,
    input: &crate::json_io::JInput,
) -> Result<Option<RawModel>, String> {
    let _guard = crate::routing::EnvironmentGuard::capture();
    let owned;
    let (ht_meta, ht_input) =
        if input.source_axioms.is_empty() || std::env::var_os("KM_NOMINALS").is_some() {
            std::env::remove_var("KM_NOMINALS");
            std::env::set_var("KM_ROUTE", "ht_bridge");
            std::env::set_var("KM_TRIGGER_ABSORB", "1");
            owned = parse_for_export(text).map_err(|e| e.to_string())?;
            (&owned.0, &owned.1)
        } else {
            std::env::set_var("KM_TRIGGER_ABSORB", "1");
            (meta, input)
        };
    if ht_meta.abox_inconsistent {
        return Ok(None);
    }
    if !ht_input.rules.is_empty() {
        return Err("ht-bridge model export declines SWRL rules".to_string());
    }
    let has_cards = !ht_input.cardinalities.is_empty();
    let mut named_set: HashSet<String> = ht_meta.named.iter().cloned().collect();
    if ht_meta.profile.inert_role_abox_probe_candidate {
        named_set.extend(ht_meta.asserted_classes.iter().cloned());
    }
    let bridge_clauses = super::race::native_nominal_bridge_clauses(
        &ht_input.clauses,
        &ht_input.nominal_abox,
        &ht_input.definers,
        true,
        !ht_input.rules.is_empty(),
    );
    let mut tin = cb_to_ht::convert(
        &bridge_clauses,
        Some(&ht_input.rbox),
        &named_set,
        &ht_input.cardinalities,
        &ht_input.definers,
        &ht_input.source_axioms,
        has_cards,
        &ht_input.rules,
        false,
    );
    if !ht_input.nominal_abox.is_empty()
        && !cb_to_ht::install_nominal_abox_with_same(&mut tin, &ht_input.nominal_abox, true)
    {
        return Err("ht-bridge failed to install nominal ABox".to_string());
    }
    if tin.dropped > 0 {
        return Err(format!(
            "ht-bridge input has {} dropped clause(s)",
            tin.dropped
        ));
    }
    let bm = crate::konclude_ht::bridge::bridge_model(&tin, &ht_input.rbox)?;
    build_raw_model_from_bridge(
        bm,
        &ht_input.rbox,
        &ht_input.nominal_abox,
    )
}

/// `Ok(None)` for an inconsistent clause stream, `Err(reason)` when no
/// exporter covers it.
fn raw_model(
    cfg: &Config,
    text: &str,
    meta: &frontend_run::Meta,
    input: &crate::json_io::JInput,
) -> Result<Option<RawModel>, String> {
    let dropped: u64 = meta.dropped_source_axioms.values().sum();
    if dropped > 0 || meta.uncarried_data_assertions > 0 {
        return Err("source ontology has dropped or uncarried axioms".to_string());
    }
    if meta.abox_inconsistent {
        return Ok(None);
    }

    let forced_route = std::env::var("KM_EXPORT_MODEL_ROUTE").ok();
    if let Some(ref forced) = forced_route {
        return match forced.as_str() {
            "el" | "elc" | "el-canonical" => try_el_raw_model(text, meta, input)
                .unwrap_or_else(|| Err("el-canonical declined non-EL or uncertified input".into())),
            "cb" | "cb-horn" => try_cb_raw_model(text, meta, input),
            "ht" | "bridge" | "ht-bridge" => try_bridge_raw_model(text, meta, input),
            other => Err(format!("unknown KM_EXPORT_MODEL_ROUTE={other}")),
        };
    }

    let force_cb = cfg.mechanism == super::config::Mechanism::Cb && !cfg.elc;
    if !force_cb && (meta.route == "elc" || meta.el_rbox_safe) {
        if let Some(res) = try_el_raw_model(text, meta, input) {
            return res;
        }
    }
    if force_cb
        || meta.route.starts_with("cb_")
        || meta.route == "nominals"
        || meta.route == "manual"
    {
        if !force_cb {
            if let Some(res) = try_el_raw_model(text, meta, input) {
                return res;
            }
            return try_cb_raw_model(text, meta, input)
                .or_else(|_| try_bridge_raw_model(text, meta, input));
        }
        return try_cb_raw_model(text, meta, input);
    }

    if let Some(res) = try_el_raw_model(text, meta, input) {
        return res;
    }

    if meta.route.starts_with("ht_")
        || meta.route == "nominal_ni_abox"
        || meta.route == "production_all"
        || meta.route == "certified_el_production"
    {
        return try_bridge_raw_model(text, meta, input);
    }

    try_cb_raw_model(text, meta, input).or_else(|_| try_bridge_raw_model(text, meta, input))
}

const NOMINAL_PREFIX: &str = "__nom__";

fn write_model<W: Write>(
    w: &mut W,
    raw: &RawModel,
    meta: &frontend_run::Meta,
    data_roles: &[String],
) -> std::io::Result<()> {
    #[derive(serde::Serialize)]
    struct ElementLine<'a> {
        classes: &'a [String],
        context: &'a str,
        id: &'a str,
        #[serde(skip_serializing_if = "slice_is_empty")]
        individuals: &'a [String],
        kind: &'static str,
    }
    #[derive(serde::Serialize)]
    struct EdgeLine<'a> {
        from: &'a str,
        kind: &'static str,
        role: &'a str,
        to: &'a str,
    }
    #[derive(serde::Serialize)]
    struct WitnessLine<'a> {
        class: &'a str,
        element: &'a str,
        exact: bool,
        kind: &'static str,
    }
    fn slice_is_empty(s: &&[String]) -> bool {
        s.is_empty()
    }
    // Post-hooks can leave an edge whose end is not an element when harvested
    // components disagree (`tests/export_model_edge_bounds.rs`); such a raw
    // model is not a structure, so the export declines instead of indexing
    // past the element list.
    let n_elems = raw.contexts.len();
    let n_base = raw.base_labels.len();
    if raw.labels.len() != n_elems || raw.edges.iter().any(|(f, _, t)| *f >= n_elems || *t >= n_elems)
        || raw.base_edges.iter().any(|(f, _, t)| *f >= n_base || *t >= n_base)
        || raw.base_blocked.iter().any(|(e, b)| *e >= n_base || *b >= n_base)
        || raw.blocked.iter().any(|(e, b)| *e >= n_elems || *b >= n_elems)
        || raw.witnesses.values().any(|e| *e >= n_elems)
        || raw.extra_witnesses.iter().any(|(_, e)| *e >= n_elems)
    {
        return line(
            w,
            serde_json::json!({"kind": "model", "format": "km-model-v1", "status": "declined",
                "reason": format!("export model refers to an element outside its {n_elems} elements (harvested components disagree)")}),
        );
    }

    macro_rules! iri_ref {
        ($short:expr) => {{
            let s: &str = $short;
            meta.iri_map.get(s).map(String::as_str).unwrap_or(s)
        }};
    }
    let iri = |short: &str| -> String { iri_ref!(short).to_string() };
    let synthetic_class_shorts: HashSet<&str> = meta
        .synthetic_classes
        .iter()
        .map(String::as_str)
        .collect();
    let synthetic_ind_shorts: HashSet<&str> = meta
        .synthetic_individuals
        .iter()
        .map(String::as_str)
        .collect();
    let synthetic_role_shorts: HashSet<&str> =
        meta.synthetic_roles.iter().map(String::as_str).collect();
    // Source classes: the frontend's named (non-fresh, non-synthetic) classes.
    let source: HashSet<&str> = meta
        .named
        .iter()
        .chain(meta.declared.iter())
        .map(String::as_str)
        .filter(|&s| {
            !is_builtin_class_short(s, &meta.iri_map)
                && !synthetic_class_shorts.contains(s)
                && !meta.synthetic.classes.contains(s)
                && !meta.iri_map.get(s).is_some_and(|u| {
                    u.starts_with("_:") || meta.synthetic.classes.contains(u.as_str())
                })
        })
        .collect();
    let data: HashSet<&str> = data_roles.iter().map(String::as_str).collect();
    let is_source_role = |r: &str| {
        !r.starts_with("__")
            && !r.starts_with("Q_")
            && !synthetic_role_shorts.contains(r)
            && !meta.synthetic.roles.contains(r)
            && meta
                .iri_map
                .get(r)
                .is_some_and(|u| !meta.synthetic.roles.contains(u.as_str()))
    };

    // Precompute data-cell membership in O(V + E).
    let mut is_cell_vec = vec![false; raw.contexts.len()];
    for i in 0..raw.contexts.len() {
        if raw.contexts[i].starts_with("__dt__")
            || raw.labels[i]
                .iter()
                .any(|c| c.starts_with("__dt__") || c == "__sort__data")
        {
            is_cell_vec[i] = true;
        }
    }
    for (_, r, t) in &raw.edges {
        if data.contains(r.as_str()) {
            is_cell_vec[*t] = true;
        }
    }
    let is_cell = |i: usize| is_cell_vec.get(i).copied().unwrap_or(false);

    let ids: Vec<String> = (0..raw.contexts.len()).map(|i| format!("e{i}")).collect();
    let mut individuals: Vec<Vec<String>> = vec![Vec::new(); raw.contexts.len()];
    let mut ind_to_eid: HashMap<String, String> = HashMap::new();
    let need_ind_to_eid = !raw.extra_values.is_empty();
    for (i, label) in raw.labels.iter().enumerate() {
        for name in label.iter().chain(std::iter::once(&raw.contexts[i])) {
            if let Some(a_short) = name.strip_prefix(NOMINAL_PREFIX) {
                if synthetic_ind_shorts.contains(a_short)
                    || meta.synthetic.individuals.contains(a_short)
                {
                    continue;
                }
                let a = iri(a_short);
                if meta.synthetic.individuals.contains(a.as_str()) {
                    continue;
                }
                if need_ind_to_eid && !is_cell(i) {
                    ind_to_eid.insert(a.clone(), ids[i].clone());
                }
                individuals[i].push(a);
            }
        }
        if !individuals[i].is_empty() {
            individuals[i].sort();
            individuals[i].dedup();
        }
    }
    let elements = (0..raw.contexts.len()).filter(|&i| !is_cell(i)).count();
    let object_edges: Vec<&(usize, String, usize)> = raw
        .edges
        .iter()
        .filter(|(f, r, t)| {
            !is_cell(*f) && !is_cell(*t) && is_source_role(r) && !data.contains(r.as_str())
        })
        .collect();
    // Check if any non-exact class witness in `raw.labels` was polluted on a
    // nominal element while `raw.base_labels` (the consistency model before
    // adjoining unrelated class witnesses) separates the extra source classes.
    let mut unseparated_rows: Vec<[String; 2]> = Vec::new();
    let mut aux_witness_elems: Vec<(String, usize)> = Vec::new();
    if !raw.base_labels.is_empty() && !raw.witness_exact {
        for (class, &e) in &raw.witnesses {
            if !source.contains(class.as_str()) || is_cell(e) {
                continue;
            }
            let exact = raw
                .witness_exact_by_class
                .get(class)
                .copied()
                .unwrap_or(raw.witness_exact);
            if exact {
                continue;
            }
            let mut common_src: HashSet<&str> = raw.labels[e]
                .iter()
                .map(String::as_str)
                .filter(|c| source.contains(c))
                .collect();
            for (ec, ee) in &raw.extra_witnesses {
                if ec == class && !is_cell(*ee) {
                    let s2: HashSet<&str> = raw.labels[*ee]
                        .iter()
                        .map(String::as_str)
                        .filter(|c| source.contains(c))
                        .collect();
                    common_src.retain(|c| s2.contains(c));
                }
            }
            let base_cand = (e < raw.base_labels.len()
                && raw.base_labels[e].iter().any(|c| c == class))
            .then_some(e)
            .or_else(|| {
                (0..raw.base_labels.len())
                    .find(|&bi| !is_cell(bi) && raw.base_labels[bi].iter().any(|c| c == class))
            });
            if let Some(bi) = base_cand {
                let base_src: HashSet<&str> = raw.base_labels[bi]
                    .iter()
                    .map(String::as_str)
                    .filter(|c| source.contains(c))
                    .collect();
                let mut separated_any = false;
                for &d in &common_src {
                    if d != class.as_str() && !base_src.contains(d) {
                        unseparated_rows.push([iri(class), iri(d)]);
                        separated_any = true;
                    }
                }
                if separated_any {
                    aux_witness_elems.push((class.clone(), bi));
                }
            }
        }
        unseparated_rows.sort();
        unseparated_rows.dedup();
    }

    let mut header = serde_json::json!({
        "kind": "model",
        "format": "km-model-v1",
        "status": if raw.partial_reason.is_some() { "partial" } else { "ok" },
        "route": raw.route,
        "elements": elements,
        "edges": object_edges.len(),
        "closure": raw.closure,
        "witness_exact": raw.witness_exact,
        "blocked": raw.blocked.len(),
    });
    if let Some(ref reason) = raw.partial_reason {
        header["reason"] = serde_json::json!(reason);
    }
    if !unseparated_rows.is_empty() {
        header["unseparated_rows"] = serde_json::json!(unseparated_rows);
    }
    line(w, header)?;
    for (i, label) in raw.labels.iter().enumerate() {
        if is_cell(i) {
            continue;
        }
        let mut classes: Vec<String> = label
            .iter()
            .filter(|c| source.contains(c.as_str()))
            .map(|c| iri(c))
            .collect();
        classes.sort();
        classes.dedup();
        let context = &raw.contexts[i];
        let anonymized_context;
        let context_str = if source.contains(context.as_str()) {
            iri_ref!(context)
        } else if crate::calc::is_abox_probe_concept(context.as_str()) {
            anonymized_context = format!("__ctx_{i}");
            anonymized_context.as_str()
        } else {
            context.as_str()
        };
        serde_json::to_writer(
            &mut *w,
            &ElementLine {
                classes: &classes,
                context: context_str,
                id: &ids[i],
                individuals: &individuals[i],
                kind: "element",
            },
        )?;
        w.write_all(b"\n")?;
    }
    for (f, r, t) in &object_edges {
        serde_json::to_writer(
            &mut *w,
            &EdgeLine {
                from: &ids[*f],
                kind: "edge",
                role: iri_ref!(r),
                to: &ids[*t],
            },
        )?;
        w.write_all(b"\n")?;
    }
    let mut seen_values: HashSet<(String, String, String)> = HashSet::new();
    for (f, r, t) in &raw.edges {
        if !is_cell(*f) && is_cell(*t) && (data.contains(r.as_str()) || is_source_role(r)) {
            let mut dts: Vec<String> = raw.labels[*t]
                .iter()
                .chain(std::iter::once(&raw.contexts[*t]))
                .filter(|c| c.starts_with("__dt__"))
                .cloned()
                .collect();
            dts.sort();
            dts.dedup();
            let cell = if let Some(val_dt) = dts.iter().find(|c| c.starts_with("__dt__val__")) {
                val_dt.clone()
            } else if raw.contexts[*t].starts_with("__dt__") {
                raw.contexts[*t].clone()
            } else {
                dts.iter()
                    .filter(|d| {
                        !dts.iter().any(|o| {
                            *o != **d
                                && crate::frontend::datatypes::bridge_exact_atomic_subsumed(o, d)
                                    == Some(true)
                                && crate::frontend::datatypes::bridge_exact_atomic_subsumed(d, o)
                                    != Some(true)
                        })
                    })
                    .max_by_key(|d| {
                        (
                            d.starts_with("__dt__c__"),
                            d.contains("min") && d.contains("max"),
                            d.len(),
                        )
                    })
                    .or_else(|| dts.first())
                    .cloned()
                    .unwrap_or_else(|| raw.contexts[*t].clone())
            };
            let prop_full = iri(r);
            let literal = dts
                .iter()
                .find_map(|c| c.strip_prefix("__dt__val__").map(str::to_string));
            let dedup_key = if let Some(ref lit) = literal {
                format!("{cell}::{lit}::{}", dts.join("|"))
            } else {
                format!("{cell}::{}", dts.join("|"))
            };
            if !seen_values.insert((ids[*f].clone(), prop_full.clone(), dedup_key)) {
                continue;
            }
            let mut obj = serde_json::json!({
                "kind": "value",
                "element": ids[*f],
                "property": prop_full,
                "cell": cell,
                "datatypes": dts,
            });
            if let Some(lit) = literal {
                obj["literal"] = serde_json::json!(lit);
            }
            line(w, obj)?;
        }
    }
    for (owner_iri, prop_iri, literal) in &raw.extra_values {
        if let Some(eid) = ind_to_eid.get(owner_iri) {
            let cell = format!("__dt__val__{literal}");
            if !seen_values.insert((eid.clone(), prop_iri.clone(), cell.clone())) {
                continue;
            }
            line(
                w,
                serde_json::json!({
                    "kind": "value",
                    "element": eid,
                    "property": prop_iri,
                    "cell": cell,
                    "datatypes": [cell],
                    "literal": literal,
                }),
            )?;
        }
    }
    for (i, group) in individuals.iter().enumerate() {
        if group.len() > 1 && !is_cell(i) {
            line(
                w,
                serde_json::json!({"kind": "same", "individuals": group, "element": ids[i]}),
            )?;
        }
    }
    for (e, b) in &raw.blocked {
        line(
            w,
            serde_json::json!({"kind": "blocked", "element": ids[*e], "blocker": ids[*b]}),
        )?;
    }
    for (class, &e) in &raw.witnesses {
        if source.contains(class.as_str()) && !is_cell(e) {
            let exact = raw
                .witness_exact_by_class
                .get(class)
                .copied()
                .unwrap_or(raw.witness_exact);
            serde_json::to_writer(
                &mut *w,
                &WitnessLine {
                    class: iri_ref!(class),
                    element: &ids[e],
                    exact,
                    kind: "witness",
                },
            )?;
            w.write_all(b"\n")?;
        }
    }
    for (class, e) in &raw.extra_witnesses {
        if source.contains(class.as_str()) && !is_cell(*e) {
            serde_json::to_writer(
                &mut *w,
                &WitnessLine {
                    class: iri_ref!(class),
                    element: &ids[*e],
                    exact: false,
                    kind: "witness",
                },
            )?;
            w.write_all(b"\n")?;
        }
    }
    if !aux_witness_elems.is_empty() {
        let n_base = raw.base_labels.len().min(raw.contexts.len());
        for i in 0..n_base {
            if is_cell(i) {
                continue;
            }
            let mut classes: Vec<String> = raw.base_labels[i]
                .iter()
                .filter(|c| source.contains(c.as_str()))
                .map(|c| iri(c))
                .collect();
            classes.sort();
            classes.dedup();
            let context = &raw.contexts[i];
            let anonymized_context;
            let context_str = if source.contains(context.as_str()) {
                iri_ref!(context)
            } else if crate::calc::is_abox_probe_concept(context.as_str()) {
                anonymized_context = format!("__ctx_{i}");
                anonymized_context.as_str()
            } else {
                context.as_str()
            };
            serde_json::to_writer(
                &mut *w,
                &ElementLine {
                    classes: &classes,
                    context: context_str,
                    id: &ids[i],
                    individuals: &individuals[i],
                    kind: "aux_element",
                },
            )?;
            w.write_all(b"\n")?;
        }
        for (f, r, t) in &raw.base_edges {
            if *f < n_base
                && *t < n_base
                && !is_cell(*f)
                && !is_cell(*t)
                && is_source_role(r)
                && !data.contains(r.as_str())
            {
                serde_json::to_writer(
                    &mut *w,
                    &EdgeLine {
                        from: &ids[*f],
                        kind: "aux_edge",
                        role: iri_ref!(r),
                        to: &ids[*t],
                    },
                )?;
                w.write_all(b"\n")?;
            }
        }
        for i in 0..n_base {
            if individuals[i].len() > 1 && !is_cell(i) {
                line(
                    w,
                    serde_json::json!({"kind": "aux_same", "individuals": individuals[i], "element": ids[i]}),
                )?;
            }
        }
        for (class, bi) in &aux_witness_elems {
            if *bi < n_base && !is_cell(*bi) {
                serde_json::to_writer(
                    &mut *w,
                    &WitnessLine {
                        class: iri_ref!(class),
                        element: &ids[*bi],
                        exact: true,
                        kind: "aux_witness",
                    },
                )?;
                w.write_all(b"\n")?;
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn strict_serialized_publication_model_writers_refuse_without_touching_output() {
        let _lock = crate::test_env::write();
        let _general = crate::test_env::EnvVar::remove("KM_CLASSIFICATION_CHECK");
        let _cover = crate::test_env::EnvVar::remove("KM_FINITE_COVER_CHECK");
        let cfg = Config::from_env();
        let source = super::super::tmpfile::TempPath::new("-unread-model-source.ofn");
        let destination = super::super::tmpfile::TempPath::new("-unwritten-model.jsonl");
        for flag in ["KM_CLASSIFICATION_CHECK", "KM_FINITE_COVER_CHECK"] {
            let _enabled = crate::test_env::EnvVar::set(flag, "1");
            for route in [None, Some("el"), Some("cb"), Some("ht")] {
                let _route = match route {
                    Some(route) => crate::test_env::EnvVar::set("KM_EXPORT_MODEL_ROUTE", route),
                    None => crate::test_env::EnvVar::remove("KM_EXPORT_MODEL_ROUTE"),
                };
                for retained in [false, true] {
                    for existing in [false, true] {
                        if existing { std::fs::write(destination.path(), "preserved").unwrap(); }
                        let result = if retained {
                            finish_and_write(&cfg, source.path(), destination.path())
                        } else { export(&cfg, source.path(), destination.path()) };
                        assert!(matches!(result, Err(OrchestrateError::OutOfFragment(ref reason))
                            if reason.contains("model export") && reason.contains("no answer published")));
                        if existing {
                            assert_eq!(std::fs::read_to_string(destination.path()).unwrap(), "preserved");
                            std::fs::remove_file(destination.path()).unwrap();
                        } else { assert!(!destination.path().exists()); }
                    }
                }
            }
        }
    }

    #[test]
    fn strict_serialized_publication_mode_off_preserves_model_writer() {
        let _lock = crate::test_env::write();
        let _general = crate::test_env::EnvVar::set("KM_CLASSIFICATION_CHECK", "0");
        let _cover = crate::test_env::EnvVar::set("KM_FINITE_COVER_CHECK", "0");
        let _route = crate::test_env::EnvVar::set("KM_EXPORT_MODEL_ROUTE", "el");
        let source = super::super::tmpfile::TempPath::new("-mode-off-model-source.ofn");
        let destination = super::super::tmpfile::TempPath::new("-mode-off-model.jsonl");
        std::fs::write(source.path(), "Ontology(SubClassOf(owl:Thing owl:Nothing))").unwrap();
        export(&Config::from_env(), source.path(), destination.path()).unwrap();
        let output: serde_json::Value = serde_json::from_str(
            &std::fs::read_to_string(destination.path()).unwrap()).unwrap();
        assert_eq!(output["status"], "inconsistent");
    }

    fn raw_with_blocked(blocked: Vec<(usize, usize)>) -> RawModel {
        // e0 -r-> e1 -r-> e2, and e2 is blocked by e1 (same classes).
        let label = |cs: &[&str]| cs.iter().map(|c| c.to_string()).collect::<Vec<String>>();
        RawModel {
            route: "ht-bridge",
            contexts: label(&["A", "__ht_node_1", "__ht_node_2"]),
            labels: vec![label(&["A"]), label(&["B"]), label(&["B"])],
            edges: vec![(0, "r".to_string(), 1), (1, "r".to_string(), 2)],
            blocked,
            witness_exact: true,
            witness_exact_by_class: BTreeMap::new(),
            witnesses: [("A".to_string(), 0), ("B".to_string(), 2)].into_iter().collect(),
            extra_witnesses: vec![("B".to_string(), 1)],
            closure: "unravelling of blocked nodes along blocker edges, closed under the RBox",
            partial_reason: None,
            extra_values: Vec::new(),
            base_labels: Vec::new(),
            base_edges: Vec::new(),
            base_blocked: Vec::new(),
            abox_elided: false,
        }
    }

    #[test]
    fn folding_identifies_a_blocked_element_with_its_blocker() {
        let folded = fold_blocked(&raw_with_blocked(vec![(2, 1)]), &[]).expect("folds");
        assert_eq!(folded.contexts.len(), 2);
        assert_eq!(folded.labels.len(), 2);
        assert!(folded.blocked.is_empty());
        assert_eq!(folded.edges, vec![(0, "r".to_string(), 1), (1, "r".to_string(), 1)]);
        assert_eq!(folded.witnesses["B"], 1, "the witness moves to the blocker");
        assert!(folded.extra_witnesses.is_empty(), "and is not listed twice");
        assert!(folded.witness_exact);
        // The edges are closed under the RBox again: with r transitive, e0 r e1.
        let rbox = vec![vec!["transitive".to_string(), "r".to_string()]];
        let closed = fold_blocked(&raw_with_blocked(vec![(2, 1)]), &rbox).expect("folds");
        assert!(closed.edges.contains(&(0, "r".to_string(), 1)) && closed.edges.contains(&(1, "r".to_string(), 1)));
    }

    #[test]
    fn folding_declines_what_it_cannot_identify() {
        // a blocker that is not an element (`(u, u)` marks one)
        assert!(fold_blocked(&raw_with_blocked(vec![(2, 2)]), &[]).is_err());
        // blockers in a cycle
        assert!(fold_blocked(&raw_with_blocked(vec![(2, 1), (1, 2)]), &[]).is_err());
        // a blocked element that interprets an individual
        let mut named = raw_with_blocked(vec![(2, 1)]);
        named.labels[2].push(format!("{NOMINAL_PREFIX}a"));
        assert!(fold_blocked(&named, &[]).is_err());
        // a pair outside the elements
        assert!(fold_blocked(&raw_with_blocked(vec![(5, 1)]), &[]).is_err());
    }

    fn render_jsonl(text: &str, route: Option<&str>) -> Vec<serde_json::Value> {
        let _guard = crate::routing::EnvironmentGuard::capture();
        std::env::set_var("KM_NO_SEPARABLE_ABOX_ELISION", "1");
        std::env::set_var("KM_NO_FAST_SEPARABLE_ABOX_PARSE", "1");
        std::env::set_var("KM_DATA_ASSERTION_AS_CLASS", "1");
        std::env::set_var("KM_KEEP_BLANK_NAMES", "1");
        match route {
            Some(r) => std::env::set_var("KM_EXPORT_MODEL_ROUTE", r),
            None => std::env::remove_var("KM_EXPORT_MODEL_ROUTE"),
        }
        let cfg = Config::from_env();
        let (meta, input) = parse_for_export(text).expect("parse_for_export");
        let mut buf = Vec::new();
        match raw_model(&cfg, text, &meta, &input) {
            Ok(Some(raw)) => {
                write_model(&mut buf, &raw, &meta, &input.data_roles).expect("write_model");
            }
            Ok(None) => {
                line(
                    &mut buf,
                    serde_json::json!({"kind": "model", "format": "km-model-v1", "status": "inconsistent"}),
                )
                .unwrap();
            }
            Err(reason) => {
                line(
                    &mut buf,
                    serde_json::json!({"kind": "model", "format": "km-model-v1", "status": "declined", "reason": reason}),
                )
                .unwrap();
            }
        }
        String::from_utf8(buf)
            .unwrap()
            .lines()
            .map(|l| serde_json::from_str(l).unwrap())
            .collect()
    }

    #[test]
    fn model_export_all_routes_and_inconsistent() {
        let _test_env = crate::test_env::write();
        let ofn_el = r#"
            Ontology(
                Declaration(Class(<http://ex.org/A>))
                Declaration(Class(<http://ex.org/B>))
                Declaration(Class(<http://ex.org/C>))
                Declaration(ObjectProperty(<http://ex.org/r>))
                Declaration(NamedIndividual(<http://ex.org/ind1>))
                SubClassOf(<http://ex.org/A> ObjectSomeValuesFrom(<http://ex.org/r> <http://ex.org/B>))
                SubClassOf(ObjectSomeValuesFrom(<http://ex.org/r> <http://ex.org/B>) <http://ex.org/C>)
                ClassAssertion(<http://ex.org/A> <http://ex.org/ind1>)
            )
        "#;
        let rows = render_jsonl(ofn_el, Some("el-canonical"));
        assert_eq!(rows[0]["status"], "ok", "el rows: {:?}", rows);
        assert_eq!(rows[0]["route"], "el-canonical");
        let witnesses: BTreeMap<String, String> = rows
            .iter()
            .filter(|r| r["kind"] == "witness")
            .map(|r| {
                (
                    r["class"].as_str().unwrap().to_string(),
                    r["element"].as_str().unwrap().to_string(),
                )
            })
            .collect();
        assert!(
            witnesses.contains_key("http://ex.org/A"),
            "witnesses: {:?}",
            witnesses
        );
        assert!(witnesses.contains_key("http://ex.org/B"));
        assert!(witnesses.contains_key("http://ex.org/C"));
        let elems: BTreeMap<String, Vec<String>> = rows
            .iter()
            .filter(|r| r["kind"] == "element")
            .map(|r| {
                let classes = r["classes"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|v| v.as_str().unwrap().to_string())
                    .collect();
                (r["id"].as_str().unwrap().to_string(), classes)
            })
            .collect();
        let wa = &witnesses["http://ex.org/A"];
        assert!(elems[wa].contains(&"http://ex.org/A".to_string()));
        assert!(elems[wa].contains(&"http://ex.org/C".to_string()));
        assert!(!elems[wa].contains(&"http://ex.org/B".to_string()));

        let ofn_ht = r#"
            Ontology(
                Declaration(Class(<http://ex.org/A>))
                Declaration(Class(<http://ex.org/B>))
                Declaration(Class(<http://ex.org/C>))
                Declaration(Class(<http://ex.org/D>))
                SubClassOf(<http://ex.org/A> ObjectUnionOf(<http://ex.org/B> <http://ex.org/C>))
                SubClassOf(<http://ex.org/B> <http://ex.org/D>)
                SubClassOf(<http://ex.org/C> <http://ex.org/D>)
            )
        "#;
        let rows_ht = render_jsonl(ofn_ht, Some("ht-bridge"));
        assert_eq!(rows_ht[0]["status"], "ok", "ht rows: {:?}", rows_ht);
        assert_eq!(rows_ht[0]["route"], "ht-bridge");
        let witnesses_ht: BTreeMap<String, (String, bool)> = rows_ht
            .iter()
            .filter(|r| r["kind"] == "witness")
            .map(|r| {
                (
                    r["class"].as_str().unwrap().to_string(),
                    (
                        r["element"].as_str().unwrap().to_string(),
                        r["exact"].as_bool().unwrap(),
                    ),
                )
            })
            .collect();
        assert_eq!(witnesses_ht.len(), 4);

        let horn_ofn = r#"
            Ontology(
                Declaration(Class(<http://ex.org/A>))
                Declaration(Class(<http://ex.org/B>))
                Declaration(Class(<http://ex.org/C>))
                Declaration(ObjectProperty(<http://ex.org/r>))
                SubClassOf(<http://ex.org/A> ObjectSomeValuesFrom(<http://ex.org/r> <http://ex.org/B>))
                SubClassOf(<http://ex.org/A> ObjectAllValuesFrom(<http://ex.org/r> <http://ex.org/C>))
            )
        "#;
        let rows_cb = render_jsonl(horn_ofn, Some("cb-horn"));
        assert_eq!(rows_cb[0]["status"], "ok", "cb rows: {:?}", rows_cb);
        assert_eq!(rows_cb[0]["route"], "cb-horn");

        let declined_rows = render_jsonl(ofn_ht, Some("cb-horn"));
        assert_eq!(declined_rows[0]["status"], "declined");

        let inc_ofn = r#"
            Ontology(
                Declaration(Class(<http://ex.org/A>))
                Declaration(NamedIndividual(<http://ex.org/a>))
                SubClassOf(<http://ex.org/A> owl:Nothing)
                ClassAssertion(<http://ex.org/A> <http://ex.org/a>)
            )
        "#;
        let rows_inc = render_jsonl(inc_ofn, None);
        assert_eq!(rows_inc[0]["status"], "inconsistent");
    }
}
