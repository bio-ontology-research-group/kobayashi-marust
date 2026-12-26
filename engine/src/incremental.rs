//! Stateful incremental reasoning over KM's exact EL++, CB, and direct HT
//! fragments.
//!
//! [`IncrementalClassifier`] is the public all-fragment API. It keeps the
//! existing addition-only EL++ delta implementation when the complete snapshot
//! remains in EL++. For the general consequence-based fragment, ordering-stable
//! monotone additions fork and resume the completed context graph, replaying
//! retained premises against the new ontology indexes. An explicitly selected
//! direct-clause hypertableau backend reuses monotone SAT/UNSAT verdicts,
//! dependency-independent probes, and stable-layout completion graphs. EL and
//! CB removals retain disconnected dependency components and classify affected
//! components afresh; HT removals and replacements recheck affected probes and
//! retain only monotonic or dependency-independent evidence. No operation
//! exposes a stale or partial classification.
//!
//! [`run_jsonl_session`] supplies the `km incremental` transport. It consumes
//! the same normalised [`JClause`] values as `km elc` and `km engine`. Every
//! accepted clause receives a stable, non-reused session id for later removal.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::io::{BufRead, Write};

use serde::{Deserialize, Serialize};
use serde_json::{json, Value};

use crate::incremental_ht::{HtChangeKind, IncrementalHtClassifier};
use crate::json_io::{JAtom, JClause, JTerm};
use crate::reasoner::{Reasoner, RetainedCbBoundary, RetainedCbReasoner};

pub use crate::elcomplete::{IncrementalElClassifier, IncrementalError, IncrementalUpdate};

/// Stable identifier for one clause in an incremental session.
pub type ClauseId = u64;

/// Exact engine currently serving the snapshot.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum IncrementalBackend {
    El,
    Cb,
    Ht,
}

/// How an accepted change produced its new fixpoint.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ChangeStrategy {
    NoOp,
    ElDelta,
    CbDelta,
    HtDelta,
    ExactRebuild,
}

/// Complete classification returned by the incremental API.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct IncrementalResult {
    pub subsumptions: BTreeMap<String, Vec<String>>,
    pub inconsistent: bool,
    /// Always zero for an accepted session. A fresh CB build with dropped
    /// clauses is rejected instead of publishing an incomplete answer.
    pub dropped: usize,
    /// Reserved for parity with the ELC worker response. The general API only
    /// accepts exact snapshots, so this is always empty.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub unresolved: Vec<String>,
}

impl IncrementalResult {
    pub(crate) fn from_el(result: crate::elcomplete::ElResult) -> Self {
        IncrementalResult {
            subsumptions: result.subsumptions,
            inconsistent: result.inconsistent,
            dropped: 0,
            unresolved: result.unresolved,
        }
    }

    fn pair_count(&self) -> usize {
        self.subsumptions.values().map(Vec::len).sum()
    }
}

/// Receipt for one atomic addition or removal transaction.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct IncrementalChange {
    pub revision: u64,
    pub added_clauses: usize,
    pub removed_clauses: usize,
    pub total_clauses: usize,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub added_clause_ids: Vec<ClauseId>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub removed_clause_ids: Vec<ClauseId>,
    pub backend_before: IncrementalBackend,
    pub backend_after: IncrementalBackend,
    pub strategy: ChangeStrategy,
    pub reused_fixpoint: bool,
    pub reused_subsumptions: usize,
    /// Retained completion-role edges for EL, context successor edges for CB,
    /// or completion-graph edges for HT.
    pub reused_edges: usize,
    /// Facts added beyond a retained EL state, or the complete fresh answer
    /// size when `strategy == exact_rebuild`.
    pub new_subsumptions: usize,
    /// New completion-role edges for EL, context successor edges for CB, or
    /// completion-graph edges for HT.
    pub new_edges: usize,
}

/// Error that leaves the preceding session revision unchanged.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum IncrementalReasoningError {
    /// The CB parser dropped clauses outside its supported normal form. The
    /// sound but incomplete residue is never exposed by this API.
    UnsupportedClauses {
        dropped: usize,
    },
    /// A resource backstop stopped CB saturation before its fixpoint.
    IncompleteFixpoint,
    UnknownClauseIds {
        ids: Vec<ClauseId>,
    },
    DuplicateClauseIds {
        ids: Vec<ClauseId>,
    },
    RequestedBackendUnsupported {
        backend: IncrementalBackend,
        detail: String,
    },
    HtDeferred {
        detail: String,
    },
    ClauseIdExhausted,
}

impl std::fmt::Display for IncrementalReasoningError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            IncrementalReasoningError::UnsupportedClauses { dropped } => write!(
                f,
                "incremental CB mode rejected {dropped} unsupported clause(s)"
            ),
            IncrementalReasoningError::IncompleteFixpoint => write!(
                f,
                "incremental CB mode reached a resource backstop before fixpoint"
            ),
            IncrementalReasoningError::UnknownClauseIds { ids } => {
                write!(f, "unknown clause id(s): {ids:?}")
            }
            IncrementalReasoningError::DuplicateClauseIds { ids } => {
                write!(f, "duplicate clause id(s): {ids:?}")
            }
            IncrementalReasoningError::RequestedBackendUnsupported { backend, detail } => {
                write!(
                    f,
                    "requested incremental backend {backend:?} is unavailable: {detail}"
                )
            }
            IncrementalReasoningError::HtDeferred { detail } => {
                write!(
                    f,
                    "incremental HT deferred without publishing a result: {detail}"
                )
            }
            IncrementalReasoningError::ClauseIdExhausted => {
                write!(f, "incremental clause id space exhausted")
            }
        }
    }
}

impl std::error::Error for IncrementalReasoningError {}

struct StoredClause {
    id: ClauseId,
    clause: JClause,
}

enum CbBackendState {
    Retained {
        reasoner: RetainedCbReasoner,
        result: IncrementalResult,
    },
    Snapshot(IncrementalResult),
}

impl CbBackendState {
    fn result(&self) -> IncrementalResult {
        match self {
            CbBackendState::Retained { result, .. } => result.clone(),
            CbBackendState::Snapshot(result) => result.clone(),
        }
    }

    fn result_ref(&self) -> &IncrementalResult {
        match self {
            CbBackendState::Retained { result, .. } | CbBackendState::Snapshot(result) => result,
        }
    }

    fn add_retained(
        &mut self,
        additions: &[JClause],
    ) -> Option<Result<crate::engine::RetainedInsertStats, RetainedCbBoundary>> {
        match self {
            CbBackendState::Retained { reasoner, result } => {
                let update = reasoner.add_clauses(additions);
                if update.is_ok() {
                    *result = result_from_retained_cb(reasoner);
                }
                Some(update)
            }
            CbBackendState::Snapshot(_) => None,
        }
    }
}

enum BackendState {
    El(IncrementalElClassifier),
    Cb(CbBackendState),
    Ht(IncrementalHtClassifier),
}

impl BackendState {
    fn kind(&self) -> IncrementalBackend {
        match self {
            BackendState::El(_) => IncrementalBackend::El,
            BackendState::Cb(_) => IncrementalBackend::Cb,
            BackendState::Ht(_) => IncrementalBackend::Ht,
        }
    }

    fn result(&self) -> IncrementalResult {
        match self {
            BackendState::El(classifier) => IncrementalResult::from_el(classifier.result()),
            BackendState::Cb(state) => state.result(),
            BackendState::Ht(state) => state.result(),
        }
    }

    fn pair_count(&self) -> usize {
        match self {
            BackendState::El(classifier) => {
                IncrementalResult::from_el(classifier.result()).pair_count()
            }
            BackendState::Cb(state) => state.result_ref().pair_count(),
            BackendState::Ht(state) => state.pair_count(),
        }
    }

    fn inconsistent(&self) -> bool {
        match self {
            BackendState::El(classifier) => classifier.is_inconsistent(),
            BackendState::Cb(state) => state.result_ref().inconsistent,
            BackendState::Ht(state) => state.result().inconsistent,
        }
    }
}

/// Exact incremental classifier for every normalised clause set accepted by
/// KM's EL++ or consequence-based worker, plus the explicitly selected direct
/// hypertableau fragment.
///
/// Pure-EL additions reuse the existing completion state. Ordering-stable CB
/// additions fork and resume the existing context graph. EL/CB removals retain
/// disconnected components, while an EL-to-CB transition and changes outside
/// that dependency boundary construct a fresh candidate reasoner. The HT backend reuses
/// only monotonic or dependency-independent probes; every uncertain probe runs
/// fresh. Every path commits only after a complete result is available, and its
/// strategy is visible in [`IncrementalChange::strategy`].
pub struct IncrementalClassifier {
    clauses: Vec<StoredClause>,
    next_id: ClauseId,
    revision: u64,
    backend: BackendState,
    requested_backend: Option<IncrementalBackend>,
    concepts: BTreeSet<String>,
}

impl IncrementalClassifier {
    pub fn new(clauses: Vec<JClause>) -> Result<Self, IncrementalReasoningError> {
        Self::new_with_backend(clauses, None)
    }

    /// Open a session on a selected exact backend. `None` preserves the
    /// EL-first/CB-fallback policy; `Some(Ht)` selects the validated direct-clause
    /// hypertableau arm and rejects any update that leaves that fragment.
    pub fn new_with_backend(
        clauses: Vec<JClause>,
        requested_backend: Option<IncrementalBackend>,
    ) -> Result<Self, IncrementalReasoningError> {
        let next_id = ClauseId::try_from(clauses.len())
            .ok()
            .and_then(|n| n.checked_add(1))
            .ok_or(IncrementalReasoningError::ClauseIdExhausted)?;
        let backend = build_backend(&clauses, requested_backend)?;
        let concepts = concept_signature(&clauses);
        let clauses = clauses
            .into_iter()
            .enumerate()
            .map(|(index, clause)| StoredClause {
                id: index as ClauseId + 1,
                clause,
            })
            .collect();
        Ok(IncrementalClassifier {
            clauses,
            next_id,
            revision: 0,
            backend,
            requested_backend,
            concepts,
        })
    }

    /// Atomically add normalised clauses. Pure-EL additions use the completion
    /// delta engine; CB additions resume a retained context-calculus fixpoint
    /// whenever its ordering/nominal preflight proves reuse safe. Explicit HT
    /// sessions also reuse compatible completion graphs and monotonic probe
    /// verdicts. Other cases take the visible exact-rebuild path.
    pub fn add_clauses(
        &mut self,
        additions: Vec<JClause>,
    ) -> Result<IncrementalChange, IncrementalReasoningError> {
        let backend_before = self.backend.kind();
        if additions.is_empty() {
            return Ok(self.no_op_change(backend_before));
        }
        let ids = self.allocate_ids(additions.len())?;

        if let BackendState::Ht(state) = &self.backend {
            let mut candidate = self.clause_snapshot();
            candidate.extend(additions.iter().cloned());
            let (next, stats) = state.updated(&candidate, &additions, HtChangeKind::Addition)?;
            self.commit_additions(ids.clone(), additions);
            self.backend = BackendState::Ht(next);
            self.revision += 1;
            self.concepts = concept_signature(&candidate);
            return Ok(IncrementalChange {
                revision: self.revision,
                added_clauses: ids.len(),
                removed_clauses: 0,
                total_clauses: self.clauses.len(),
                added_clause_ids: ids,
                removed_clause_ids: Vec::new(),
                backend_before,
                backend_after: IncrementalBackend::Ht,
                strategy: if stats.reused_probes != 0 {
                    ChangeStrategy::HtDelta
                } else {
                    ChangeStrategy::ExactRebuild
                },
                reused_fixpoint: stats.resumed_models != 0,
                reused_subsumptions: stats.reused_subsumptions,
                reused_edges: stats.reused_edges,
                new_subsumptions: stats.new_subsumptions,
                new_edges: stats.new_edges,
            });
        }

        if let BackendState::El(classifier) = &mut self.backend {
            if let Ok(update) = classifier.add_clauses(additions.clone()) {
                self.commit_additions(ids.clone(), additions);
                self.revision += 1;
                self.concepts = concept_signature_from_store(&self.clauses);
                return Ok(IncrementalChange {
                    revision: self.revision,
                    added_clauses: ids.len(),
                    removed_clauses: 0,
                    total_clauses: self.clauses.len(),
                    added_clause_ids: ids,
                    removed_clause_ids: Vec::new(),
                    backend_before,
                    backend_after: IncrementalBackend::El,
                    strategy: if update.reused_fixpoint {
                        ChangeStrategy::ElDelta
                    } else {
                        ChangeStrategy::ExactRebuild
                    },
                    reused_fixpoint: update.reused_fixpoint,
                    reused_subsumptions: update.reused_subsumptions,
                    reused_edges: update.reused_edges,
                    new_subsumptions: update.new_subsumptions,
                    new_edges: update.new_edges,
                });
            }
        }

        let old_pairs = self.backend.pair_count();
        let guarded = retained_cb_state_applies(
            self.clauses.iter().map(|stored| &stored.clause).chain(&additions),
        );
        let retained = match &mut self.backend {
            BackendState::Cb(_) if !guarded => None,
            BackendState::Cb(state) => match state.add_retained(&additions) {
                Some(update) => match update {
                    Ok(stats) => Some(stats),
                    Err(RetainedCbBoundary::UnsupportedClauses { dropped }) => {
                        return Err(IncrementalReasoningError::UnsupportedClauses { dropped });
                    }
                    Err(RetainedCbBoundary::IncompleteFixpoint) => {
                        // The live engine was not mutated. A fresh engine below
                        // may still complete under a smaller context graph.
                        None
                    }
                    Err(
                        RetainedCbBoundary::OrderingRouterChanged | RetainedCbBoundary::Engine(_),
                    ) => None,
                },
                None => None,
            },
            BackendState::El(_) | BackendState::Ht(_) => None,
        };
        if let Some(stats) = retained {
            let new_pairs = self.backend.pair_count();
            self.commit_additions(ids.clone(), additions);
            self.revision += 1;
            self.concepts = concept_signature_from_store(&self.clauses);
            return Ok(IncrementalChange {
                revision: self.revision,
                added_clauses: ids.len(),
                removed_clauses: 0,
                total_clauses: self.clauses.len(),
                added_clause_ids: ids,
                removed_clause_ids: Vec::new(),
                backend_before,
                backend_after: IncrementalBackend::Cb,
                strategy: ChangeStrategy::CbDelta,
                reused_fixpoint: true,
                reused_subsumptions: old_pairs.min(new_pairs),
                reused_edges: stats.edges_before,
                new_subsumptions: new_pairs.saturating_sub(old_pairs),
                new_edges: stats.edges_after.saturating_sub(stats.edges_before),
            });
        }

        let mut candidate = self.clause_snapshot();
        candidate.extend(additions.iter().cloned());
        let next_backend = build_backend(&candidate, self.requested_backend)?;
        let new_subsumptions = next_backend.pair_count();
        let backend_after = next_backend.kind();
        self.commit_additions(ids.clone(), additions);
        self.backend = next_backend;
        self.concepts = concept_signature(&candidate);
        self.revision += 1;
        Ok(IncrementalChange {
            revision: self.revision,
            added_clauses: ids.len(),
            removed_clauses: 0,
            total_clauses: self.clauses.len(),
            added_clause_ids: ids,
            removed_clause_ids: Vec::new(),
            backend_before,
            backend_after,
            strategy: ChangeStrategy::ExactRebuild,
            reused_fixpoint: false,
            reused_subsumptions: 0,
            reused_edges: 0,
            new_subsumptions,
            new_edges: 0,
        })
    }

    /// Atomically remove clauses by stable id. EL/CB removals retain independent
    /// components and freshly classify affected ones; explicit HT sessions
    /// retain safe SAT and independent-probe evidence and freshly recheck
    /// everything else. Removed ids are never reused.
    pub fn remove_clauses(
        &mut self,
        requested: &[ClauseId],
    ) -> Result<IncrementalChange, IncrementalReasoningError> {
        self.apply_change(requested, Vec::new())
    }

    /// Atomically remove and add clauses in one revision. A replacement never
    /// publishes the state between its deletion and addition halves.
    pub fn apply_change(
        &mut self,
        requested: &[ClauseId],
        additions: Vec<JClause>,
    ) -> Result<IncrementalChange, IncrementalReasoningError> {
        let backend_before = self.backend.kind();
        if requested.is_empty() {
            return self.add_clauses(additions);
        }

        let seen = self.validate_removals(requested)?;
        let added_ids = self.allocate_ids(additions.len())?;

        let mut candidate: Vec<JClause> = self
            .clauses
            .iter()
            .filter(|stored| !seen.contains(&stored.id))
            .map(|stored| stored.clause.clone())
            .collect();
        candidate.extend(additions.iter().cloned());
        if let BackendState::El(state) = &self.backend {
            if let Ok((next, update)) = state.replace_clauses(candidate.clone()) {
                self.clauses.retain(|stored| !seen.contains(&stored.id));
                self.commit_additions(added_ids.clone(), additions);
                self.backend = BackendState::El(next);
                self.concepts = concept_signature(&candidate);
                self.revision += 1;
                return Ok(IncrementalChange {
                    revision: self.revision,
                    added_clauses: added_ids.len(),
                    removed_clauses: seen.len(),
                    total_clauses: self.clauses.len(),
                    added_clause_ids: added_ids,
                    removed_clause_ids: seen.into_iter().collect(),
                    backend_before,
                    backend_after: IncrementalBackend::El,
                    strategy: if update.reused_fixpoint {
                        ChangeStrategy::ElDelta
                    } else {
                        ChangeStrategy::ExactRebuild
                    },
                    reused_fixpoint: update.reused_fixpoint,
                    reused_subsumptions: update.reused_subsumptions,
                    reused_edges: update.reused_edges,
                    new_subsumptions: update.new_subsumptions,
                    new_edges: update.new_edges,
                });
            }
        }
        if let BackendState::Ht(state) = &self.backend {
            let mut changed: Vec<JClause> = self
                .clauses
                .iter()
                .filter(|stored| seen.contains(&stored.id))
                .map(|stored| stored.clause.clone())
                .collect();
            changed.extend(additions.iter().cloned());
            let kind = if additions.is_empty() {
                HtChangeKind::Removal
            } else {
                HtChangeKind::Replacement
            };
            let (next, stats) = state.updated(&candidate, &changed, kind)?;
            self.clauses.retain(|stored| !seen.contains(&stored.id));
            self.commit_additions(added_ids.clone(), additions);
            self.backend = BackendState::Ht(next);
            self.concepts = concept_signature(&candidate);
            self.revision += 1;
            return Ok(IncrementalChange {
                revision: self.revision,
                added_clauses: added_ids.len(),
                removed_clauses: seen.len(),
                total_clauses: self.clauses.len(),
                added_clause_ids: added_ids,
                removed_clause_ids: seen.into_iter().collect(),
                backend_before,
                backend_after: IncrementalBackend::Ht,
                strategy: if stats.reused_probes != 0 {
                    ChangeStrategy::HtDelta
                } else {
                    ChangeStrategy::ExactRebuild
                },
                reused_fixpoint: stats.resumed_models != 0,
                reused_subsumptions: stats.reused_subsumptions,
                reused_edges: stats.reused_edges,
                new_subsumptions: stats.new_subsumptions,
                new_edges: stats.new_edges,
            });
        }

        if let BackendState::Cb(state) = &self.backend {
            let mut changed: Vec<JClause> = self
                .clauses
                .iter()
                .filter(|stored| seen.contains(&stored.id))
                .map(|stored| stored.clause.clone())
                .collect();
            changed.extend(additions.iter().cloned());
            if let Some((result, reused_subsumptions, rebuilt_subsumptions)) =
                rebuild_changed_cb_components(
                    state.result_ref(),
                    &self.clause_snapshot(),
                    &candidate,
                    &changed,
                )?
            {
                self.clauses.retain(|stored| !seen.contains(&stored.id));
                self.commit_additions(added_ids.clone(), additions);
                self.backend = BackendState::Cb(CbBackendState::Snapshot(result));
                self.concepts = concept_signature(&candidate);
                self.revision += 1;
                return Ok(IncrementalChange {
                    revision: self.revision,
                    added_clauses: added_ids.len(),
                    removed_clauses: seen.len(),
                    total_clauses: self.clauses.len(),
                    added_clause_ids: added_ids,
                    removed_clause_ids: seen.into_iter().collect(),
                    backend_before,
                    backend_after: IncrementalBackend::Cb,
                    strategy: ChangeStrategy::CbDelta,
                    reused_fixpoint: true,
                    reused_subsumptions,
                    reused_edges: 0,
                    new_subsumptions: rebuilt_subsumptions,
                    new_edges: 0,
                });
            }
        }

        let next_backend = build_backend(&candidate, self.requested_backend)?;
        let new_subsumptions = next_backend.pair_count();
        let backend_after = next_backend.kind();
        self.clauses.retain(|stored| !seen.contains(&stored.id));
        self.commit_additions(added_ids.clone(), additions);
        self.backend = next_backend;
        self.concepts = concept_signature(&candidate);
        self.revision += 1;
        Ok(IncrementalChange {
            revision: self.revision,
            added_clauses: added_ids.len(),
            removed_clauses: seen.len(),
            total_clauses: self.clauses.len(),
            added_clause_ids: added_ids,
            removed_clause_ids: seen.into_iter().collect(),
            backend_before,
            backend_after,
            strategy: ChangeStrategy::ExactRebuild,
            reused_fixpoint: false,
            reused_subsumptions: 0,
            reused_edges: 0,
            new_subsumptions,
            new_edges: 0,
        })
    }

    pub fn result(&self) -> IncrementalResult {
        self.backend.result()
    }

    pub fn is_subsumed_by(&self, sub: &str, sup: &str) -> Option<bool> {
        if let BackendState::El(classifier) = &self.backend {
            return classifier.is_subsumed_by(sub, sup);
        }
        let result_owned = self.backend.result();
        let result = &result_owned;
        if !self.concepts.contains(sub) {
            return None;
        }
        if result.inconsistent || sub == sup || is_top(sup) {
            return Some(true);
        }
        if !is_bottom(sup) && !self.concepts.contains(sup) {
            return Some(false);
        }
        let reported = if is_bottom(sup) { "owl:Nothing" } else { sup };
        Some(
            result
                .subsumptions
                .get(sub)
                .is_some_and(|supers| supers.iter().any(|candidate| candidate == reported)),
        )
    }

    pub fn is_inconsistent(&self) -> bool {
        self.backend.inconsistent()
    }

    pub fn backend(&self) -> IncrementalBackend {
        self.backend.kind()
    }

    pub fn revision(&self) -> u64 {
        self.revision
    }

    pub fn clause_count(&self) -> usize {
        self.clauses.len()
    }

    pub fn clause_ids(&self) -> Vec<ClauseId> {
        self.clauses.iter().map(|stored| stored.id).collect()
    }

    fn no_op_change(&self, backend: IncrementalBackend) -> IncrementalChange {
        IncrementalChange {
            revision: self.revision,
            added_clauses: 0,
            removed_clauses: 0,
            total_clauses: self.clauses.len(),
            added_clause_ids: Vec::new(),
            removed_clause_ids: Vec::new(),
            backend_before: backend,
            backend_after: backend,
            strategy: ChangeStrategy::NoOp,
            reused_fixpoint: true,
            reused_subsumptions: 0,
            reused_edges: 0,
            new_subsumptions: 0,
            new_edges: 0,
        }
    }

    fn allocate_ids(&self, count: usize) -> Result<Vec<ClauseId>, IncrementalReasoningError> {
        let count =
            ClauseId::try_from(count).map_err(|_| IncrementalReasoningError::ClauseIdExhausted)?;
        let end = self
            .next_id
            .checked_add(count)
            .ok_or(IncrementalReasoningError::ClauseIdExhausted)?;
        Ok((self.next_id..end).collect())
    }

    fn validate_removals(
        &self,
        requested: &[ClauseId],
    ) -> Result<BTreeSet<ClauseId>, IncrementalReasoningError> {
        let mut seen = BTreeSet::new();
        let mut duplicates = BTreeSet::new();
        for &id in requested {
            if !seen.insert(id) {
                duplicates.insert(id);
            }
        }
        if !duplicates.is_empty() {
            return Err(IncrementalReasoningError::DuplicateClauseIds {
                ids: duplicates.into_iter().collect(),
            });
        }
        let known: BTreeSet<ClauseId> = self.clauses.iter().map(|stored| stored.id).collect();
        let unknown: Vec<ClauseId> = seen.difference(&known).copied().collect();
        if !unknown.is_empty() {
            return Err(IncrementalReasoningError::UnknownClauseIds { ids: unknown });
        }
        Ok(seen)
    }

    fn commit_additions(&mut self, ids: Vec<ClauseId>, additions: Vec<JClause>) {
        debug_assert_eq!(ids.len(), additions.len());
        for (id, clause) in ids.iter().copied().zip(additions) {
            self.clauses.push(StoredClause { id, clause });
        }
        self.next_id = ids.last().map_or(self.next_id, |id| *id + 1);
    }

    fn clause_snapshot(&self) -> Vec<JClause> {
        self.clauses
            .iter()
            .map(|stored| stored.clause.clone())
            .collect()
    }
}

/// Whether a change may reuse the retained state of the clause engine. The one
/// condition is on every clause of the old and of the new revision:
/// `clause_is_guarded`. If it fails, the new revision is classified afresh.
///
/// Addition. The engine keeps its contexts and resumes. A context starts from
/// its core, the classes that its element is in, and every clause it holds
/// follows from the core by clauses whose body it matched. The resumed run puts
/// all kept clauses through the new ones again, and the kept fixpoint is closed
/// under the old ones, so nothing that starts from a class or a role is missed.
/// That is all there is if every clause is guarded: without a class or a role
/// no guarded clause applies. An unguarded clause also holds for elements that
/// no context stands for; `⊤ ⊑ A` with `A(o) → ⊥` was answered consistent,
/// because no context held `o`.
///
/// Removal or replacement. `rebuild_changed_cb_components` splits the clauses
/// into components without a common class, role, function or auxiliary constant,
/// keeps the rows of the components that the change does not touch and
/// classifies the others alone. Take a model of each component and put them
/// side by side in one domain. The elements of the other components are in no
/// class and no role of this one, so its guarded clauses hold for them, and the
/// whole is a model of all clauses: a class has the superclasses that its own
/// component gives it. An unguarded clause constrains those elements as well:
/// `⊤ ⊑ G` puts `G` in the row of every class, and `⊤ ⊑ {o}` leaves one element
/// and makes classes of other components unsatisfiable.
///
/// The EL state is kept for additions only, and not with a clause about every
/// element (`IncrementalElClassifier::add_clauses`); a removal starts afresh.
fn retained_cb_state_applies<'a>(mut clauses: impl Iterator<Item = &'a JClause>) -> bool {
    clauses.all(clause_is_guarded)
}

/// The body is not empty, every variable of the clause occurs in a class or
/// role atom of the body, and no individual or proxy class of a nominal occurs.
/// `owl:Thing` and the universal role hold everywhere and guard nothing.
fn clause_is_guarded(clause: &JClause) -> bool {
    /// Adds the variables of `term`; false if it names an individual.
    fn variables<'a>(term: &'a JTerm, found: &mut HashSet<&'a str>) -> bool {
        match term {
            JTerm::Var { name } => {
                found.insert(name);
                true
            }
            JTerm::Fun { arg, .. } => variables(arg, found),
            JTerm::Ind { .. } | JTerm::Aux { .. } => false,
        }
    }
    fn atom_variables<'a>(atom: &'a JAtom, found: &mut HashSet<&'a str>) -> bool {
        match atom {
            JAtom::Concept { concept, term } => {
                !concept.starts_with("__nom__") && variables(term, found)
            }
            JAtom::Role { source, target, .. } => variables(source, found) && variables(target, found),
            JAtom::Eq { left, right } => variables(left, found) && variables(right, found),
        }
    }
    fn guards(atom: &JAtom) -> bool {
        match atom {
            JAtom::Concept { concept, .. } => {
                !is_top(concept) && !matches!(concept.as_str(), "Thing" | "__top__")
            }
            JAtom::Role { role, .. } => {
                role != "__U__"
                    && !role.contains("topObjectProperty")
                    && !role.contains("topDataProperty")
            }
            JAtom::Eq { .. } => false,
        }
    }
    let mut guarded = HashSet::new();
    let mut used = HashSet::new();
    !clause.body.is_empty()
        && clause.body.iter().filter(|atom| guards(atom)).all(|atom| atom_variables(atom, &mut guarded))
        && clause.body.iter().chain(&clause.head).all(|atom| atom_variables(atom, &mut used))
        && used.is_subset(&guarded)
}

/// Reclassify only CB dependency components touched by a removal/replacement;
/// `retained_cb_state_applies` says when and why that is exact. We also decline
/// when the old ontology was inconsistent (its exploding taxonomy has no
/// component-local rows), when a changed clause has no dependency symbol, when
/// a row outside the affected components names an affected class (it would be
/// neither kept nor rebuilt), or when no old row can actually be retained.
fn rebuild_changed_cb_components(
    old_result: &IncrementalResult,
    old: &[JClause],
    candidate: &[JClause],
    changed: &[JClause],
) -> Result<Option<(IncrementalResult, usize, usize)>, IncrementalReasoningError> {
    if old_result.inconsistent
        || changed.is_empty()
        || !retained_cb_state_applies(old.iter().chain(candidate))
    {
        return Ok(None);
    }
    let seeds: BTreeSet<String> = changed
        .iter()
        .flat_map(incremental_clause_symbols)
        .collect();
    if seeds.is_empty() {
        return Ok(None);
    }

    let mut affected_symbols = seeds.clone();
    for clauses in [old, candidate] {
        let graph = incremental_dependency_graph(clauses);
        let mut queue: VecDeque<String> = seeds.iter().cloned().collect();
        let mut seen = HashSet::new();
        while let Some(symbol) = queue.pop_front() {
            if !seen.insert(symbol.clone()) {
                continue;
            }
            affected_symbols.insert(symbol.clone());
            if let Some(neighbours) = graph.get(&symbol) {
                queue.extend(neighbours.iter().cloned());
            }
        }
    }

    let affected_concepts: BTreeSet<String> = affected_symbols
        .iter()
        .filter_map(|symbol| symbol.strip_prefix("c\0").map(str::to_owned))
        .collect();
    let mut retained = BTreeMap::new();
    for (subject, supers) in &old_result.subsumptions {
        if affected_concepts.contains(subject) {
            continue;
        }
        if supers.iter().any(|sup| affected_concepts.contains(sup)) {
            return Ok(None);
        }
        retained.insert(subject.clone(), supers.clone());
    }
    let reused_subsumptions = retained.values().map(Vec::len).sum();
    if reused_subsumptions == 0 {
        return Ok(None);
    }

    let affected_clauses: Vec<JClause> = candidate
        .iter()
        .filter(|clause| {
            let symbols = incremental_clause_symbols(clause);
            symbols.is_empty()
                || symbols
                    .iter()
                    .any(|symbol| affected_symbols.contains(symbol))
        })
        .cloned()
        .collect();
    if affected_clauses
        .iter()
        .any(|clause| incremental_clause_symbols(clause).is_empty())
    {
        return Ok(None);
    }
    let rebuilt = classify_cb_fresh(&affected_clauses)?;
    if rebuilt.inconsistent {
        // Inconsistency makes every query entailed globally. Preserve the
        // batch worker's exact published shape through the full fallback
        // instead of splicing component-local rows into an exploding theory.
        return Ok(None);
    }
    let rebuilt_subsumptions = rebuilt.pair_count();
    for (subject, supers) in rebuilt.subsumptions {
        retained.insert(subject, supers);
    }
    Ok(Some((
        IncrementalResult {
            subsumptions: retained,
            inconsistent: rebuilt.inconsistent,
            dropped: 0,
            unresolved: Vec::new(),
        },
        reused_subsumptions,
        rebuilt_subsumptions,
    )))
}

/// Gives every individual that occurs in no fact the fact `→ __individual__(o)`,
/// as the frontend does through a proxy or marker class. The clause engine makes
/// instances of the clauses about every element only for individuals of facts:
/// `⊤ ⊑ A` with `A(o) → ⊥` was answered consistent. The class is new, so the
/// clauses entail nothing else, and its name is internal, so it gets no row.
fn with_facts_for_individuals(clauses: &[JClause]) -> std::borrow::Cow<'_, [JClause]> {
    fn individuals<'a>(term: &'a JTerm, found: &mut BTreeSet<&'a str>) {
        match term {
            JTerm::Ind { name } => {
                found.insert(name);
            }
            JTerm::Fun { arg, .. } => individuals(arg, found),
            JTerm::Var { .. } | JTerm::Aux { .. } => {}
        }
    }
    let (mut named, mut in_facts) = (BTreeSet::new(), BTreeSet::new());
    for clause in clauses {
        let fact = clause.body.is_empty() && clause.head.len() == 1;
        for atom in clause.body.iter().chain(&clause.head) {
            let (terms, positive) = match atom {
                JAtom::Concept { term, .. } => ([Some(term), None], true),
                JAtom::Role { source, target, .. } => ([Some(source), Some(target)], true),
                JAtom::Eq { left, right } => ([Some(left), Some(right)], false),
            };
            for term in terms.into_iter().flatten() {
                individuals(term, &mut named);
                if fact && positive {
                    individuals(term, &mut in_facts);
                }
            }
        }
    }
    let missing: Vec<JClause> = named
        .difference(&in_facts)
        .map(|name| JClause {
            body: Vec::new(),
            head: vec![JAtom::Concept {
                concept: "__individual__".to_string(),
                term: JTerm::Ind { name: name.to_string() },
            }],
        })
        .collect();
    if missing.is_empty() {
        return std::borrow::Cow::Borrowed(clauses);
    }
    clauses.iter().cloned().chain(missing).collect::<Vec<_>>().into()
}

fn incremental_dependency_graph(clauses: &[JClause]) -> HashMap<String, BTreeSet<String>> {
    let mut graph: HashMap<String, BTreeSet<String>> = HashMap::new();
    for clause in clauses {
        let symbols = incremental_clause_symbols(clause);
        for symbol in &symbols {
            graph.entry(symbol.clone()).or_default();
        }
        if let Some(first) = symbols.first() {
            for symbol in symbols.iter().skip(1) {
                graph
                    .entry(first.clone())
                    .or_default()
                    .insert(symbol.clone());
                graph
                    .entry(symbol.clone())
                    .or_default()
                    .insert(first.clone());
            }
        }
    }
    graph
}

fn incremental_clause_symbols(clause: &JClause) -> Vec<String> {
    let mut symbols = Vec::new();
    for atom in clause.body.iter().chain(&clause.head) {
        match atom {
            JAtom::Concept { concept, term } => {
                symbols.push(format!("c\0{concept}"));
                incremental_term_symbols(term, &mut symbols);
            }
            JAtom::Role {
                role,
                source,
                target,
            } => {
                symbols.push(format!("r\0{role}"));
                incremental_term_symbols(source, &mut symbols);
                incremental_term_symbols(target, &mut symbols);
            }
            JAtom::Eq { left, right } => {
                incremental_term_symbols(left, &mut symbols);
                incremental_term_symbols(right, &mut symbols);
            }
        }
    }
    let mut seen = HashSet::new();
    symbols.retain(|symbol| seen.insert(symbol.clone()));
    symbols
}

fn incremental_term_symbols(term: &JTerm, symbols: &mut Vec<String>) {
    match term {
        JTerm::Var { .. } => {}
        JTerm::Ind { name } => symbols.push(format!("i\0{name}")),
        JTerm::Aux { root, label } => symbols.push(format!("a\0{root}\0{label:?}")),
        JTerm::Fun { function, arg } => {
            symbols.push(format!("f\0{function}"));
            incremental_term_symbols(arg, symbols);
        }
    }
}

/// Classify a snapshot with the same EL-first, exact-CB-fallback policy used by
/// [`IncrementalClassifier`].
pub fn classify_fresh(
    clauses: &[JClause],
) -> Result<(IncrementalBackend, IncrementalResult), IncrementalReasoningError> {
    let backend = build_backend(clauses, None)?;
    Ok((backend.kind(), backend.result()))
}

/// Run a fresh classification through the exact direct-clause HT backend.
pub fn classify_ht_fresh(
    clauses: &[JClause],
) -> Result<IncrementalResult, IncrementalReasoningError> {
    IncrementalHtClassifier::new(clauses).map(|classifier| classifier.result())
}

/// Run a fresh consequence-based classification and reject every incomplete
/// outcome. This is also the exact-rebuild oracle for differential tests.
pub fn classify_cb_fresh(
    clauses: &[JClause],
) -> Result<IncrementalResult, IncrementalReasoningError> {
    let mut reasoner = Reasoner::new(&with_facts_for_individuals(clauses));
    let dropped = reasoner.dropped_unsupported();
    if dropped != 0 {
        return Err(IncrementalReasoningError::UnsupportedClauses { dropped });
    }
    reasoner.saturate();
    if reasoner.incomplete() {
        return Err(IncrementalReasoningError::IncompleteFixpoint);
    }
    let inconsistent = reasoner.inconsistent();
    let subsumptions = reasoner
        .take_subsumptions()
        .into_iter()
        .map(|(subject, supers)| (subject, supers.into_iter().collect()))
        .collect();
    Ok(IncrementalResult {
        subsumptions,
        inconsistent,
        dropped: 0,
        unresolved: Vec::new(),
    })
}

fn build_backend(
    clauses: &[JClause],
    requested: Option<IncrementalBackend>,
) -> Result<BackendState, IncrementalReasoningError> {
    if requested == Some(IncrementalBackend::Ht) {
        return IncrementalHtClassifier::new(clauses).map(BackendState::Ht);
    }
    if requested == Some(IncrementalBackend::El) {
        return IncrementalElClassifier::new(clauses.to_vec())
            .map(BackendState::El)
            .map_err(
                |error| IncrementalReasoningError::RequestedBackendUnsupported {
                    backend: IncrementalBackend::El,
                    detail: error.to_string(),
                },
            );
    }
    if let Ok(classifier) = IncrementalElClassifier::new(clauses.to_vec()) {
        if requested.is_none() {
            return Ok(BackendState::El(classifier));
        }
    }
    debug_assert!(requested.is_none() || requested == Some(IncrementalBackend::Cb));
    if RetainedCbReasoner::available_for_current_route() {
        let reasoner = RetainedCbReasoner::new(&with_facts_for_individuals(clauses));
        let dropped = reasoner.dropped_unsupported();
        if dropped != 0 {
            return Err(IncrementalReasoningError::UnsupportedClauses { dropped });
        }
        if reasoner.incomplete() {
            return Err(IncrementalReasoningError::IncompleteFixpoint);
        }
        let result = result_from_retained_cb(&reasoner);
        return Ok(BackendState::Cb(CbBackendState::Retained {
            reasoner,
            result,
        }));
    }
    classify_cb_fresh(clauses)
        .map(CbBackendState::Snapshot)
        .map(BackendState::Cb)
}

fn result_from_retained_cb(reasoner: &RetainedCbReasoner) -> IncrementalResult {
    IncrementalResult {
        subsumptions: reasoner.subsumptions().into_iter().collect(),
        inconsistent: reasoner.inconsistent(),
        dropped: 0,
        unresolved: Vec::new(),
    }
}

fn concept_signature(clauses: &[JClause]) -> BTreeSet<String> {
    clauses
        .iter()
        .flat_map(|clause| clause.body.iter().chain(&clause.head))
        .filter_map(|atom| match atom {
            JAtom::Concept { concept, .. } => Some(concept.clone()),
            _ => None,
        })
        .collect()
}

fn concept_signature_from_store(clauses: &[StoredClause]) -> BTreeSet<String> {
    clauses
        .iter()
        .flat_map(|stored| stored.clause.body.iter().chain(&stored.clause.head))
        .filter_map(|atom| match atom {
            JAtom::Concept { concept, .. } => Some(concept.clone()),
            _ => None,
        })
        .collect()
}

fn is_top(name: &str) -> bool {
    name == "owl:Thing" || name == "http://www.w3.org/2002/07/owl#Thing" || name == "\u{22a4}"
}

fn is_bottom(name: &str) -> bool {
    name == "owl:Nothing" || name == "http://www.w3.org/2002/07/owl#Nothing" || name == "\u{22a5}"
}

#[derive(Deserialize)]
#[serde(tag = "op", rename_all = "snake_case", deny_unknown_fields)]
enum Command {
    /// Start or replace the current session at revision 0.
    Init {
        clauses: Vec<JClause>,
        #[serde(default)]
        backend: Option<IncrementalBackend>,
    },
    /// Atomically add normalised clauses to the current session.
    Add {
        clauses: Vec<JClause>,
    },
    /// Atomically remove clauses by the ids returned by init/add.
    Remove {
        clause_ids: Vec<ClauseId>,
    },
    /// Atomically remove and add clauses in one revision.
    Change {
        #[serde(default)]
        remove_clause_ids: Vec<ClauseId>,
        #[serde(default)]
        add_clauses: Vec<JClause>,
    },
    Classify,
    IsSubsumedBy {
        sub: String,
        sup: String,
    },
    Stats,
}

/// Serve one incremental classifier over newline-delimited JSON.
///
/// Command errors are returned as JSON records and do not terminate the
/// stream. A rejected init/add/remove/change leaves any preceding session
/// live. Transport errors and strict-mode refusal are returned from this function.
pub fn run_jsonl_session<R: BufRead, W: Write>(reader: R, mut writer: W) -> std::io::Result<()> {
    // This public serializer is also callable without the guarded CLI.
    if ["KM_CLASSIFICATION_CHECK", "KM_FINITE_COVER_CHECK"].iter()
        .any(|flag| std::env::var(flag).as_deref() == Ok("1"))
    {
        return Err(std::io::Error::new(std::io::ErrorKind::PermissionDenied,
            "Strict classification checking: normalized clauses do not retain the original OWL source; no answer published"));
    }
    let mut session: Option<IncrementalClassifier> = None;
    for line in reader.lines() {
        let line = line?;
        if line.trim().is_empty() {
            continue;
        }
        let response = match serde_json::from_str::<Command>(&line) {
            Ok(command) => handle(command, &mut session),
            Err(error) => error_response("parse", error.to_string()),
        };
        serde_json::to_writer(&mut writer, &response)
            .map_err(|error| std::io::Error::new(std::io::ErrorKind::InvalidData, error))?;
        writer.write_all(b"\n")?;
        writer.flush()?;
    }
    Ok(())
}

fn handle(command: Command, session: &mut Option<IncrementalClassifier>) -> Value {
    match command {
        Command::Init { clauses, backend } => {
            match IncrementalClassifier::new_with_backend(clauses, backend) {
                Ok(classifier) => {
                    let response = json!({
                        "status": "ok",
                        "op": "init",
                        "revision": classifier.revision(),
                        "total_clauses": classifier.clause_count(),
                        "clause_ids": classifier.clause_ids(),
                        "backend": classifier.backend(),
                        "inconsistent": classifier.is_inconsistent(),
                    });
                    *session = Some(classifier);
                    response
                }
                Err(error) => error_response("init", error.to_string()),
            }
        }
        Command::Add { clauses } => match session.as_mut() {
            Some(classifier) => match classifier.add_clauses(clauses) {
                Ok(update) => json!({
                    "status": "ok",
                    "op": "add",
                    "update": update,
                    "inconsistent": classifier.is_inconsistent(),
                }),
                Err(error) => error_response("add", error.to_string()),
            },
            None => no_session("add"),
        },
        Command::Remove { clause_ids } => match session.as_mut() {
            Some(classifier) => match classifier.remove_clauses(&clause_ids) {
                Ok(update) => json!({
                    "status": "ok",
                    "op": "remove",
                    "update": update,
                    "inconsistent": classifier.is_inconsistent(),
                }),
                Err(error) => error_response("remove", error.to_string()),
            },
            None => no_session("remove"),
        },
        Command::Change {
            remove_clause_ids,
            add_clauses,
        } => match session.as_mut() {
            Some(classifier) => match classifier.apply_change(&remove_clause_ids, add_clauses) {
                Ok(update) => json!({
                    "status": "ok",
                    "op": "change",
                    "update": update,
                    "inconsistent": classifier.is_inconsistent(),
                }),
                Err(error) => error_response("change", error.to_string()),
            },
            None => no_session("change"),
        },
        Command::Classify => match session.as_ref() {
            Some(classifier) => json!({
                "status": "ok",
                "op": "classify",
                "revision": classifier.revision(),
                "backend": classifier.backend(),
                "result": classifier.result(),
            }),
            None => no_session("classify"),
        },
        Command::IsSubsumedBy { sub, sup } => match session.as_ref() {
            Some(classifier) => {
                let entailed = classifier.is_subsumed_by(&sub, &sup);
                json!({
                    "status": "ok",
                    "op": "is_subsumed_by",
                    "revision": classifier.revision(),
                    "backend": classifier.backend(),
                    "sub": sub,
                    "sup": sup,
                    "entailed": entailed,
                })
            }
            None => no_session("is_subsumed_by"),
        },
        Command::Stats => match session.as_ref() {
            Some(classifier) => json!({
                "status": "ok",
                "op": "stats",
                "revision": classifier.revision(),
                "total_clauses": classifier.clause_count(),
                "clause_ids": classifier.clause_ids(),
                "backend": classifier.backend(),
                "inconsistent": classifier.is_inconsistent(),
            }),
            None => no_session("stats"),
        },
    }
}

fn no_session(op: &str) -> Value {
    error_response(op, "session is not initialised; send an init command first")
}

fn error_response(op: &str, message: impl Into<String>) -> Value {
    json!({
        "status": "error",
        "op": op,
        "error": message.into(),
    })
}

#[cfg(test)]
mod strict_serialized_publication_tests {
    #[test]
    fn strict_serialized_publication_session_refuses_before_read_and_preserves_mode_off() {
        let _lock = crate::test_env::write();
        let _general = crate::test_env::EnvVar::remove("KM_CLASSIFICATION_CHECK");
        let _cover = crate::test_env::EnvVar::remove("KM_FINITE_COVER_CHECK");
        struct Unreadable;
        impl std::io::Read for Unreadable {
            fn read(&mut self, _: &mut [u8]) -> std::io::Result<usize> { panic!("read before refusal") }
        }
        impl std::io::BufRead for Unreadable {
            fn fill_buf(&mut self) -> std::io::Result<&[u8]> { panic!("read before refusal") }
            fn consume(&mut self, _: usize) { panic!("read before refusal") }
        }
        for flag in ["KM_CLASSIFICATION_CHECK", "KM_FINITE_COVER_CHECK"] {
            let _enabled = crate::test_env::EnvVar::set(flag, "1");
            let mut output = Vec::new();
            let error = super::run_jsonl_session(Unreadable, &mut output).unwrap_err();
            assert_eq!(error.kind(), std::io::ErrorKind::PermissionDenied);
            assert!(error.to_string().contains("no answer published"));
            assert!(output.is_empty());
        }
        let _general_off = crate::test_env::EnvVar::set("KM_CLASSIFICATION_CHECK", "0");
        let _cover_off = crate::test_env::EnvVar::set("KM_FINITE_COVER_CHECK", "0");
        let mut output = Vec::new();
        let input = b"{\"op\":\"init\",\"clauses\":[]}\n{\"op\":\"classify\"}\n";
        super::run_jsonl_session(&input[..], &mut output).unwrap();
        let lines = String::from_utf8(output).unwrap();
        let records: Vec<serde_json::Value> = lines.lines()
            .map(|line| serde_json::from_str(line).unwrap()).collect();
        assert_eq!(records.len(), 2);
        assert!(records.iter().all(|record| record["status"] == "ok"));
        assert_eq!(records[1]["op"], "classify");
    }
}
