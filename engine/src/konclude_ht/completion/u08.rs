//! `completion::u08` — Expansion-rule family, batch 4 (port unit #8 of 36).
//!
//! Faithful port of 10 expansion-rule methods of Konclude
//! `Source/Reasoner/Kernel/Algorithm/CCalculationTableauCompletionTaskHandleAlgorithm.cpp`
//! (manifest `01-completion-methods.md`, "Unit 8", cpp ranges 14102–16259):
//!
//!   * `applyDATATYPEIMPLICATIONRule` / `applyDATARESTRICTIONIMPLICATIONRule`
//!     (datatype value-space trigger implication),
//!   * `applyBOTTOMRule` / `applyANDRule` (the conjunction calculus),
//!   * `applySOMERule` / `applyVALUERule` (existential + value generation),
//!   * `applyFUNCTIONALRule` / `applyATMOSTRule` (functional + at-most merging),
//!   * `applyATLEASTRule` (at-least distinct-successor generation),
//!   * `applyNOMINALRule` (nominal merging / distinctness).
//!
//! KONCLUDE-PORT-NOTE[ownership]: a rule method is a member of
//! `CCalculationTableauCompletionTaskHandleAlgorithm`, so it becomes `&mut self`
//! plus the threaded per-thread context `calc_alg_context: &mut
//! CalculationAlgorithmContextBase` (the C++ `CCalculationAlgorithmContextBase*`).
//! The C++ `CIndividualProcessNode*&` / `CConceptProcessDescriptor*&` out/in-out
//! pointer-references become `&mut NodeId` / `&mut ConProcDescId` (arena ids); a
//! `CConcept*`/`CConceptDescriptor*`/`CDependencyTrackPoint*` field load becomes a
//! `ConceptId`/`ConDescId`/`TrackPointId` resolved through the per-test
//! `ProcessContext` (nodes/descriptors/dependencies) or the static
//! `OntologyArenas` (concepts/roles), per the W3.5 accessor convention:
//!   * `conProDes->getConceptDescriptor()` →
//!     `calc_alg_context.process_context().con_proc_desc(*con_pro_des).get_concept_descriptor()`
//!   * `conDes->getConcept()` →
//!     `calc_alg_context.process_context().con_desc(con_des).get_concept()`
//!   * `concept->getRole()` →
//!     `calc_alg_context.ontology_arenas().concept(concept).get_role()`
//!   * `getProcessingDataBox()->getOntologyTopConcept()` →
//!     `calc_alg_context.processing_data_box().ontology_top_concept()`
//! Sibling rule/queue/dependency methods are `self.<snake_case>(...)` (they land in
//! their own units; the call convention is fixed now).
//!
//! ## Status of the ten methods
//!
//! Four port with FULL faithful bodies — the conjunction + datatype-implication
//! rules, whose only out-of-unit dependencies are sibling factory/queue helpers
//! (`create_and_dependency`, `add_concept_to_individual`,
//! `add_concepts_to_individual`, `addtriggered_value_space_concepts`) and the
//! datatype handler (W6 Cache/handler layer, flagged inline).
//!
//! The other six — SOME / VALUE / FUNCTIONAL / ATMOST / ATLEAST / NOMINAL — are
//! kept `// PORT-PENDING` with a full structural transcription and the exact
//! signature. They are dominated by facilities that have no port yet and cannot be
//! faithfully written without inventing their interfaces:
//!   * the satellite lazy getters `getReapplyConceptLabelSet` /
//!     `getReapplyRoleSuccessorHash` and their iterators (W2-DEFER stubs on
//!     `IndividualProcessNode`),
//!   * the entire merge subsystem (`initializeMergingIndividualNodes`,
//!     `qualifyMergingIndividualNodes`, `mergeMergingIndividualNodes*`,
//!     `getMergedIndividualNodes`, `isIndividualNodesMergeable` — units 12–15),
//!   * the successor-generation / functional-extension machinery
//!     (`createSuccessorIndividual`, `tryExtendFunctionalSuccessorIndividual`,
//!     `createDistinctSuccessorIndividuals`, `createNominalsSuccessorIndividuals` —
//!     units 26/27),
//!   * the backend-cache handler neighbour-visit (`mBackendCacheHandler` — W6
//!     Cache) and the unsatisfiable-cache retrieval strategy (W6 Strategy),
//!   * the clash-exception channel (C++ `throw CCalculationClashProcessingException`
//!     — the rule-layer `[exceptions]` propagation model is not yet established;
//!     `handleTask` in u01 catches one only at the top frame).
//! No logic is dropped: every branch is transcribed in the doc comment so a later
//! reconcile wave fills the body without re-reading the source.

#![allow(dead_code)]
#![allow(unused_variables)]

use super::super::model::substrate::{Cint64, Id, NegLink, INVALID};
use super::super::model::{op, ConceptId, RoleId};
use super::super::process::dependency::BranchTreeNode;
use super::super::process::edge::{DistinctEdge, IndividualLinkEdge};
use super::super::process::node::IndividualProcessNode;
use super::super::process::{
    BranchNodeId, ClashDescId, ConDescId, ConProcDescId, DependencyId, EdgeId, NodeId,
    RestrictionSpecId, SatNodeId, TrackPointId,
};
use super::algorithm::{AtMostMergeBranch, BranchKind, OrBranchPoint};
use super::context::CalculationAlgorithmContextBase;

/// What the NN-rule did at one at-most application (`ht_apply_nn_rule`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum NnRuleOutcome {
    /// Not a nominal node, no blockable candidate, or no candidate that
    /// requires the rule.
    NotApplicable,
    /// The functional arm merged every successor into one nominal.
    Functional,
    /// One merging candidate of a fixed distinct set is to be decided
    /// (section 24): `alternatives` are the `(into, from)` merges into the
    /// mergeable representatives and, with `into` = `NodeId::NONE`, the new
    /// representative; empty means the at-most clash.
    Decide {
        cand: NodeId,
        reps: Vec<NodeId>,
        alternatives: Vec<(NodeId, NodeId)>,
    },
    /// A clash or stop was raised.
    Signalled,
}

/// Estimated bytes per newly materialized distinct-successor individual node
/// (arena `IndividualProcessNode` + `DistinctHash` + label/queue entries).
pub const COMPLETION_BYTES_PER_NODE: u64 = 16_384;

/// Estimated bytes per role-successor link (`IndividualLinkEdge` +
/// `ConnectionSuccessorSet` + `Vec` growth overhead).
pub const COMPLETION_BYTES_PER_ROLE_LINK: u64 = 2_000;

/// Estimated bytes per member in a shared `DistinctGroup` (`Arc<[Cint64]>` +
/// per-node `DistinctGroupView`).
pub const COMPLETION_BYTES_PER_COMPACT_DISTINCT_MEMBER: u64 = 72;

/// Estimated bytes per explicit pairwise `DistinctEdge` (arena entry +
/// both endpoint `DistinctHash` map entries + `Vec` doubling virtual headroom).
pub const COMPLETION_BYTES_PER_EXPLICIT_DISTINCT_EDGE: u64 = 560;

/// Estimated bytes per live DISTINCT node per open COW branch epoch: a merge
/// epoch journals the successor tables of the counted node, whose size is the
/// number of its distinct successors.
pub const COMPLETION_BYTES_PER_EPOCH_NODE: u64 = 96;

/// Fixed bytes per open COW branch epoch: the `ProcessingDataBox` value and
/// the chunk of the node vector (256 ids) the branch writes to.
pub const COMPLETION_BYTES_PER_EPOCH: u64 = 8_192;

/// Estimated bytes held by `depth` open branch epochs. The snapshots share the
/// node vector (`NodeVectorSide`: one 8-byte handle per 256 nodes is copied),
/// so ordinary nodes cost next to nothing; charging every live node as if it
/// were copied refused graphs with a few counted pairs, many ordinary nodes
/// and deep disjunctive branching (Uberon) at a small fraction of the budget.
pub fn estimate_branch_epoch_bytes(depth: u64, live_distinct_nodes: u64, live_nodes: u64) -> u64 {
    let per_epoch = live_distinct_nodes
        .saturating_mul(COMPLETION_BYTES_PER_EPOCH_NODE)
        .saturating_add(live_nodes / 32)
        .saturating_add(COMPLETION_BYTES_PER_EPOCH);
    depth.saturating_mul(per_epoch)
}

/// Estimate the memory cost (in bytes) of one completion distinct-successor
/// expansion: returns `(role_links, explicit_distinct_edges, estimated_bytes)`.
pub fn estimate_completion_distinct_successor_cost(
    cardinality: Cint64,
    role_link_count: usize,
    use_compact_groups: bool,
) -> (u64, u64, u64) {
    if cardinality <= 0 {
        return (0, 0, 0);
    }
    let n = cardinality as u64;
    let k = (role_link_count.max(1)) as u64;
    let role_links = n.saturating_mul(k);
    let node_bytes = n.saturating_mul(COMPLETION_BYTES_PER_NODE);
    let link_bytes = role_links.saturating_mul(COMPLETION_BYTES_PER_ROLE_LINK);
    let (explicit_edges, distinct_bytes) = if use_compact_groups && n >= 128 {
        (0, n.saturating_mul(COMPLETION_BYTES_PER_COMPACT_DISTINCT_MEMBER))
    } else if n >= 2 {
        let edges = ((u128::from(n) * u128::from(n - 1)) / 2).min(u128::from(u64::MAX)) as u64;
        (
            edges,
            edges.saturating_mul(COMPLETION_BYTES_PER_EXPLICIT_DISTINCT_EDGE),
        )
    } else {
        (0, 0)
    };
    let estimated_bytes = node_bytes
        .saturating_add(link_bytes)
        .saturating_add(distinct_bytes);
    (role_links, explicit_edges, estimated_bytes)
}

/// A search is watched from the point where its branch estimate reaches this
/// share of the budget (one sixteenth: 416 MiB of the default 6.5 GiB).
const BRANCH_MEMORY_WATCH_SHARE: u64 = 16;

/// Resident memory of the process when the branches of a search became worth
/// watching. The growth since then is what its branches really take.
///
/// Resident memory can be read on Linux only. On macOS and Windows no watch
/// exists and the estimate of `branch_epoch_within_budget` decides alone, so
/// a search can be refused there although its real memory is small.
#[derive(Debug, Clone)]
pub(super) struct BranchMemoryWatch {
    /// Branch depth at the baseline; a search that returns above it starts anew.
    depth: u64,
    /// Resident memory at the baseline.
    resident_bytes: u64,
    /// Upper bound of what the branches took before the baseline.
    earlier_bytes: u64,
    /// The estimate at which the next reading is due.
    next_reading: u64,
}

impl BranchMemoryWatch {
    /// `Some(bytes)` when the real memory passes the budget. A reading costs
    /// microseconds; the next one is due when the estimate has grown by a
    /// tenth. The growth until then is counted now.
    fn over_budget(&mut self, estimated_bytes: u64, budget_bytes: u64) -> Option<u64> {
        if estimated_bytes < self.next_reading {
            return None;
        }
        self.next_reading = estimated_bytes.saturating_add(estimated_bytes / 10);
        // Read once before, so it is readable; count a failure as over budget.
        let Some(kib) = crate::mem::current_rss_kib() else {
            return Some(estimated_bytes);
        };
        let resident = kib.saturating_mul(1024);
        let grown = resident.saturating_sub(self.resident_bytes).saturating_add(self.earlier_bytes);
        if super::bridge_progress_enabled() {
            eprintln!(
                "BRIDGE-BRANCH-MEMORY estimated={} grown={} resident={} MiB",
                crate::mem::bytes_to_mib_ceil(estimated_bytes),
                crate::mem::bytes_to_mib_ceil(grown),
                crate::mem::bytes_to_mib_ceil(resident),
            );
        }
        branch_memory_over_budget(
            resident,
            grown,
            budget_bytes,
            crate::mem::process_memory_limit_bytes(),
            super::super::bridge::running_classifications() > 1,
        )
    }
}

/// The decision of [`BranchMemoryWatch::over_budget`] on given readings.
/// `grown` belongs to this search only when no other one runs in the process;
/// with several, a search stops only when the process nears its own limit.
fn branch_memory_over_budget(
    resident: u64,
    grown: u64,
    budget: u64,
    process_limit: Option<u64>,
    shared: bool,
) -> Option<u64> {
    if process_limit.is_some_and(|limit| resident >= limit / 10 * 7) {
        return Some(resident);
    }
    let expected = grown.saturating_add(grown / 10);
    (!shared && expected > budget).then_some(grown)
}

impl super::algorithm::CompletionTaskHandleAlgorithm {
    /// Cost-based pre-allocation guard for `apply_atleast_rule` /
    /// `ht_create_distinct_successors`. Estimates the memory of THIS expansion
    /// (nodes + `cardinality * role_linker.len()` role links + compact or
    /// explicit distinctness evidence) plus the distinct-successor state
    /// currently live in THIS probe (never accumulated across independent
    /// probes; truncated on backtracking). Refuses cleanly via `raise_stop`
    /// before allocating if the estimate exceeds the process memory budget.
    fn completion_distinct_successor_within_budget(
        &mut self,
        cardinality: Cint64,
        role_link_count: usize,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        if cardinality <= 1 {
            return true;
        }
        let use_compact = super::compact_distinct_groups_enabled();
        let (role_links, explicit_edges, expansion_bytes) =
            estimate_completion_distinct_successor_cost(cardinality, role_link_count, use_compact);

        // Live cardinality-created state in THIS single probe only (the
        // transient arenas reset to 0 between independent probes and roll back
        // on `pop_epoch`). Ordinary existential nodes do not allocate
        // `DistinctHash`es, so weighting by `distinct_hash_count` bounds depth-2
        // nested cardinality fan-out (e.g. `4096 -> 4096`) without penalizing
        // large existential-only ontologies.
        let pc = calc_alg_context.process_context();
        let live_distinct_nodes = pc.distinct_hash_count() as u64;
        let live_explicit_edges = pc.distinct_edges().len() as u64;
        let live_bytes = live_distinct_nodes
            .saturating_mul(COMPLETION_BYTES_PER_NODE + COMPLETION_BYTES_PER_ROLE_LINK)
            .saturating_add(
                live_explicit_edges.saturating_mul(COMPLETION_BYTES_PER_EXPLICIT_DISTINCT_EDGE),
            );

        let total_bytes = live_bytes.saturating_add(expansion_bytes);
        let budget_bytes = crate::mem::expansion_memory_budget_bytes();
        if total_bytes > budget_bytes {
            let total_mib = crate::mem::bytes_to_mib_ceil(total_bytes);
            let exp_mib = crate::mem::bytes_to_mib_ceil(expansion_bytes);
            let budget_mib = crate::mem::bytes_to_mib_ceil(budget_bytes);
            let distinct_desc = if use_compact && cardinality >= 128 {
                format!("compact distinct group of {cardinality}")
            } else {
                format!("{explicit_edges} explicit distinct edges")
            };
            super::super::bridge::note_bridge_defer(format!(
                "cardinality {cardinality} in completion at-least expansion ({role_links} role links, {distinct_desc}, live distinct nodes {live_distinct_nodes}; estimated {total_mib} MiB, this expansion {exp_mib} MiB) exceeds memory budget of {budget_mib} MiB ({budget_bytes} bytes)"
            ));
            self.completeness_poisoned = true;
            calc_alg_context.raise_stop(false);
            return false;
        }
        true
    }

    /// Guard before pushing a COW branch epoch (`databox_epoch_stack` clone)
    /// when many cardinality-created distinct successors are live in this
    /// probe (`>= 128`). Prevents `O(n^2)` memory blow-up when each of `n`
    /// distinct successors opens a nested branch epoch (e.g. `SubClassOf(≤20000
    /// r.⊤, A)`). Inert on ontologies without large live cardinality graphs.
    ///
    /// The estimate charges every open epoch for every live node. An epoch
    /// shares what it does not change, so for `≤n r.⊤` on the left this is two
    /// to three times the real memory; other searches need more than the
    /// estimate (OBO xpo: 10 GiB grown, 6.5 estimated). The estimate therefore
    /// only decides WHEN to look: past the budget the real memory decides
    /// (`BranchMemoryWatch`).
    pub(super) fn branch_epoch_within_budget(
        &mut self,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        let pc = calc_alg_context.process_context();
        let next_depth = (calc_alg_context.databox_epoch_stack.len() + 1) as u64;
        let live_nodes = pc.node_count() as u64;
        let epoch_bytes = next_depth
            .saturating_mul(live_nodes)
            .saturating_mul(COMPLETION_BYTES_PER_EPOCH_NODE);
        let budget_bytes = crate::mem::expansion_memory_budget_bytes();
        // The branches opened before the distinct successors exist count as
        // well, so the baseline is taken without regard to their number.
        if epoch_bytes < budget_bytes / BRANCH_MEMORY_WATCH_SHARE {
            self.branch_memory_watch = None;
        } else if self
            .branch_memory_watch
            .as_ref()
            .is_none_or(|watch| next_depth < watch.depth)
        {
            self.branch_memory_watch = crate::mem::current_rss_kib().map(|kib| BranchMemoryWatch {
                depth: next_depth,
                resident_bytes: kib.saturating_mul(1024),
                earlier_bytes: epoch_bytes.min(budget_bytes / BRANCH_MEMORY_WATCH_SHARE),
                next_reading: 0,
            });
        }
        let live_distinct_nodes = pc.distinct_hash_count() as u64;
        if live_distinct_nodes < 128 {
            return true;
        }
        let live_explicit_edges = pc.distinct_edges().len() as u64;
        let distinct_bytes = live_distinct_nodes
            .saturating_mul(COMPLETION_BYTES_PER_NODE + COMPLETION_BYTES_PER_ROLE_LINK)
            .saturating_add(
                live_explicit_edges.saturating_mul(COMPLETION_BYTES_PER_EXPLICIT_DISTINCT_EDGE),
            );
        let total_bytes = epoch_bytes.saturating_add(distinct_bytes);
        if total_bytes <= budget_bytes {
            return true;
        }
        let measured = match self.branch_memory_watch.as_mut() {
            Some(watch) => match watch.over_budget(total_bytes, budget_bytes) {
                None => return true,
                Some(measured) => format!(", measured {} MiB", crate::mem::bytes_to_mib_ceil(measured)),
            },
            // No measurement on this system: the estimate decides.
            None => String::new(),
        };
        let total_mib = crate::mem::bytes_to_mib_ceil(total_bytes);
        let budget_mib = crate::mem::bytes_to_mib_ceil(budget_bytes);
        super::super::bridge::note_bridge_defer(format!(
            "cardinality branching with {live_distinct_nodes} live distinct successors at epoch depth {next_depth} ({live_nodes} live nodes; estimated {total_mib} MiB{measured}) exceeds memory budget of {budget_mib} MiB ({budget_bytes} bytes)"
        ));
        self.branch_memory_stopped = true;
        self.completeness_poisoned = true;
        calc_alg_context.raise_stop(false);
        false
    }
    // =======================================================================
    // Datatype value-space implication rules (cpp 14102–14135).
    //
    // Both forward to the datatype handler (W6 Cache/handler layer) and, if it
    // produced triggered value-space concepts, hand them to
    // `addtriggered_value_space_concepts`. Ported faithfully; the handler call
    // itself is the only `// W6-DEFER[api]` site.
    // =======================================================================

    /// Port of `CCalculationTableauCompletionTaskHandleAlgorithm::applyDATATYPEIMPLICATIONRule`.
    pub fn apply_datatype_implication_rule(
        &mut self,
        process_indi: &mut NodeId,
        con_pro_des: &mut ConProcDescId,
        negate: bool,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        let con_des: ConDescId = calc_alg_context
            .process_context()
            .con_proc_desc(*con_pro_des)
            .get_concept_descriptor();
        let concept: ConceptId = calc_alg_context
            .process_context()
            .con_desc(con_des)
            .get_concept();
        let datatype: Cint64 = calc_alg_context
            .ontology_arenas()
            .concept(concept)
            .get_datatype();
        if datatype != INVALID {
            let dep_track_point: TrackPointId = calc_alg_context
                .process_context()
                .con_proc_desc(*con_pro_des)
                .get_dependency_track_point();
            // triggerConcept = concept->getOperandList()->getData() (head operand).
            let trigger_concept: ConceptId = calc_alg_context
                .ontology_arenas()
                .concept(concept)
                .get_operand_list()[0]
                .target;
            let mut triggered_concepts: ConDescId = Id::NONE;
            if self.datatype_handler != Id::NONE && self.conf_datatype_reasoning {
                // W6-DEFER[api]: mDatatypeHandler->triggerDatatypeConcept(processIndi, datatype,
                // negate, depTrackPoint, triggerConcept, triggeredConcepts, calcAlgContext)
                // — CDatatypeIndividualProcessNodeHandler is the W6 datatype/value-space
                // subsystem; `triggered_concepts` stays NONE until it is ported.
                let _ = (datatype, negate, dep_track_point, trigger_concept);
                if triggered_concepts != Id::NONE {
                    self.addtriggered_value_space_concepts(
                        *process_indi,
                        triggered_concepts,
                        calc_alg_context,
                    );
                }
            }
        }
    }

    /// Port of `CCalculationTableauCompletionTaskHandleAlgorithm::applyDATARESTRICTIONIMPLICATIONRule`.
    pub fn apply_data_restriction_implication_rule(
        &mut self,
        process_indi: &mut NodeId,
        con_pro_des: &mut ConProcDescId,
        negate: bool,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        let con_des: ConDescId = calc_alg_context
            .process_context()
            .con_proc_desc(*con_pro_des)
            .get_concept_descriptor();
        let concept: ConceptId = calc_alg_context
            .process_context()
            .con_desc(con_des)
            .get_concept();
        let dep_track_point: TrackPointId = calc_alg_context
            .process_context()
            .con_proc_desc(*con_pro_des)
            .get_dependency_track_point();
        // triggerConcept = concept->getOperandList()->getData() (head operand).
        let trigger_concept: ConceptId = calc_alg_context
            .ontology_arenas()
            .concept(concept)
            .get_operand_list()[0]
            .target;
        let mut triggered_concepts: ConDescId = Id::NONE;
        if self.datatype_handler != Id::NONE && self.conf_datatype_reasoning {
            // W6-DEFER[api]: mDatatypeHandler->triggerDataRestrictionConcept(processIndi, concept,
            // negate, depTrackPoint, triggerConcept, triggeredConcepts, calcAlgContext)
            // — W6 datatype/value-space subsystem; `triggered_concepts` stays NONE.
            let _ = (concept, negate, dep_track_point, trigger_concept);
            if triggered_concepts != Id::NONE {
                self.addtriggered_value_space_concepts(
                    *process_indi,
                    triggered_concepts,
                    calc_alg_context,
                );
            }
        }
    }

    // =======================================================================
    // Conjunction calculus (cpp 14138–14171).
    // =======================================================================

    /// Port of `CCalculationTableauCompletionTaskHandleAlgorithm::applyBOTTOMRule`.
    ///
    /// Adds the NEGATED top concept (⊤ negated ≡ ⊥) under a fresh AND dependency:
    /// the bottom rule fires when a node carries ⊥, forcing the (negated) top.
    pub fn apply_bottom_rule(
        &mut self,
        process_indi: &mut NodeId,
        con_pro_des: &mut ConProcDescId,
        negate: bool,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        self.applied_and_rule_count += 1;
        // W3-DEFER[macro]: STATINC(ANDRULEAPPLICATIONCOUNT, calc_alg_context)
        let con_des: ConDescId = calc_alg_context
            .process_context()
            .con_proc_desc(*con_pro_des)
            .get_concept_descriptor();
        let concept: ConceptId = calc_alg_context
            .process_context()
            .con_desc(con_des)
            .get_concept();
        let dep_track_point: TrackPointId = calc_alg_context
            .process_context()
            .con_proc_desc(*con_pro_des)
            .get_dependency_track_point();

        let top_concept: ConceptId = calc_alg_context
            .processing_data_box()
            .ontology_top_concept();

        // create dependency
        let mut next_dep_track_point: TrackPointId = Id::NONE;
        let _and_dep_node = self.create_and_dependency(
            &mut next_dep_track_point,
            process_indi,
            con_des,
            dep_track_point,
            calc_alg_context,
        );

        self.add_concept_to_individual(
            top_concept,
            true,
            process_indi,
            next_dep_track_point,
            true,
            false,
            calc_alg_context,
        );
    }

    /// Port of `CCalculationTableauCompletionTaskHandleAlgorithm::applyANDRule`.
    pub fn apply_and_rule(
        &mut self,
        process_indi: &mut NodeId,
        con_pro_des: &mut ConProcDescId,
        negate: bool,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        self.applied_and_rule_count += 1;
        // W3-DEFER[macro]: STATINC(ANDRULEAPPLICATIONCOUNT, calc_alg_context)
        let con_des: ConDescId = calc_alg_context
            .process_context()
            .con_proc_desc(*con_pro_des)
            .get_concept_descriptor();
        let concept: ConceptId = calc_alg_context
            .process_context()
            .con_desc(con_des)
            .get_concept();
        let concept_negation: bool = negate;
        let dep_track_point: TrackPointId = calc_alg_context
            .process_context()
            .con_proc_desc(*con_pro_des)
            .get_dependency_track_point();

        // create dependency
        let mut next_dep_track_point: TrackPointId = Id::NONE;
        let _and_dep_node = self.create_and_dependency(
            &mut next_dep_track_point,
            process_indi,
            con_des,
            dep_track_point,
            calc_alg_context,
        );

        // KONCLUDE-PORT-NOTE[ownership]: C++ passes the operand `CSortedNegLinker*`
        // directly; the operand list lives in the (ctx-owned) concept arena, so the
        // borrow is collected to an owned `Vec<NegLink<ConceptId>>` before the
        // `&mut self`/`&mut ctx` call. Contents and order are identical.
        let op_con_linker_it: Vec<NegLink<ConceptId>> = calc_alg_context
            .ontology_arenas()
            .concept(concept)
            .get_operand_list()
            .to_vec();
        if let Some(watch_tag) = super::bridge_watch_tag() {
            if op_con_linker_it.iter().any(|link| {
                calc_alg_context
                    .ontology_arenas()
                    .concept(link.target)
                    .get_concept_tag()
                    == watch_tag
                    && !(link.negated ^ concept_negation)
            }) {
                let operands: Vec<(Cint64, bool)> = op_con_linker_it
                    .iter()
                    .map(|link| {
                        (
                            calc_alg_context
                                .ontology_arenas()
                                .concept(link.target)
                                .get_concept_tag(),
                            link.negated,
                        )
                    })
                    .collect();
                eprintln!(
                    "WATCH-AND-OPERAND tag={} node={} parent={} parent-op={} negate={} operands={:?}",
                    watch_tag,
                    calc_alg_context
                        .process_context()
                        .node(*process_indi)
                        .individual_node_id(),
                    calc_alg_context
                        .ontology_arenas()
                        .concept(concept)
                        .get_concept_tag(),
                    calc_alg_context
                        .ontology_arenas()
                        .concept(concept)
                        .get_operator_code(),
                    concept_negation,
                    operands,
                );
            }
        }

        self.add_concepts_to_individual(
            &op_con_linker_it,
            concept_negation,
            process_indi,
            next_dep_track_point,
            true,
            false,
            None,
            calc_alg_context,
        );
    }

    // =======================================================================
    // Existential / value generation (cpp 14215–14685).
    // =======================================================================

    /// Port of `CCalculationTableauCompletionTaskHandleAlgorithm::applySOMERule`.
    ///
    /// PORT-PENDING: the ∃-rule. Faithful structure (cpp 14215–14402):
    /// ```text
    /// conDes=conProDes->getConceptDescriptor(); concept=conDes->getConcept(); role=concept->getRole()
    /// depTrackPoint=conProDes->getDependencyTrackPoint(); conceptOpLinker=concept->getOperandList()
    /// saturationNode = getCreationSuccessorSaturationNode(processIndi, conDes, ...)
    /// // (1) BACKEND-CACHE neighbour reuse:
    /// backendSyncData = processIndi->getIndividualBackendCacheSynchronisationData(false)
    /// if backendSyncData && backendSyncData->getAssocitaionData():
    ///   neighbourVisitLimit = (saturationNode incomplete/insufficient) ? 5 : 1
    ///   mBackendCacheHandler->visitNeighbourIndividualIdsForRole(assoc, role, lambda{
    ///       if !nondeterministic: neighbourAssData=getIndividualAssociationData(id);
    ///         contained = all opConcepts present in neighbour FULL_CONCEPT_SET_LABEL;
    ///         if contained: hasAppropriateNeighbourIndividual=true }, true, ...)
    ///   if hasAppropriateNeighbourIndividual:
    ///       markIndividualNodeBackendNonConceptSetRelatedProcessing(processIndi);
    ///       markIndividualNodeBackendNonConceptSetNeighbourLabelRelatedProcessingForDisjointRoles(processIndi, role);
    ///       return
    /// // (2) VALUE shortcut for a single nominal operand:
    /// if !conceptOpLinker->hasNext():
    ///   if (!conceptOpLinker->isNegated()^negate) || (saturationNode && saturationNode->hasNominalIntegrated()):
    ///     nominalConcept=conceptOpLinker->getData()
    ///     if nominalConcept->getOperatorCode()==CCNOMINAL || saturationNode->hasNominalIntegrated():
    ///       indi=nominalConcept->getNominalIndividual(); saturationIntegrateNominal=false
    ///       if !CCNOMINAL && saturationNode->hasNominalIntegrated(): indi=saturationNode->getIntegratedNominalIndividual(); saturationIntegrateNominal=true
    ///       mark…NonConceptSetRelatedProcessing(processIndi)
    ///       locNominalIndi=getLocalizedForcedBackendInitializedNominalIndividualNode(indi->getIndividualID())
    ///       mark…NonConceptSetRelatedAndNeighbourLabelRelatedProcessing(locNominalIndi); mark…ForDisjointRoles(processIndi, role)
    ///       locNominalNodeConSet=locNominalIndi->getReapplyConceptLabelSet(true); nominalConcept=indi->getIndividualNominalConcept()
    ///       if indi->getIndividualID()!=locNominalIndi->getIndividualNodeID(): locNominalNodeConSet->getConceptDescriptor(nominalConcept, nominalConDes, nominalConDepTrackPoint)
    ///       if !hasIndividualsLink(processIndi, locNominalIndi, role, true):
    ///         hasAppropriateNominalConnection = checkBackendCachedNominalConnection(processIndi, role, indi->getIndividualID(), depTrackPoint)
    ///         if !hasAppropriateNominalConnection:
    ///           valueDepNode=createVALUEDependency(nextDepTrackPoint, processIndi, conDes, depTrackPoint, nominalConDepTrackPoint)
    ///           if saturationIntegrateNominal && !locNominalIndi->getReapplyConceptLabelSet(false)->containsConcept(opData, opNeg^negate): addConceptsToIndividual(conceptOpLinker, negate, locNominalIndi, nextDepTrackPoint, true, true, null)
    ///           createNewIndividualsLinksReapplyed(processIndi, locNominalIndi, role->getIndirectSuperRoleList(), role, nextDepTrackPoint, true)
    ///           if !processIndi->isNominalIndividualNode(): propagateIndividualNodeNominalConnectionStatusToAncestors(processIndi, locNominalIndi)
    ///           propagateIndividualNodeModified(locNominalIndi); addIndividualToProcessingQueue(locNominalIndi)
    ///       else if saturationIntegrateNominal && !contains: createVALUEDependency(...); addConceptsToIndividual(conceptOpLinker, negate, locNominalIndi, nextDepTrackPoint, true, true, null)
    ///       return
    /// // (3) general ∃ successor:
    /// alreadyExistSuitableSuccessor = getRoleSuccessorWithConcepts(processIndi, role, conceptOpLinker, negate)
    /// if !alreadyExistSuitableSuccessor:
    ///   if mConfSatExpCachedSuccAbsorp && processIndi->hasPartialProcessingRestrictionFlags(PRFSATISFIABLECACHED|PRFSIGNATUREBLOCKINGCACHED|PRFCOMPLETIONGRAPHCACHED|PRFSATURATIONSUCCESSORCREATIONBLOCKINGCACHED):
    ///     if isGeneratingConceptSatisfiableCachedAbsorpable(processIndi, conDes): return addSatisfiableCachedAbsorbedGeneratingConcept(conDes, processIndi, depTrackPoint)
    ///   ++mAppliedSOMERuleCount
    ///   if getUsedUnsatisfiableCacheRetrievalStrategy()->testUnsatisfiableCacheForSuccessorGeneration(conProDes, processIndi): testIndividualNodeUnsatisfiableCached(processIndi)
    ///   succIndi = tryExtendFunctionalSuccessorIndividual(processIndi, conDes, role->getIndirectSuperRoleList(), role, conceptOpLinker, negate, depTrackPoint, saturationNode)
    ///   if !succIndi: succIndi = createSuccessorIndividual(...); if processIndi nominal && level<=0: succIndi->setExtendedQueueProcessing(true)
    ///   if processIndi->isIndividualAncestor(succIndi):   // backward dependency
    ///     if mConfSatExpCachedSuccAbsorp && flags: reapplySatisfiableCachedAbsorbedGeneratingConcepts(processIndi)
    ///     newBackwardDepLinker=CXLinker(processIndi); succIndi->addSuccessorIndividualNodeBackwardDependencyLinker(...); processIndi->setBackwardDependencyToAncestorIndividualNode(true)
    ///     if succIndi->hasPartialProcessingRestrictionFlags(PRFSUCCESSORNOMINALCONNECTION) && !processIndi nominal: propagateIndividualNodeNominalConnectionStatusToAncestors(processIndi, succIndi)
    ///   addIndividualToProcessingQueue(succIndi)
    ///   if mConfAnywhereBlockingSomeInitializationHashing: addIndividualNodeCandidateForConcept(succIndi, conceptOpLinker, negate)
    /// else:   // suitable successor already exists — backward dependency only
    ///   if processIndi->isIndividualAncestor(alreadyExistSuitableSuccessor):
    ///     locAncestorIndiNode=getLocalizedIndividual(alreadyExistSuitableSuccessor, false); newBackwardDepLinker=CXLinker(processIndi)
    ///     locAncestorIndiNode->addSuccessorIndividualNodeBackwardDependencyLinker(...); processIndi->setBackwardDependencyToAncestorIndividualNode(true)
    ///     if locAncestorIndiNode->hasPartialProcessingRestrictionFlags(PRFSUCCESSORNOMINALCONNECTION) && !processIndi nominal: propagateIndividualNodeNominalConnectionStatusToAncestors(processIndi, locAncestorIndiNode)
    /// ```
    pub fn apply_some_rule(
        &mut self,
        process_indi: &mut NodeId,
        con_pro_des: &mut ConProcDescId,
        negate: bool,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        // W3-DEFER[macro]: STATINC(SOMERULEAPPLICATIONCOUNT, calc_alg_context)
        // Prelude (cpp 14215–14219). The read heads resolve live against the arenas.
        let con_des: ConDescId = calc_alg_context
            .process_context()
            .con_proc_desc(*con_pro_des)
            .get_concept_descriptor();
        let concept: ConceptId = calc_alg_context
            .process_context()
            .con_desc(con_des)
            .get_concept();
        let role: RoleId = calc_alg_context
            .ontology_arenas()
            .concept(concept)
            .get_role();
        let dep_track_point: TrackPointId = calc_alg_context
            .process_context()
            .con_proc_desc(*con_pro_des)
            .get_dependency_track_point();
        // conceptOpLinker = concept->getOperandList()  (the ∃ qualifier operands C).
        let concept_op_linker: Vec<NegLink<ConceptId>> = calc_alg_context
            .ontology_arenas()
            .concept(concept)
            .get_operand_list()
            .to_vec();

        // saturationNode = getCreationSuccessorSaturationNode(processIndi, conDes)
        // (cpp 14224). KONCLUDE-PORT-NOTE[reduced]: unconditional in C++ (a pure
        // lookup that returns null without installed reference linkings); gated on
        // the two consuming confs here so the non-saturation default path stays
        // untouched byte-for-byte.
        let mut saturation_node: SatNodeId = if self.conf_expand_created_successors_from_saturation
            || self.conf_caching_blocking_from_saturation
        {
            let mut pi = *process_indi;
            self.get_creation_successor_saturation_node(&mut pi, con_des, calc_alg_context)
        } else {
            Id::NONE
        };

        // (1) backend-cache neighbour reuse + (2) the single-nominal VALUE shortcut
        // (cpp 14220–14379) stay W3-DEFER: they need the backend-cache handler / the
        // nominal-localisation subsystem, neither ported. The general ∃ successor
        // generation — the part that makes this a hypertableau — follows.

        // (3) general ∃ successor (cpp 14380–14402):
        //   alreadyExistSuitableSuccessor = getRoleSuccessorWithConcepts(processIndi, role, conceptOpLinker, negate)
        let already_exist: NodeId = self.ht_role_successor_with_concepts(
            *process_indi,
            role,
            &concept_op_linker,
            negate,
            calc_alg_context,
        );
        if already_exist == NodeId::NONE {
            // Satisfiable-cached successor absorption (cpp 14340–14345): on a node
            // whose successors are certified by a cache — here saturation-node
            // caching via PRF_SATURATIONSUCCESSORCREATIONBLOCKINGCACHED — the
            // generating ∃ is recorded on the absorbed-generating linker instead
            // of creating a successor; the caching-loss reactivation (u21
            // detect_individual_node_saturation_cached) re-fires it.
            let cache_flags = IndividualProcessNode::PRF_SATISFIABLECACHED
                | IndividualProcessNode::PRF_SIGNATUREBLOCKINGCACHED
                | IndividualProcessNode::PRF_COMPLETIONGRAPHCACHED
                | IndividualProcessNode::PRF_SATURATIONSUCCESSORCREATIONBLOCKINGCACHED;
            let has_successor_cache = calc_alg_context
                .process_context()
                .node(*process_indi)
                .has_partial_processing_restriction_flags(cache_flags);
            // KM-BRIDGE read-off (Stage 7): separate the three ways this gate can
            // fail. `some_rule_on_saturation_blocked_count` counts arrivals here
            // on a node that IS saturation-blocked — if it stays 0 while
            // `saturation_cache_establish_count` is in the millions, the blocks
            // never reach a generating-concept use site at all; if it tracks the
            // establishes while `absorbed` stays 0, the flag mask or the
            // absorbable predicate is what rejects them.
            if calc_alg_context
                .process_context()
                .node(*process_indi)
                .has_partial_processing_restriction_flags(
                    IndividualProcessNode::PRF_SATURATIONBLOCKINGCACHED,
                )
            {
                self.some_rule_on_saturation_blocked_count += 1;
            }
            // The gate itself is unchanged (cpp 14390): the absorbable predicate
            // is still evaluated ONLY behind `conf_sat_exp_cached_succ_absorp &&
            // has_successor_cache`, so the uncoupled path is byte-for-byte as
            // before; only the residual is now counted.
            // `∃R.{a}` takes Konclude's VALUE shortcut (cpp 14316-14380) and
            // never reaches this absorption (docs/HYBRID-CB-HT.md section 23).
            let cache_absorbable = self.conf_sat_exp_cached_succ_absorp
                && has_successor_cache
                && !super::satexp_absorb::some_is_value_shortcut(
                    calc_alg_context.ontology_arenas(),
                    &concept_op_linker,
                    negate,
                )
                && self.is_generating_concept_satisfiable_cached_absorpable(
                    process_indi,
                    con_des,
                    calc_alg_context,
                );
            if self.conf_sat_exp_cached_succ_absorp && has_successor_cache && !cache_absorbable {
                self.some_rule_succ_block_not_absorbable_count += 1;
            }
            if super::sat_absorb_debug_enabled()
                && calc_alg_context.process_context().node_count() <= 20
            {
                eprintln!(
                    "SAT-ABSORB-CHECK parent={} concept-tag={} role-tag={} fillers={:?} flags={:#x} enabled={} cached={} absorbable={}",
                    calc_alg_context
                        .process_context()
                        .node(*process_indi)
                        .individual_node_id(),
                    calc_alg_context
                        .ontology_arenas()
                        .concept(concept)
                        .get_concept_tag(),
                    calc_alg_context.ontology_arenas().role(role).get_role_tag(),
                    concept_op_linker
                        .iter()
                        .map(|operand| (
                            calc_alg_context
                                .ontology_arenas()
                                .concept(operand.target)
                                .get_concept_tag(),
                            operand.negated ^ negate,
                        ))
                        .collect::<Vec<_>>(),
                    calc_alg_context
                        .process_context()
                        .node(*process_indi)
                        .processing_restriction_flags(),
                    self.conf_sat_exp_cached_succ_absorp,
                    has_successor_cache,
                    cache_absorbable,
                );
            }
            if cache_absorbable {
                self.saturation_cached_absorbed_generating_count += 1; // STATINC(SATCACHEDABSORBEDGENERATINGCONCEPTSCOUNT)
                self.add_satisfiable_cached_absorbed_generating_concept(
                    con_des,
                    *process_indi,
                    dep_track_point,
                    calc_alg_context,
                );
                return;
            }
            if self.ht_atleast_fast_clash_check(
                process_indi,
                con_des,
                dep_track_point,
                role,
                &concept_op_linker,
                1,
                negate,
                calc_alg_context,
            ) {
                return;
            }
            self.applied_some_rule_count += 1;
            // Unsat-cache probe before generating the new role successor (cpp
            // 14351: `testUnsatisfiableCacheForSuccessorGeneration` is
            // constant-true in the generative strategy). A hit clashes the
            // parent and ABORTS the generation (Konclude throws out of the
            // rule here). Pending-gated: `raise_clash` overwrites the signal.
            if !calc_alg_context.has_pending_signal() {
                self.test_individual_node_unsatisfiable_cached(*process_indi, calc_alg_context);
                if calc_alg_context.has_pending_signal() {
                    return;
                }
            }
            // KM_BRIDGE_SEARCH_LOG: every ∃ successor CREATE with the parent,
            // filler, and the labels of the parent's EXISTING same-role
            // successors — why did the already-exists check miss them (the
            // COW duplicate-generation hunt, memory cont-12+).
            if super::bridge_search_log_enabled() {
                let filler_tags: Vec<i64> = concept_op_linker
                    .iter()
                    .map(|nl| {
                        calc_alg_context
                            .ontology_arenas()
                            .concept(nl.target)
                            .get_concept_tag()
                    })
                    .collect();
                let existing: Vec<String> = self
                    .ht_role_successor_links(*process_indi, role, calc_alg_context)
                    .iter()
                    .map(|&(_, n)| {
                        let pc = calc_alg_context.process_context();
                        let ls = pc.node(n).use_reapply_con_label_set;
                        let mut v: Vec<i64> = if ls.is_some() {
                            pc.label_set(ls)
                                .concept_des_dep_map
                                .iter()
                                .filter_map(|(t, d)| {
                                    if d.concept_descriptor.is_none() {
                                        None
                                    } else if pc.con_desc(d.concept_descriptor).is_negated() {
                                        None
                                    } else {
                                        Some(*t)
                                    }
                                })
                                .collect()
                        } else {
                            Vec::new()
                        };
                        v.sort_unstable();
                        format!("n{}:{:?}", n.index(), v)
                    })
                    .collect();
                let m = format!(
                    "CREATE parent={} role={} filler={:?} nodes_len={} existing: {}",
                    process_indi.index(),
                    calc_alg_context.ontology_arenas().role(role).get_role_tag(),
                    filler_tags,
                    calc_alg_context.process_context().node_count(),
                    existing.join(" ")
                );
                self.ht_search_log(&m);
            }
            // W3-DEFER[api]: testUnsatisfiableCacheForSuccessorGeneration / unsat-cache strategy.
            // Konclude first reuses a successor of any functional super-role,
            // extending its label and role links, and creates a fresh node only
            // when no such successor exists.
            // succIndi = createSuccessorIndividual(processIndi, conDes, role->getIndirectSuperRoleList(),
            //                                      role, conceptOpLinker, negate, depTrackPoint, saturationNode)
            // KONCLUDE-PORT-NOTE[api]: createSuccessorIndividual / createNewIndividualsLinksReapplyed
            // (units 35/10) are PORT-PENDING stubs returning NONE; the ∃-rule realises the
            // successor inline from the LIVE primitives (`create_new_individual`, the edge +
            // succ-role-hash install, `add_concept_to_individual`) faithful to that method's
            // body (cpp 21635–21670): create the node, install the R link-edge, set the
            // ancestor link/depth, add the qualifier concepts.
            let mut role_linker = calc_alg_context
                .ontology_arenas()
                .role(role)
                .get_indirect_super_role_list()
                .to_vec();
            if !role_linker
                .iter()
                .any(|link| !link.negated && link.target == role)
            {
                // Konclude's indirect-super-role list starts with the role
                // itself.  The bridge stores strict super roles, so restore
                // the reflexive head before passing the list to the faithful
                // successor creator.
                role_linker.insert(
                    0,
                    NegLink {
                        target: role,
                        negated: false,
                    },
                );
            }
            let mut succ_indi = self.try_extend_functional_successor_individual(
                process_indi,
                con_des,
                &role_linker,
                role,
                &concept_op_linker,
                negate,
                dep_track_point,
                saturation_node,
                calc_alg_context,
            );
            if calc_alg_context.has_pending_signal() {
                return;
            }
            let reused_functional = succ_indi.is_some();
            if succ_indi.is_none() {
                // The complete port of createSuccessorIndividual (completion
                // cpp 21635–21670) is now live in u35.  Use it directly: it
                // creates the SOME dependency, expands from saturation before
                // link creation, installs and reapplies every signed indirect
                // super-role link, adds the qualifier, and only then attempts
                // saturation-cache establishment.  The former inline path also
                // ran `ht_reapply_universal_restrictions`, an obsolete label-scan
                // fallback that derived concepts outside the extension-resolve
                // set and therefore defeated Konclude's saturation cache.
                succ_indi = self.create_successor_individual(
                    process_indi,
                    con_des,
                    &role_linker,
                    role,
                    &concept_op_linker,
                    negate,
                    dep_track_point,
                    saturation_node,
                    calc_alg_context,
                );
                if calc_alg_context.has_pending_signal() {
                    return;
                }
            }
            // Konclude links `∃R.{a}` straight to the nominal (VALUE shortcut,
            // cpp 14316-14380), so no successor of a cached node stands
            // between the node and `a`. The port's successor must therefore
            // not inherit the cached-ancestor processing blocks, or its
            // nominal concept never merges it into `a`
            // (docs/HYBRID-CB-HT.md section 23).
            if super::satexp_absorb::some_is_value_shortcut(
                calc_alg_context.ontology_arenas(),
                &concept_op_linker,
                negate,
            ) && succ_indi.is_some()
            {
                calc_alg_context
                    .process_context_mut()
                    .node_mut(succ_indi)
                    .clear_processing_restriction_flags(
                        super::satexp_absorb::VALUE_SHORTCUT_CLEARED_ANCESTOR_FLAGS,
                    );
            } else if reused_functional && succ_indi.is_some() {
                // Extending an existing functional successor combines concepts
                // from two generating restrictions onto one node. If that node
                // still carries `PRF_ANCESTORSATURATIONBLOCKINGCACHED` (e.g.
                // propagated later from an ancestor), abolish the block so the
                // combined label is checked.
                let needs_abolish = {
                    let s = calc_alg_context.process_context().node(succ_indi);
                    s.has_partial_processing_restriction_flags(
                        IndividualProcessNode::PRF_ANCESTORSATURATIONBLOCKINGCACHED,
                    ) && !s.has_partial_processing_restriction_flags(
                        IndividualProcessNode::PRF_ANCESTORSATURATIONBLOCKINGCACHEDABOLISHED,
                    )
                };
                if needs_abolish {
                    succ_indi = self.get_localized_individual(succ_indi, false, calc_alg_context);
                    calc_alg_context
                        .process_context_mut()
                        .node_mut(succ_indi)
                        .add_processing_restriction_flags(
                            IndividualProcessNode::PRF_ANCESTORSATURATIONBLOCKINGCACHEDABOLISHED,
                        );
                }
            } else if succ_indi.is_some()
                && self.should_clear_unabsorbed_ancestor_sat_block_for_some(
                    calc_alg_context,
                    *process_indi,
                    succ_indi,
                    role,
                )
            {
                calc_alg_context
                    .process_context_mut()
                    .node_mut(succ_indi)
                    .clear_processing_restriction_flags(
                        IndividualProcessNode::PRF_ANCESTORSATURATIONBLOCKINGCACHED,
                    );
            }
            // addIndividualToProcessingQueue(succIndi). The faithful router runs for its
            // flag bookkeeping, then the successor is enqueued so
            // `take_next_process_individual` drains it — the terminal `insertIndiviudal...`
            // inside `add_individual_to_processing_queue_based_on_processing_concepts` is
            // itself W3-DEFER (commented out, cpp), so the ∃-rule performs the real enqueue.
            self.add_individual_to_processing_queue(succ_indi, calc_alg_context);
            // KONCLUDE-PORT-NOTE[W16-successor-drain]: route the fresh successor onto the
            // DEPTH processing queue (`take_next_process_individual` Probe 25 /
            // INQT_DEPTHNORMAL), NOT the immediately-processing queue. The drive reaches
            // Probe 25 only AFTER Probe 5 lowers `min_concept_processing_priority_level` to
            // DETERMINISTIC (4), so the successor's own deterministic-priority concepts
            // (∃R.C = 4, ≥n = 5) ARE admitted by `continue_individual_processing` and DRAIN —
            // this is what lets a nested ∃R.(∃R.D) grow the second hop. The immediate queue
            // forced min = IMMEDIATELY (8), silently dropping every successor concept below 8
            // (the old W8.1 "successors don't drain" gap). Faithful `addIndividualToProcessingQueue`
            // depth-oriented routing for a blockable (non-nominal) node.
            let dq = calc_alg_context.get_individual_depth_processing_queue(true);
            calc_alg_context
                .process_context_mut()
                .indi_depth_queue_insert(dq, succ_indi);
        } else if !super::ht_no_b4a_nominal_guard() {
            // A suitable successor already exists — Konclude records a backward
            // dependency to the ancestor (cpp 14440–14452) and propagates its
            // nominal-connection status up from `process_indi`. Because the
            // port routes `∃R.{a}` through this general branch rather than the
            // VALUE shortcut (cpp 14316–14380), `already_exist` can also be a
            // nominal (for instance, `process_indi`'s nominal parent when an
            // inverse link already exists), which `propagate_individual_node_nominal_connection_status_to_ancestors`
            // handles alongside `PRF_SUCCESSORNOMINALCONNECTION`.
            let is_nominal = calc_alg_context
                .process_context()
                .node(*process_indi)
                .is_nominal_individual_node();
            if !is_nominal {
                let loc_already_exist =
                    self.get_localized_individual(already_exist, false, calc_alg_context);
                let has_nom_conn = {
                    let node = calc_alg_context.process_context().node(loc_already_exist);
                    node.is_nominal_individual_node()
                        || node.has_partial_processing_restriction_flags(
                            IndividualProcessNode::PRF_SUCCESSORNOMINALCONNECTION,
                        )
                };
                if has_nom_conn {
                    super::sat578_guard_fired();
                    self.propagate_individual_node_nominal_connection_status_to_ancestors(
                        *process_indi,
                        loc_already_exist,
                        calc_alg_context,
                    );
                }
            }
        }
    }

    // =======================================================================
    // HT edge subsystem (W9-W11 follow-on) — the ∃/∀ successor-and-edge
    // machinery realised over the LIVE primitives. These stand in for the
    // still-PORT-PENDING `createSuccessorIndividual` / `createNewIndividualsLinks*`
    // (units 35/10) successor/link chain whose node-level role-successor iterators
    // are W2-DEFER (they cannot resolve the hash id against the arena); the
    // context-threaded `node_successor_*` accessors DO, so the edge/edge-iteration
    // is threaded through `&mut CalculationAlgorithmContextBase` here.
    // =======================================================================

    /// Collect the live `role`-successor `(link, successor-node)` pairs of `source`,
    /// resolving the node's successor-role hash through the context.
    ///
    /// KONCLUDE-PORT-NOTE[api]: stands in for `getRoleSuccessorLinkIterator(role)`.
    /// The role test is `edge.role == role` (exact match) against EVERY link to a
    /// successor. Successor creation installs one link per signed indirect super
    /// role, so super-role propagation is already materialized in the links; the
    /// scan must not stop at the first link `node_successor_iterator` reports.
    pub fn ht_role_successor_links(
        &self,
        source: NodeId,
        role: RoleId,
        calc_alg_context: &CalculationAlgorithmContextBase,
    ) -> Vec<(EdgeId, NodeId)> {
        let mut out: Vec<(EdgeId, NodeId)> = Vec::new();
        let pc = calc_alg_context.process_context();
        let mut it = pc.node_successor_iterator(source);
        while it.has_next() {
            let link: EdgeId = it.next_link(false);
            let succ_id: Cint64 = it.next_individual_id(true);
            if link.is_none() {
                continue;
            }
            // `node_successor_iterator` yields only the FIRST link installed
            // towards each successor. A successor created through a sub-role
            // carries one link per signed indirect super role (Konclude's
            // `createNewIndividualsLinks`), so the first link may be the
            // sub-role's while a `role`-link to the same node exists. Konclude's
            // `getRoleSuccessorLinkIterator(role)` sees that link; scan every
            // link to the successor so ≤n/∀ counting through the role
            // hierarchy (e.g. `r ⊑ q`, `B ⊑ ≤1 q`) is not lost.
            let link = if pc.edge(link).get_link_role() == role {
                link
            } else {
                let mut role_links = pc.node_successor_role_iterator(source, succ_id);
                let mut found = EdgeId::NONE;
                while role_links.has_next() {
                    let candidate = role_links.next(true);
                    if candidate.is_some() && pc.edge(candidate).get_link_role() == role {
                        found = candidate;
                        break;
                    }
                }
                found
            };
            if link.is_some() {
                let succ = calc_alg_context
                    .processing_data_box()
                    .individual_process_node_vector()
                    .get_data(succ_id);
                if succ.is_some() {
                    // skip MERGED-AWAY / PURGED ghosts: the port keeps no
                    // connection-successor sets, so a ≤n merge cannot relocate
                    // the old links (Konclude phase 5) — filtering here keeps
                    // every successor scan consistent with the merged graph.
                    let n = pc.node(succ);
                    if n.has_merged_into_individual_node_id()
                        || n.has_purged_blocked_processing_restriction_flags()
                    {
                        continue;
                    }
                    out.push((link, succ));
                }
            }
        }
        out
    }

    /// Port-faithful core of `getRoleSuccessorWithConcepts` (cpp 20170–20193):
    /// the first `role`-successor of `source` that already carries every concept of
    /// `concept_linker` (polarity XOR `negate`), else `NodeId::NONE`.
    pub fn ht_role_successor_with_concepts(
        &mut self,
        source: NodeId,
        role: RoleId,
        concept_linker: &[NegLink<ConceptId>],
        negate: bool,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> NodeId {
        for (_link, succ) in self.ht_role_successor_links(source, role, calc_alg_context) {
            let ls = calc_alg_context
                .process_context()
                .node(succ)
                .use_reapply_con_label_set;
            if ls.is_none() {
                continue;
            }
            let mut all = true;
            for nl in concept_linker {
                // tag-RESOLVED contains (ls1::has_concept is a W2-DEFER stub; a
                // raw/tag collision here would REUSE an unsuitable successor).
                if !self.label_set_contains_concept_resolved(
                    ls,
                    nl.target,
                    nl.negated ^ negate,
                    calc_alg_context,
                ) {
                    all = false;
                    break;
                }
            }
            if all {
                return succ;
            }
        }
        NodeId::NONE
    }

    /// Allocate a directed `source --role--> destination` `CIndividualLinkEdge` and
    /// install it into `source`'s successor-role hash (keyed by the destination
    /// individual id). Realises `createNewIndividualsLink` (cpp 22355–22369) +
    /// `installIndividualNodeRoleLink` (cpp 22251–22269) over the live edge arena +
    /// the real `SuccessorRoleHash` backend. Returns the new link.
    pub fn ht_install_role_successor_edge(
        &mut self,
        source: NodeId,
        destination: NodeId,
        role: RoleId,
        dep_track_point: TrackPointId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> EdgeId {
        self.ht_install_role_successor_edge_created_by(
            source,
            source,
            destination,
            role,
            dep_track_point,
            calc_alg_context,
        )
    }

    /// `ht_install_role_successor_edge` with the creator of the link. The
    /// relocation of a merge passes the endpoint that created the old link
    /// (cpp 21261-21264, 21289-21292), which need not be `source`: the
    /// NN-rule and `prune_successors` read the creator.
    pub(super) fn ht_install_role_successor_edge_created_by(
        &mut self,
        creator: NodeId,
        source: NodeId,
        destination: NodeId,
        role: RoleId,
        dep_track_point: TrackPointId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> EdgeId {
        self.note_link_to_nominal(source, destination, calc_alg_context);
        // new CIndividualLinkEdge; initIndividualLinkEdge(creator, source, destination, role, dtp).
        let mut e = IndividualLinkEdge::new();
        e.set_source_individual(source);
        e.set_destination_individual(destination);
        e.set_link_role(role);
        e.set_dependency_track_point(dep_track_point);
        e.creator = creator;
        let link: EdgeId = calc_alg_context.process_context_mut().alloc_edge(e);
        // installIndividualNodeRoleLink → reapply-role hash + successor-role hash.
        let mut reapply_queue_it = super::super::process::rs1::ReapplyQueueIterator::empty();
        calc_alg_context
            .process_context_mut()
            .node_install_individual_link(source, link, &mut reapply_queue_it);
        // createNewIndividualsLink tail (cpp 22346–22349): register the SOURCE in the
        // DESTINATION's connection-successor set — the only back-reference from a
        // node to its predecessors. The inverse arm of `ht_all_rule_targets` walks
        // it; without it a node acquired through ≤n-merge relocation only ever
        // propagates ∀R⁻ to its CREATOR ancestor.
        {
            let source_id = calc_alg_context
                .process_context()
                .node(source)
                .individual_node_id();
            let conn = calc_alg_context
                .process_context_mut()
                .node_connection_successor_set(destination);
            calc_alg_context
                .process_context_mut()
                .conn_succ_set_mut(conn)
                .insert_connection_successor(source_id);
        }
        // createNewIndividualsLinkReapplyed domain/range (cpp 22382–22395): for an
        // installed R-edge (u,v), `range(R)` concepts go to v and `domain(R)`
        // concepts to u, BEFORE the reapply queue fires over the link. Konclude
        // passes allowPreprocessing=false here ("no preprocessing, because of
        // possible not intercepted clashes while merging").
        self.ht_apply_role_domain_range(
            role,
            source,
            destination,
            dep_track_point,
            calc_alg_context,
        );
        // applyReapplyQueueConceptsRestricted (cpp 22321/26572): the concepts armed in
        // `source`'s per-role reapply queue (∀ / ≤n restrictions already processed on
        // `source`) must RE-FIRE over this fresh link. Dropping the iterator here made
        // the closure depend on whether the link existed when the rule first ran — the
        // HashMap-order-dependent (in)completeness the bridge probes exposed.
        self.apply_reapply_queue_concepts_restricted(
            source,
            reapply_queue_it,
            link,
            calc_alg_context,
        );
        self.reapply_absorbed_generating_after_new_outgoing_link(source, calc_alg_context);
        // Install every missing indirect super-role link (non-inverted on
        // `source -> destination`, inverted on `destination -> source`), matching
        // `create_new_individuals_links_reapplyed` so `use_reapply_role_succ_hash`
        // keeps exact per-super-role counts and each reapply queue fires against
        // an edge of its own role and direction.
        let super_links: Vec<(RoleId, bool)> = calc_alg_context
            .ontology_arenas()
            .role(role)
            .get_indirect_super_role_list()
            .iter()
            .map(|l| (l.target, l.negated))
            .collect();
        let mut has_inversed_super = false;
        for (super_role, inversed) in super_links {
            if calc_alg_context.has_pending_signal() {
                return link;
            }
            if !inversed {
                if super_role == role {
                    continue;
                }
                let mut src_ref = source;
                let mut dst_ref = destination;
                if self.get_individual_node_link(
                    &mut src_ref,
                    &mut dst_ref,
                    super_role,
                    calc_alg_context,
                ) != EdgeId::NONE
                {
                    continue;
                }
                let mut e = IndividualLinkEdge::new();
                e.set_source_individual(source);
                e.set_destination_individual(destination);
                e.set_link_role(super_role);
                e.set_dependency_track_point(dep_track_point);
                e.creator = creator;
                let sup_link: EdgeId = calc_alg_context.process_context_mut().alloc_edge(e);
                let mut sup_reapply_it =
                    super::super::process::rs1::ReapplyQueueIterator::empty();
                calc_alg_context
                    .process_context_mut()
                    .node_install_individual_link(source, sup_link, &mut sup_reapply_it);
                self.ht_apply_role_domain_range(
                    super_role,
                    source,
                    destination,
                    dep_track_point,
                    calc_alg_context,
                );
                if calc_alg_context.has_pending_signal() {
                    return link;
                }
                self.apply_reapply_queue_concepts_restricted(
                    source,
                    sup_reapply_it,
                    sup_link,
                    calc_alg_context,
                );
            } else {
                has_inversed_super = true;
                let mut dst_ref = destination;
                let mut src_ref = source;
                if self.get_individual_node_link(
                    &mut dst_ref,
                    &mut src_ref,
                    super_role,
                    calc_alg_context,
                ) != EdgeId::NONE
                {
                    continue;
                }
                let mut e = IndividualLinkEdge::new();
                e.set_source_individual(destination);
                e.set_destination_individual(source);
                e.set_link_role(super_role);
                e.set_dependency_track_point(dep_track_point);
                e.creator = creator;
                let inv_sup_link: EdgeId = calc_alg_context.process_context_mut().alloc_edge(e);
                let mut inv_sup_reapply_it =
                    super::super::process::rs1::ReapplyQueueIterator::empty();
                calc_alg_context
                    .process_context_mut()
                    .node_install_individual_link(
                        destination,
                        inv_sup_link,
                        &mut inv_sup_reapply_it,
                    );
                {
                    let dest_id = calc_alg_context
                        .process_context()
                        .node(destination)
                        .individual_node_id();
                    let conn = calc_alg_context
                        .process_context_mut()
                        .node_connection_successor_set(source);
                    calc_alg_context
                        .process_context_mut()
                        .conn_succ_set_mut(conn)
                        .insert_connection_successor(dest_id);
                }
                self.ht_apply_role_domain_range(
                    super_role,
                    destination,
                    source,
                    dep_track_point,
                    calc_alg_context,
                );
                if calc_alg_context.has_pending_signal() {
                    return link;
                }
                self.apply_reapply_queue_concepts_restricted(
                    destination,
                    inv_sup_reapply_it,
                    inv_sup_link,
                    calc_alg_context,
                );
            }
        }
        // Fallback for unit-test roles that wire `set_inverse_role` without
        // populating `(inv_role, true)` in `indirect_super_role_list`.
        let inv_role = calc_alg_context
            .ontology_arenas()
            .role(role)
            .get_inverse_role();
        if inv_role.is_some() && !calc_alg_context.has_pending_signal() {
            let mut dst_ref = destination;
            let mut src_ref = source;
            if self.get_individual_node_link(
                &mut dst_ref,
                &mut src_ref,
                inv_role,
                calc_alg_context,
            ) == EdgeId::NONE
            {
                let mut e = IndividualLinkEdge::new();
                // C++ initIndividualLinkEdge(creator=indiSource, indiDestination,
                // indiSource, superRole, dtp): the creator stays the same.
                e.set_source_individual(destination);
                e.set_destination_individual(source);
                e.set_link_role(inv_role);
                e.set_dependency_track_point(dep_track_point);
                e.creator = creator;
                let inv_link: EdgeId = calc_alg_context.process_context_mut().alloc_edge(e);
                let mut inv_reapply_it = super::super::process::rs1::ReapplyQueueIterator::empty();
                calc_alg_context
                    .process_context_mut()
                    .node_install_individual_link(destination, inv_link, &mut inv_reapply_it);
                // generatedInvLink tail (cpp 22346): the SOURCE's connection set
                // records the destination.
                {
                    let dest_id = calc_alg_context
                        .process_context()
                        .node(destination)
                        .individual_node_id();
                    let conn = calc_alg_context
                        .process_context_mut()
                        .node_connection_successor_set(source);
                    calc_alg_context
                        .process_context_mut()
                        .conn_succ_set_mut(conn)
                        .insert_connection_successor(dest_id);
                }
                // the inverse edge (destination, source) carries inv(R)'s own
                // domain/range (cpp invRole arm, 22326–22334).
                self.ht_apply_role_domain_range(
                    inv_role,
                    destination,
                    source,
                    dep_track_point,
                    calc_alg_context,
                );
                if calc_alg_context.has_pending_signal() {
                    return link;
                }
                self.apply_reapply_queue_concepts_restricted(
                    destination,
                    inv_reapply_it,
                    inv_link,
                    calc_alg_context,
                );
            }
        }
        if !calc_alg_context.has_pending_signal() && (inv_role.is_some() || has_inversed_super) {
            self.reapply_absorbed_generating_after_new_outgoing_link(
                destination,
                calc_alg_context,
            );
        }
        link
    }

    /// Port of the domain/range application inside `createNewIndividualsLink*`
    /// (cpp 22303–22334 / 22382–22395): for an installed `role`-edge `(u, v)`,
    /// add `role.range_linker` concepts to `v` and `role.domain_linker` concepts
    /// to `u` via `addConceptsToIndividual(…, allowPreprocessing=false,
    /// allowInitialization=false, nullptr, …)`.
    pub fn ht_apply_role_domain_range(
        &mut self,
        role: RoleId,
        u: NodeId,
        v: NodeId,
        dep_track_point: TrackPointId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        let (domain, range) = {
            let r = calc_alg_context.ontology_arenas().role(role);
            if r.domain_linker.is_empty() && r.range_linker.is_empty() {
                return;
            }
            (r.domain_linker.clone(), r.range_linker.clone())
        };
        if !range.is_empty() {
            let mut dest = v;
            self.add_concepts_to_individual(
                &range,
                false,
                &mut dest,
                dep_track_point,
                false,
                false,
                None,
                calc_alg_context,
            );
        }
        if !domain.is_empty() {
            let mut src = u;
            self.add_concepts_to_individual(
                &domain,
                false,
                &mut src,
                dep_track_point,
                false,
                false,
                None,
                calc_alg_context,
            );
        }
    }

    /// Edge-triggered ∀ re-application: push the positive `role`-`∀`-restrictions
    /// present on `source` onto the freshly created `successor`.
    ///
    /// KONCLUDE-PORT-NOTE[api]: stands in for the role reapply-queue + the
    /// link-processing-restriction `applyALLRule(restLink)` path (W2-DEFER). It scans
    /// `source`'s concept label set for `CCALL` concepts on `role` and adds their
    /// operands, which is exactly the set of `∀role.C` consequences a new R-edge must
    /// receive. Two extensions keep the stand-in faithful to the reapply queue:
    ///  - the role match is SIGNED and hierarchy-resolved (`edge role == r` or the
    ///    edge role has a non-negated `r` indirect-super entry) — Konclude installs
    ///    non-negated entries forward and negated entries backward, so a `∀S.C`
    ///    re-fires on a fresh `R ⊑ S` edge but `∀R⁻.C` does not;
    ///  - the role-automaton family re-fires too: `CCAQALL`-family transition concepts
    ///    in the label (the non-specialized `apply_and_rule` route puts them there),
    ///    and `CCAQAND`-family STATE concepts, whose transitions never enter the label
    ///    under `conf_specialized_automate_rules` (`apply_automat_transactions`
    ///    recurses inline) — for those the state graph is walked here, mirroring the
    ///    reapply-queue re-run of the state descriptor over the single new link.
    pub fn ht_reapply_universal_restrictions(
        &mut self,
        source: NodeId,
        successor: &mut NodeId,
        role: RoleId,
        dep_track_point: TrackPointId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        let ls = calc_alg_context
            .process_context()
            .node(source)
            .use_reapply_con_label_set;
        if ls.is_none() {
            return;
        }
        // Collect the operands first (the iterator borrows the context immutably);
        // then add them (mutating) after the borrow ends. Each op carries the
        // SOURCE ∀ concept descriptor `cd` — its dependency track point must be
        // combined with the edge's when the operand is added to the successor
        // (Konclude's applyALLRule createALLDependency, cpp 16334): without it
        // the propagated concept loses the ∀'s branch provenance, so a clash
        // on the successor traces to the (deterministic) edge instead of the
        // disjunction that introduced the ∀, and DDB wrongly root-cancels
        // (measured: ore_ont_541 Cell spuriously UNSAT via Q_70 ≡
        // ∀projectsOnto.PointInTime).
        let mut ops: Vec<(ConceptId, bool, ConDescId)> = Vec::new();
        {
            let pc = calc_alg_context.process_context();
            let onto = calc_alg_context.ontology_arenas();
            // `∀r.C` on `source` reaches the new `role`-edge when the edge role is r
            // or r is one of its indirect super roles (self is in the list per the
            // Konclude convention; the == check covers hand-built fixtures too).
            let role_matches = |r: RoleId| -> bool {
                self.ht_signed_role_matches(role, r, false, calc_alg_context)
            };
            let mut it = pc
                .label_set(ls)
                .get_concept_label_set_iterator(true, false, false);
            while it.has_next() {
                let cd: ConDescId = it.next(true, pc);
                if cd.is_none() {
                    break;
                }
                if pc.con_desc(cd).is_negated() {
                    continue;
                }
                let con: ConceptId = pc.con_desc(cd).get_concept();
                let oc = onto.concept(con).get_operator_code();
                if (oc == op::CCALL
                    || oc == op::CCAQALL
                    || oc == op::CCIMPLAQALL
                    || oc == op::CCBRANCHAQALL)
                    && role_matches(onto.concept(con).get_role())
                {
                    // KM_BRIDGE_WATCH_NODE diagnostics: which ∀ matched this edge.
                    if super::bridge_watch_node() == Some(pc.node(*successor).individual_node_id())
                    {
                        let fillers: Vec<String> = onto
                            .concept(con)
                            .get_operand_list()
                            .iter()
                            .map(|nl| {
                                format!(
                                    "{}{}",
                                    if nl.negated { "¬" } else { "" },
                                    onto.concept(nl.target).get_concept_tag()
                                )
                            })
                            .collect();
                        eprintln!(
                            "WATCH-ALL edge_role_tag={} forall_role_tag={} oc={oc} fillers=[{}]",
                            onto.role(role).get_role_tag(),
                            onto.role(onto.concept(con).get_role()).get_role_tag(),
                            fillers.join(" ")
                        );
                    }
                    for nl in onto.concept(con).get_operand_list() {
                        ops.push((nl.target, nl.negated, cd));
                    }
                } else if oc == op::CCAQAND || oc == op::CCIMPLAQAND || oc == op::CCBRANCHAQAND {
                    // Walk the automaton state graph exactly as
                    // `apply_automat_transactions` recurses: an AQALL operand on a
                    // matching role contributes its operands XOR-ed with its own
                    // linker negation; a nested AQAND is entered (its incoming
                    // negation is ignored there, as in the C++ AQAND arm). The
                    // visited set is defensive only (the preprocessor builds no
                    // AQAND-cycle; ε-loops go through AQALL).
                    let mut visited: crate::fxhash::FxHashSet<ConceptId> =
                        crate::fxhash::FxHashSet::default();
                    let mut stack: Vec<ConceptId> = vec![con];
                    while let Some(state) = stack.pop() {
                        if !visited.insert(state) {
                            continue;
                        }
                        for nl in onto.concept(state).get_operand_list() {
                            let op_oc = onto.concept(nl.target).get_operator_code();
                            if op_oc == op::CCAQAND
                                || op_oc == op::CCIMPLAQAND
                                || op_oc == op::CCBRANCHAQAND
                            {
                                stack.push(nl.target);
                            } else if (op_oc == op::CCAQALL
                                || op_oc == op::CCIMPLAQALL
                                || op_oc == op::CCBRANCHAQALL)
                                && role_matches(onto.concept(nl.target).get_role())
                            {
                                for tl in onto.concept(nl.target).get_operand_list() {
                                    ops.push((tl.target, tl.negated ^ nl.negated, cd));
                                }
                            }
                        }
                    }
                }
            }
        }
        // Per-source-∀ ALL dependency (Konclude builds one `allDepNode` per
        // conProDes, shared across that ∀'s operands): its continue track
        // point depends on BOTH the ∀ concept descriptor's track point
        // (`prev`) and the edge's (`link`). Memoized by `cd` so operands of
        // the same ∀ share one dependency, matching the C++ `allDepNodeCreated`
        // flag. When dependency building is off (baseline), the operand is
        // added under the plain edge track point, exactly as before.
        let mut all_dep_cache: crate::fxhash::FxHashMap<ConDescId, TrackPointId> =
            crate::fxhash::FxHashMap::default();
        for (op_concept, op_neg, cd) in ops {
            let add_tp = if self.conf_build_dependencies {
                if let Some(&tp) = all_dep_cache.get(&cd) {
                    tp
                } else {
                    let forall_dep = calc_alg_context
                        .process_context()
                        .con_desc(cd)
                        .get_dependency_track_point();
                    let mut next_tp = TrackPointId::NONE;
                    let mut src = source;
                    self.create_all_dependency(
                        &mut next_tp,
                        &mut src,
                        cd,
                        forall_dep,
                        dep_track_point,
                        calc_alg_context,
                    );
                    all_dep_cache.insert(cd, next_tp);
                    next_tp
                }
            } else {
                dep_track_point
            };
            self.add_concept_to_individual(
                op_concept,
                op_neg,
                successor,
                add_tp,
                true,
                true,
                calc_alg_context,
            );
            if calc_alg_context.has_pending_signal() {
                return;
            }
        }
    }

    // =======================================================================
    // W14-number — the SHIQ qualified-cardinality core (≥n R.C / ≤n R.C),
    // realised over the LIVE ∃/∀ edge primitives. These stand in for the
    // PORT-PENDING `createDistinctSuccessorIndividuals` (cpp 22143–22186) +
    // `createIndividualsDistinct` (cpp 22401–22429) and the merge/clash spine of
    // `applyATMOSTRule` / `mergeMergingIndividualNodes` (cpp 14861–15006).
    // KONCLUDE-PORT-NOTE[api]: the C++ rules funnel through the role-successor-hash
    // satellite iterators + the branching-merging restriction-spec subsystem (W2/W3
    // DEFER); the W14 port instead drives the same observable graph effect — n fresh
    // pairwise-distinct successors for ≥n, and pair-merge-else-distinct-clash for ≤n —
    // over the context-threaded node successor iterator + the real distinct-edge hash.
    // =======================================================================

    /// Make every pair in `indis` pairwise distinct via `CDistinctEdge`s installed in
    /// both endpoints' distinct hashes. Port of `createIndividualsDistinct(indiList)`
    /// (cpp 22413–22429).
    pub fn ht_make_individuals_distinct(
        &mut self,
        indis: &[NodeId],
        dep_track_point: TrackPointId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        if indis.len() >= 128 && super::compact_distinct_groups_enabled()
            && calc_alg_context.process_context_mut().nodes_install_distinct_group(indis, dep_track_point) {
            return;
        }
        for i in 0..indis.len() {
            for j in (i + 1)..indis.len() {
                let a = indis[i];
                let b = indis[j];
                let a_id = calc_alg_context
                    .process_context()
                    .node(a)
                    .individual_node_id();
                let b_id = calc_alg_context
                    .process_context()
                    .node(b)
                    .individual_node_id();
                // new CDistinctEdge; initDistinctEdge(a, b, depTrackPoint).
                let mut e = DistinctEdge::new();
                e.set_source_individual(a);
                e.set_destination_individual(b);
                e.set_dependency_track_point(dep_track_point);
                let edge = calc_alg_context
                    .process_context_mut()
                    .alloc_distinct_edge(e);
                // disHash1->insertDistinctIndividual(b_id, edge); disHash2->insert…(a_id, edge).
                let dh_a = calc_alg_context.process_context_mut().node_distinct_hash(a);
                calc_alg_context
                    .process_context_mut()
                    .distinct_hash_mut(dh_a)
                    .insert_distinct_individual(b_id, edge);
                let dh_b = calc_alg_context.process_context_mut().node_distinct_hash(b);
                calc_alg_context
                    .process_context_mut()
                    .distinct_hash_mut(dh_b)
                    .insert_distinct_individual(a_id, edge);
            }
        }
    }

    /// Create `cardinality` fresh `role`-successors of `source`, each labelled with the
    /// qualifier `concept_linker` (polarity XOR `negate`), made PAIRWISE DISTINCT, then
    /// enqueued. Port-faithful core of `createDistinctSuccessorIndividuals`
    /// (cpp 22143–22186): the ∃-rule's inline successor realisation, looped n times,
    /// followed by `createIndividualsDistinct` and the per-successor enqueue.
    pub fn ht_create_distinct_successors(
        &mut self,
        source: NodeId,
        role: RoleId,
        concept_linker: &[NegLink<ConceptId>],
        negate: bool,
        dep_track_point: TrackPointId,
        cardinality: Cint64,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        if !self.completion_distinct_successor_within_budget(cardinality, 1, calc_alg_context) {
            return;
        }
        let is_data_role: bool = calc_alg_context.ontology_arenas().role(role).is_data_role();
        let depth: Cint64 = calc_alg_context
            .process_context()
            .node(source)
            .individual_ancestor_depth();
        let mut succs: Vec<NodeId> = Vec::new();
        // (1) create the n successors + install the R link-edge + the qualifier C.
        for _ in 0..cardinality {
            let mut succ: NodeId =
                self.create_new_individual(dep_track_point, is_data_role, calc_alg_context);
            let anc_link: EdgeId = self.ht_install_role_successor_edge(
                source,
                succ,
                role,
                dep_track_point,
                calc_alg_context,
            );
            {
                let n = calc_alg_context.process_context_mut().node_mut(succ);
                n.set_ancestor_link(anc_link);
                n.set_individual_ancestor_depth(depth + 1);
            }
            for nl in concept_linker {
                self.add_concept_to_individual(
                    nl.target,
                    nl.negated ^ negate,
                    &mut succ,
                    dep_track_point,
                    true,
                    true,
                    calc_alg_context,
                );
                if calc_alg_context.has_pending_signal() {
                    return;
                }
            }
            self.ht_reapply_universal_restrictions(
                source,
                &mut succ,
                role,
                dep_track_point,
                calc_alg_context,
            );
            if calc_alg_context.has_pending_signal() {
                return;
            }
            succs.push(succ);
        }
        // (2) createIndividualsDistinct(indiList): pairwise distinct edges.
        self.ht_make_individuals_distinct(&succs, dep_track_point, calc_alg_context);
        // (3) addIndividualToProcessingQueue(succIndi) for each.
        // KONCLUDE-PORT-NOTE[W16-successor-drain]: depth-queue routing (see apply_some_rule)
        // so each ≥n successor's own deterministic-priority concepts drain.
        for succ in succs {
            self.add_individual_to_processing_queue(succ, calc_alg_context);
            let dq = calc_alg_context.get_individual_depth_processing_queue(true);
            calc_alg_context
                .process_context_mut()
                .indi_depth_queue_insert(dq, succ);
        }
    }

    /// The distinct `role`-successor nodes of `source` whose label set carries every
    /// concept of `concept_linker` (polarity XOR `negate`). An empty `concept_linker`
    /// (the unqualified ≤n R.⊤ / functional case) matches every successor. Port-faithful
    /// core of `hasDistinctRoleSuccessorConcepts` / the at-most successor gather.
    pub fn ht_role_successors_with_concepts(
        &mut self,
        source: NodeId,
        role: RoleId,
        concept_linker: &[NegLink<ConceptId>],
        negate: bool,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> Vec<NodeId> {
        // KONCLUDE-PORT-NOTE[api]: the label set is keyed by `CConcept::getConceptTag`,
        // but `ReapplyConceptLabelSet::has_concept` / the `concept_tag` static are
        // W2-DEFER stubs that key by the raw arena index. To test qualifier
        // membership reliably, resolve the real concept tag through the ontology
        // arena, probe via `get_concept_descriptor_by_tag`, and resolve the found
        // descriptor's POLARITY through the process arena (`con_desc(cd)
        // .is_negated()` — the same caller-side resolution as the ls1 tp-stub
        // fix). Konclude counts a successor ONLY on positive-polarity qualifier
        // containment (`initializeMergingIndividualNodes` cpp 15879:
        // `if (!containsNegation)`): a successor whose label carries ¬C is NOT
        // an R.C-successor — counting it over-merges/over-clashes the ≤n rule
        // (measured: ore_ont_12653 `X ⊑ Path` spurious family). The qualifier
        // linker's own negation is respected; the rule-level `negate` does NOT
        // flip it (¬≥n R.C ≡ ≤(n−1) R.C — the filler polarity is unchanged;
        // Konclude reads the operand linker raw in the merge-candidate
        // collection). A successor carrying NEITHER polarity is skipped here —
        // Konclude installs choose-triggering for those (cpp 15934+, the
        // completeness half; PORT-PENDING).
        let _ = negate;
        let want: Vec<(Cint64, bool)> = concept_linker
            .iter()
            .map(|nl| {
                (
                    calc_alg_context
                        .ontology_arenas()
                        .concept(nl.target)
                        .get_concept_tag(),
                    nl.negated,
                )
            })
            .collect();
        let mut out: Vec<NodeId> = Vec::new();
        for (_link, succ) in self.ht_role_successor_links(source, role, calc_alg_context) {
            if out.contains(&succ) {
                continue;
            }
            let mut all = true;
            if !want.is_empty() {
                let ls = calc_alg_context
                    .process_context()
                    .node(succ)
                    .use_reapply_con_label_set;
                if ls.is_none() {
                    all = false;
                } else {
                    for &(t, expected_neg) in &want {
                        let mut cd: ConDescId = Id::NONE;
                        let mut dtp: TrackPointId = TrackPointId::NONE;
                        let found = calc_alg_context
                            .process_context()
                            .label_set(ls)
                            .get_concept_descriptor_by_tag(t, &mut cd, &mut dtp);
                        if !found
                            || calc_alg_context.process_context().con_desc(cd).is_negated()
                                != expected_neg
                        {
                            all = false;
                            break;
                        }
                    }
                }
            }
            if all {
                out.push(succ);
            }
        }
        out
    }

    /// Port of `createIndividualMergeCausingDescriptors` (cpp 16690–16713):
    /// the per-successor merge-causing clash descriptors — the LINK's
    /// dependency (when it differs from the successor's own) and each
    /// qualifier operand's CONTAINED descriptor on the successor. These carry
    /// the branch taint of WHY the successor counts toward the at-most;
    /// omitting them over-localised the at-most refutation and made the u29
    /// analysis wrongly ROOT-CANCEL (measured: ore_ont_12653
    /// AlternativePath ⊑ PathOfLength2 spurious under DDB — the collected
    /// closure degenerated to the decision's own tag-0 cause).
    pub fn ht_create_individual_merge_causing_descriptors(
        &mut self,
        prev_clashes: super::super::process::ClashDescId,
        succ: NodeId,
        link: EdgeId,
        concept_add_linker: &[NegLink<ConceptId>],
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> super::super::process::ClashDescId {
        let mut clash_des = prev_clashes;
        let link_tp = calc_alg_context
            .process_context()
            .edge(link)
            .get_dependency_track_point();
        let succ_tp = calc_alg_context
            .process_context()
            .node(succ)
            .dependency_track_point();
        if link_tp != succ_tp {
            clash_des = self.create_clashed_individual_link_descriptor(
                clash_des,
                link,
                link_tp,
                calc_alg_context,
            );
        }
        let ls = calc_alg_context
            .process_context()
            .node(succ)
            .use_reapply_con_label_set;
        for nl in concept_add_linker {
            let t = calc_alg_context
                .ontology_arenas()
                .concept(nl.target)
                .get_concept_tag();
            let mut cd: ConDescId = Id::NONE;
            let mut dtp: TrackPointId = TrackPointId::NONE;
            if ls.is_some()
                && calc_alg_context
                    .process_context()
                    .label_set(ls)
                    .get_concept_descriptor_by_tag(t, &mut cd, &mut dtp)
            {
                // resolve the contained descriptor's track point (the ls1
                // lookup out-tp is a W2-DEFER stub returning NONE).
                if dtp.is_none() && cd.is_some() {
                    dtp = calc_alg_context
                        .process_context()
                        .con_desc(cd)
                        .get_dependency_track_point();
                }
                let mut s = succ;
                clash_des = self.create_clashed_concept_descriptor(
                    clash_des,
                    &mut s,
                    cd,
                    dtp,
                    calc_alg_context,
                );
            }
        }
        clash_des
    }

    /// Port of `CNonDeterministicDependencyNode::addBranchClashes` (the
    /// `mClashTrackPoint.addClashes(clash)` idiom): append the clash
    /// descriptors to the decision node's CLASH track point — the "all
    /// alternatives failed" continuation that
    /// `get_collected_filtered_clashed_descriptors_from_branch` walks (the
    /// clash track point heads the `branch_track_points` chain), so a fully
    /// refuted decision propagates these causes upward.
    pub fn ht_add_branch_clashes(
        &mut self,
        dep_node: DependencyId,
        clashes: super::super::process::ClashDescId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        if dep_node.is_none() || clashes.is_none() {
            return;
        }
        let pc = calc_alg_context.process_context_mut();
        let ctp = pc.dep_node(dep_node).clash_track_point();
        if ctp.is_none() {
            return;
        }
        let old = pc.track_point(ctp).get_clashes();
        let joined = pc.append_clash_descriptor_chain(clashes, old);
        pc.track_point_mut(ctp).set_clashes(joined, false);
    }

    /// The PESSIMISTIC qualified `role`-successor count of `source`: distinct
    /// successors whose label is NOT decided AGAINST the qualifier (undecided
    /// ones count — they could still become qualifier members). Used by the
    /// lazy triggered-OR defer (u03): this count can only grow through NEW
    /// `role`-links, so a role-keyed reapply re-fires the deferred disjunction
    /// exactly when the count can change upward.
    pub fn ht_role_successor_count_possibly_qualified(
        &mut self,
        source: NodeId,
        role: RoleId,
        concept_linker: &[NegLink<ConceptId>],
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> Cint64 {
        let want: Vec<(Cint64, bool)> = concept_linker
            .iter()
            .map(|nl| {
                (
                    calc_alg_context
                        .ontology_arenas()
                        .concept(nl.target)
                        .get_concept_tag(),
                    nl.negated,
                )
            })
            .collect();
        let mut seen: Vec<NodeId> = Vec::new();
        let mut count: Cint64 = 0;
        for (_link, succ) in self.ht_role_successor_links(source, role, calc_alg_context) {
            if seen.contains(&succ) {
                continue;
            }
            seen.push(succ);
            let ls = calc_alg_context
                .process_context()
                .node(succ)
                .use_reapply_con_label_set;
            let mut decided_anti = false;
            if ls.is_some() {
                for &(t, expected_neg) in &want {
                    let mut cd: ConDescId = Id::NONE;
                    let mut dtp: TrackPointId = TrackPointId::NONE;
                    if calc_alg_context
                        .process_context()
                        .label_set(ls)
                        .get_concept_descriptor_by_tag(t, &mut cd, &mut dtp)
                        && calc_alg_context.process_context().con_desc(cd).is_negated()
                            != expected_neg
                    {
                        decided_anti = true;
                        break;
                    }
                }
            }
            if !decided_anti {
                count += 1;
            }
        }
        count
    }

    /// The first `role`-successor of `source` whose label decides NEITHER
    /// polarity of some qualifier operand — the choose rule's both-qualify
    /// candidate (`initializeMergingIndividualNodes`' else-branch, cpp 15931:
    /// `containsIndividualNodeConcepts` false ⇒ some operand ABSENT in both
    /// polarities). A successor carrying an operand with the OPPOSITE polarity
    /// but no absent operand is DECIDED (anti-qualified) and not a candidate.
    pub fn ht_find_both_qualify_successor(
        &mut self,
        source: NodeId,
        role: RoleId,
        concept_linker: &[NegLink<ConceptId>],
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> Option<NodeId> {
        let want: Vec<Cint64> = concept_linker
            .iter()
            .map(|nl| {
                calc_alg_context
                    .ontology_arenas()
                    .concept(nl.target)
                    .get_concept_tag()
            })
            .collect();
        if want.is_empty() {
            return None;
        }
        let mut seen: Vec<NodeId> = Vec::new();
        for (_link, succ) in self.ht_role_successor_links(source, role, calc_alg_context) {
            if seen.contains(&succ) {
                continue;
            }
            seen.push(succ);
            let ls = calc_alg_context
                .process_context()
                .node(succ)
                .use_reapply_con_label_set;
            let mut undecided = false;
            if ls.is_none() {
                undecided = true;
            } else {
                for &t in &want {
                    let mut cd: ConDescId = Id::NONE;
                    let mut dtp: TrackPointId = TrackPointId::NONE;
                    if !calc_alg_context
                        .process_context()
                        .label_set(ls)
                        .get_concept_descriptor_by_tag(t, &mut cd, &mut dtp)
                    {
                        undecided = true;
                        break;
                    }
                }
            }
            if undecided {
                return Some(succ);
            }
        }
        None
    }

    /// Are `indi1` and `indi2` mergeable? `false` iff `indi1`'s active distinct hash
    /// records `indi2` as `owl:differentFrom` (a distinct-edge). Port of the leading
    /// distinct-test of `isIndividualNodesMergeable` (cpp 20714–20726).
    /// Whether `nodes` holds `count` members that the distinct hashes separate
    /// pairwise (a clique of size `count` in the distinctness relation).
    /// Successors created by one `createDistinctSuccessorIndividuals` call
    /// form such a clique, so the first branch of the search finds it at
    /// once. The search is bounded; when the bound is exhausted the answer is
    /// `false`, which only lets the at-least rule create fresh distinct
    /// successors (always permitted).
    pub fn ht_has_pairwise_distinct_subset(
        &self,
        nodes: &[NodeId],
        count: Cint64,
        calc_alg_context: &CalculationAlgorithmContextBase,
    ) -> bool {
        self.ht_find_pairwise_distinct_subset(nodes, count, 100_000, calc_alg_context)
            .is_some()
    }

    pub fn ht_find_pairwise_distinct_subset(
        &self,
        nodes: &[NodeId],
        count: Cint64,
        max_steps: usize,
        calc_alg_context: &CalculationAlgorithmContextBase,
    ) -> Option<Vec<NodeId>> {
        if (nodes.len() as Cint64) < count {
            return None;
        }
        if count <= 0 {
            return Some(Vec::new());
        }
        if count == 1 {
            return Some(vec![nodes[0]]);
        }
        let pc = calc_alg_context.process_context();
        let ids: Vec<Cint64> = nodes
            .iter()
            .map(|&n| pc.node(n).individual_node_id())
            .collect();
        let distinct = |i: usize, j: usize| -> bool {
            let a = pc.node(nodes[i]).use_distinct_hash;
            if a.is_some() && pc.distinct_hash(a).is_individual_distinct(ids[j]) {
                return true;
            }
            let b = pc.node(nodes[j]).use_distinct_hash;
            b.is_some() && pc.distinct_hash(b).is_individual_distinct(ids[i])
        };
        fn extend(
            chosen: &mut Vec<usize>,
            start: usize,
            n: usize,
            count: usize,
            budget: &mut usize,
            distinct: &dyn Fn(usize, usize) -> bool,
        ) -> bool {
            if chosen.len() == count {
                return true;
            }
            for k in start..n {
                if n - k < count - chosen.len() || *budget == 0 {
                    return false;
                }
                *budget -= 1;
                if chosen.iter().all(|&c| distinct(c, k)) {
                    chosen.push(k);
                    if extend(chosen, k + 1, n, count, budget, distinct) {
                        return true;
                    }
                    chosen.pop();
                }
            }
            false
        }
        let mut budget = max_steps;
        let mut chosen = Vec::with_capacity(count as usize);
        if extend(
            &mut chosen,
            0,
            nodes.len(),
            count as usize,
            &mut budget,
            &distinct,
        ) {
            Some(chosen.into_iter().map(|i| nodes[i]).collect())
        } else {
            None
        }
    }

    pub fn ht_individuals_mergeable(
        &self,
        indi1: NodeId,
        indi2: NodeId,
        calc_alg_context: &CalculationAlgorithmContextBase,
    ) -> bool {
        // disHash = indi1->getDistinctHash(false) (the active mUseDistinctHash).
        let dh = calc_alg_context
            .process_context()
            .node(indi1)
            .use_distinct_hash;
        if dh.is_some() {
            let id2 = calc_alg_context
                .process_context()
                .node(indi2)
                .individual_node_id();
            if calc_alg_context
                .process_context()
                .distinct_hash(dh)
                .is_individual_distinct(id2)
            {
                return false;
            }
        }
        // isLabelConceptClashSet (cpp 20741): a same-tag opposite-polarity pair
        // across the two labels makes the pair unmergeable — the pre-test that
        // lets the merge's label union skip any-polarity-contained tags. Without
        // it a ≤n merge would silently drop the polarity clash.
        !self.ht_label_concept_clash_set(indi1, indi2, calc_alg_context)
    }

    /// Descriptor-carrying port of Konclude's
    /// `isIndividualNodesMergeable` (cpp 20790–20827).
    ///
    /// Unlike [`Self::ht_individuals_mergeable`], this is the semantic
    /// mergeability predicate used at a rule application: every negative
    /// verdict carries the dependency that made the merge impossible. This is
    /// essential for dependency-directed backtracking. A clash containing only
    /// the nominal currently being processed makes an independent distinct
    /// edge or opposite label look like a root-level contradiction.
    /// Exact deduped wrapper around [`Self::ht_individuals_mergeable_with_clashes`]
    /// for pairwise merge-check loops: when two nodes are already distinct via a
    /// dependency track point recorded in `seen_distinct_tps`, returns `false`
    /// without materializing a redundant `DistinctEdge` and `ClashDesc` carrying
    /// the same track point. Preserves the exact clash dependency set and
    /// mergeability verdict while avoiding O(n^2) edge materialization on
    /// compact `DistinctGroup`s.
    fn ht_individuals_mergeable_with_clashes_dedup(
        &mut self,
        indi1: NodeId,
        indi2: NodeId,
        clash_descriptors: &mut ClashDescId,
        seen_distinct_tps: &mut Vec<TrackPointId>,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        let dis_tp = {
            let pc = calc_alg_context.process_context();
            let dh = pc.node(indi1).use_distinct_hash;
            if dh.is_some() {
                let id2 = pc.node(indi2).individual_node_id();
                pc.distinct_hash(dh)
                    .distinct_dependency(id2, pc.distinct_edges())
            } else {
                None
            }
        };
        if let Some(tp) = dis_tp {
            if seen_distinct_tps.contains(&tp) {
                return false;
            }
            seen_distinct_tps.push(tp);
        }
        self.ht_individuals_mergeable_with_clashes(
            indi1,
            indi2,
            clash_descriptors,
            calc_alg_context,
        )
    }

    pub fn ht_individuals_mergeable_with_clashes(
        &mut self,
        indi1: NodeId,
        indi2: NodeId,
        clash_descriptors: &mut ClashDescId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        let distinct_edge = calc_alg_context.process_context_mut()
            .node_materialize_distinct_edge(indi1, indi2);
        let distinct_tp = if distinct_edge.is_some() {
            calc_alg_context.process_context().distinct_edge(distinct_edge)
                .get_dependency_track_point()
        } else { TrackPointId::NONE };
        if distinct_edge.is_some() {
            *clash_descriptors = self.create_clashed_individual_distinct_descriptor(
                *clash_descriptors,
                distinct_edge,
                distinct_tp,
                calc_alg_context,
            );
            return false;
        }

        if self.conf_unique_name_assumption {
            let (nominal1, nominal2, tp1, tp2) = {
                let pc = calc_alg_context.process_context();
                (
                    pc.node(indi1).nominal_individual(),
                    pc.node(indi2).nominal_individual(),
                    pc.node(indi1).dependency_track_point(),
                    pc.node(indi2).dependency_track_point(),
                )
            };
            if nominal1.is_some() && nominal2.is_some() && nominal1 != nominal2 {
                let mut indi1_for_clash = indi1;
                *clash_descriptors = self.create_clashed_concept_descriptor(
                    *clash_descriptors,
                    &mut indi1_for_clash,
                    ConDescId::NONE,
                    tp1,
                    calc_alg_context,
                );
                let mut indi2_for_clash = indi2;
                *clash_descriptors = self.create_clashed_concept_descriptor(
                    *clash_descriptors,
                    &mut indi2_for_clash,
                    ConDescId::NONE,
                    tp2,
                    calc_alg_context,
                );
                return false;
            }
        }

        if self.ht_label_concept_clash_set_with_descriptors(
            indi1,
            indi2,
            clash_descriptors,
            calc_alg_context,
        ) {
            return false;
        }

        // areIndividualNodesDisjointRolesMergeable (cpp 20733): merging must
        // not identify the endpoints of a negation edge with those of a
        // positive link of the same role.
        if !self.are_individual_nodes_disjoint_roles_mergeable(
            indi1,
            indi2,
            clash_descriptors,
            calc_alg_context,
        ) {
            return false;
        }

        true
    }

    /// Descriptor-carrying port of the individual-node overload of
    /// `isLabelConceptClashSet` (cpp 20943–21015).
    ///
    /// The smaller label is either probed directly against the larger label or
    /// merge-walked with it, using Konclude's same threshold. Each discovered
    /// opposite-polarity pair contributes BOTH concept descriptors with their
    /// own dependency track points.
    pub fn ht_label_concept_clash_set_with_descriptors(
        &mut self,
        indi1: NodeId,
        indi2: NodeId,
        clash_descriptors: &mut ClashDescId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        let (mut sub_indi, mut super_indi, mut sub_set, mut super_set) = {
            let pc = calc_alg_context.process_context();
            (
                indi1,
                indi2,
                pc.node(indi1).use_reapply_con_label_set,
                pc.node(indi2).use_reapply_con_label_set,
            )
        };
        if sub_set.is_none() || super_set.is_none() {
            return false;
        }
        let (sub_count, super_count) = {
            let pc = calc_alg_context.process_context();
            (
                pc.label_set(sub_set).get_concept_count(),
                pc.label_set(super_set).get_concept_count(),
            )
        };
        if super_count < sub_count {
            std::mem::swap(&mut sub_indi, &mut super_indi);
            std::mem::swap(&mut sub_set, &mut super_set);
        }

        let snapshot = |label_set, ctx: &CalculationAlgorithmContextBase| {
            let pc = ctx.process_context();
            let mut it = pc.label_set_concept_label_set_iterator(label_set, true, false, false);
            let mut entries =
                Vec::with_capacity(pc.label_set(label_set).get_concept_count().max(0) as usize);
            while it.has_value() {
                let con_des = it.get_concept_descriptor();
                if con_des.is_some() {
                    entries.push((
                        it.get_data_tag(pc, ctx.ontology_arenas()),
                        con_des,
                        it.get_dependency_track_point(pc),
                        pc.con_desc(con_des).is_negated(),
                    ));
                }
                it.move_next(pc);
            }
            entries
        };
        let sub_entries = snapshot(sub_set, calc_alg_context);
        let (sub_count, super_count) = {
            let pc = calc_alg_context.process_context();
            (
                pc.label_set(sub_set).get_concept_count(),
                pc.label_set(super_set).get_concept_count(),
            )
        };
        let direct_lookup =
            sub_count.saturating_mul(self.map_comparison_direct_lookup_factor) < super_count;

        let tp_level = |tp: TrackPointId, ctx: &CalculationAlgorithmContextBase| -> Cint64 {
            if tp.is_some() {
                ctx.process_context().track_point(tp).get_branching_tag()
            } else {
                0
            }
        };
        let mut best_clash: Option<(Cint64, ConDescId, TrackPointId, ConDescId, TrackPointId)> =
            None;
        // `KM_CLASH_SET_COMPARE=<file>`: also collect the explanation the
        // function gave before engine10 and count the calls where it differs
        // from the single minimum-level pair (docs/V1.7.0-SPEED.md 4(a)).
        let mut old_pairs: Option<Vec<(ConDescId, TrackPointId, ConDescId, TrackPointId)>> =
            clash_set_compare::enabled().then(Vec::new);
        let mut settled = false;
        if direct_lookup {
            for (tag, sub_con_des, sub_tp, sub_negated) in sub_entries {
                let (super_con_des, super_tp, super_negated) = {
                    let pc = calc_alg_context.process_context();
                    let mut con_des = ConDescId::NONE;
                    let mut dep_track_point = TrackPointId::NONE;
                    let found = pc
                        .label_set(super_set)
                        .get_concept_descriptor_by_tag_in_context(
                            pc,
                            tag,
                            &mut con_des,
                            &mut dep_track_point,
                        );
                    (
                        con_des,
                        dep_track_point,
                        found && con_des.is_some() && pc.con_desc(con_des).is_negated(),
                    )
                };
                if super_con_des.is_some() && sub_negated != super_negated {
                    if let Some(pairs) = old_pairs.as_mut() {
                        // Before engine10 this branch explained the clash by
                        // every opposite pair.
                        pairs.push((sub_con_des, sub_tp, super_con_des, super_tp));
                    }
                    if settled {
                        continue;
                    }
                    let lvl = tp_level(sub_tp, calc_alg_context)
                        .max(tp_level(super_tp, calc_alg_context));
                    if best_clash.is_none_or(|(best_lvl, _, _, _, _)| lvl < best_lvl) {
                        best_clash = Some((lvl, sub_con_des, sub_tp, super_con_des, super_tp));
                        if lvl <= 0 {
                            settled = true;
                            if old_pairs.is_none() {
                                break;
                            }
                        }
                    }
                }
            }
        } else {
            let super_entries = snapshot(super_set, calc_alg_context);
            let mut sub_pos = 0usize;
            let mut super_pos = 0usize;
            while sub_pos < sub_entries.len() && super_pos < super_entries.len() {
                let (sub_tag, sub_con_des, sub_tp, sub_negated) = sub_entries[sub_pos];
                let (super_tag, super_con_des, super_tp, super_negated) = super_entries[super_pos];
                if sub_tag < super_tag {
                    sub_pos += 1;
                } else if super_tag < sub_tag {
                    super_pos += 1;
                } else {
                    if sub_negated != super_negated {
                        if let Some(pairs) = old_pairs.as_mut() {
                            // Before engine10 this branch explained the clash
                            // by the first opposite pair in tag order.
                            if pairs.is_empty() {
                                pairs.push((sub_con_des, sub_tp, super_con_des, super_tp));
                            }
                        }
                        let lvl = tp_level(sub_tp, calc_alg_context)
                            .max(tp_level(super_tp, calc_alg_context));
                        if best_clash.is_none_or(|(best_lvl, _, _, _, _)| lvl < best_lvl) {
                            best_clash = Some((lvl, sub_con_des, sub_tp, super_con_des, super_tp));
                            if lvl <= 0 {
                                break;
                            }
                        }
                    }
                    sub_pos += 1;
                    super_pos += 1;
                }
            }
        }
        if let Some(pairs) = old_pairs.as_ref() {
            clash_set_compare::record(best_clash.map(|(_, a, b, c, d)| (a, b, c, d)), pairs);
        }
        if let Some((_, sub_con_des, sub_tp, super_con_des, super_tp)) = best_clash {
            *clash_descriptors = self.create_clashed_concept_descriptor(
                *clash_descriptors,
                &mut sub_indi,
                sub_con_des,
                sub_tp,
                calc_alg_context,
            );
            *clash_descriptors = self.create_clashed_concept_descriptor(
                *clash_descriptors,
                &mut super_indi,
                super_con_des,
                super_tp,
                calc_alg_context,
            );
            return true;
        }
        false
    }

    /// Port of `isLabelConceptClashSet` (the `CIndividualProcessNode*` pair
    /// overload, cpp 20867–20934): true iff the two labels contain the SAME
    /// concept tag with OPPOSITE polarity.
    ///
    /// KONCLUDE-PORT-NOTE[api]: the clash-descriptor accumulation is threaded by
    /// the caller in the C++ (the collected descriptors feed the at-most clash);
    /// the port's greedy at-most path raises its own clash descriptor, so only
    /// the boolean verdict is ported. The C++ direct-lookup branch collects the
    /// clash but forgets to return true (the sorted-walk branch returns) — the
    /// port returns true from both, matching the evident intent and the caller's
    /// use of the verdict.
    pub fn ht_label_concept_clash_set(
        &self,
        indi1: NodeId,
        indi2: NodeId,
        calc_alg_context: &CalculationAlgorithmContextBase,
    ) -> bool {
        let pc = calc_alg_context.process_context();
        let ls1 = pc.node(indi1).use_reapply_con_label_set;
        let ls2 = pc.node(indi2).use_reapply_con_label_set;
        if ls1.is_none() || ls2.is_none() {
            return false;
        }
        // iterate the smaller set, look up in the larger (the C++ swap). The maps
        // are keyed by REAL concept tags at insert, so probe by tag and compare
        // polarity explicitly (ls1::has_concept is a W2-DEFER stub — raw-index key
        // + always-false negation — and must not be used here).
        let (sub, sup) =
            if pc.label_set(ls1).get_concept_count() <= pc.label_set(ls2).get_concept_count() {
                (ls1, ls2)
            } else {
                (ls2, ls1)
            };
        for (tag, data) in pc.label_set(sub).concept_des_dep_map.iter() {
            let cd = data.concept_descriptor;
            if cd.is_none() {
                continue;
            }
            let neg = pc.con_desc(cd).is_negated();
            if pc
                .label_set(sup)
                .concept_des_dep_map
                .get(tag)
                .map_or(false, |d| {
                    d.concept_descriptor.is_some()
                        && pc.con_desc(d.concept_descriptor).is_negated() != neg
                })
            {
                return true;
            }
        }
        false
    }

    /// Read-only preferred-key probe for the existing main-map clash test.
    /// A hit proves the same boolean result as the full scan; a miss carries
    /// no meaning and must fall through to the existing mergeability checks.
    pub(super) fn ht_main_labels_clash_at_tag(
        &self,
        indi1: NodeId,
        indi2: NodeId,
        tag: Cint64,
        calc_alg_context: &CalculationAlgorithmContextBase,
    ) -> bool {
        let pc = calc_alg_context.process_context();
        let ls1 = pc.node(indi1).use_reapply_con_label_set;
        let ls2 = pc.node(indi2).use_reapply_con_label_set;
        if ls1.is_none() || ls2.is_none() {
            return false;
        }
        let Some(first) = pc.label_set(ls1).concept_des_dep_map.get(&tag) else {
            return false;
        };
        let Some(second) = pc.label_set(ls2).concept_des_dep_map.get(&tag) else {
            return false;
        };
        first.concept_descriptor.is_some()
            && second.concept_descriptor.is_some()
            && pc.con_desc(first.concept_descriptor).is_negated()
                != pc.con_desc(second.concept_descriptor).is_negated()
    }

    /// The merge/clash spine of `applyATMOSTRule` / the PAIRWISE merge branching
    /// `mergeMergingIndividualNodesPairwise` (cpp 14861–15006 / 15044–15093).
    /// Gather the `role`-successors carrying the qualifier; while they exceed the
    /// bound, enumerate every MERGEABLE pair: which pair merges is a
    /// NON-DETERMINISTIC choice (Konclude forks one `createMergeBranchingTask`
    /// per pair) — the port pushes an `AtMostMerge` branch point whose
    /// alternatives are the pairs, performs pair 0 (the pair the previous greedy
    /// realisation merged, so deterministic runs are unchanged), and loops to
    /// re-check the bound; backtracking (u02 `advance_atmost_merge_alternative`)
    /// tries the sibling pairs. No mergeable pair at all ⇒ the at-most CLASH.
    ///
    /// Every merge branch point OWNS a branch epoch, even when the global
    /// in-process COW is off: a merge mutates labels / links / distinct hashes
    /// across nodes, which the single-node label snapshot cannot undo — the
    /// previous epoch-less greedy merge leaked refuted alternatives' merges into
    /// their siblings and manufactured spurious unsats (measured: ore_ont_12653
    /// `X ⊑ Path` spurious family — a definer pulled into the root by an
    /// unrolled-back merge).
    ///
    /// The NN-rule of Konclude's at-most handling (docs/HYBRID-CB-HT.md
    /// section 22). It applies at a NOMINAL node `x` carrying `≤n R.C`
    /// (`n ≥ 1`) when one of its qualified `R`-neighbours is a blockable node
    /// that `x` did not create, i.e. a tree node that reaches the nominal
    /// from outside (its successor merged into `x`, or it was linked to `x`
    /// through `∃p.{x}`). Such a neighbour must not stay blockable: a sibling
    /// blocked by it would be unravelled into a copy that is one more
    /// `R`-neighbour of `x`, which the bound forbids (f1008, f439).
    ///
    /// * Unqualified `≤1 R` (Konclude delegates it to `applyFUNCTIONALRule`,
    ///   cpp 14741-14870): the pre-scan (cpp 14756-14777) sets
    ///   `requiresNNRule` when some `R`-link was created by another node and
    ///   picks the first nominal successor as the merge target; without one,
    ///   `createNominalsSuccessorIndividuals(..., 1)` (cpp 22314-22331)
    ///   creates a fresh nominal `R`-successor (cpp 14780-14789). Every other
    ///   `R`-successor is then merged into the target under a FUNCTIONAL
    ///   dependency (cpp 14812-14857), deterministically; an unmergeable one
    ///   is the functional clash (cpp 14858-14863). The port applies this arm
    ///   only when a blockable successor exists: with nominal successors only,
    ///   the NN-rule creates nothing and the at-most merge below is the old,
    ///   equivalent route.
    /// * Every other at-most (Konclude's `mergeMergingIndividualNodes` with
    ///   `fixedNominalMerging`, cpp 15201-15240, and lazy new nominals,
    ///   `mConfLazyNewNominalGeneration`, on by default, cpp 15335-15470):
    ///   when a qualified candidate is blockable and the creator of its link
    ///   (`isCandidateBlockableAndCreator`), every blockable qualified
    ///   candidate is moved into a fresh nominal node
    ///   (`getIntoEmptyMergedIndividualNode(candidate, true, x, ...)`,
    ///   cpp 21047-21063). Konclude does this for the candidates that take a
    ///   new representative and merges the rest into representatives; the
    ///   port converts every blockable candidate and leaves the identification
    ///   to the at-most merge branching that follows, which branches over
    ///   every mergeable pair (a superset of Konclude's alternatives).
    fn ht_apply_nn_rule(
        &mut self,
        process_indi: &mut NodeId,
        role: RoleId,
        concept_linker: &[NegLink<ConceptId>],
        negate: bool,
        cardinality: Cint64,
        dep_track_point: TrackPointId,
        con_des: ConDescId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> NnRuleOutcome {
        if cardinality <= 0 || super::ht_no_nn_rule() {
            return NnRuleOutcome::NotApplicable;
        }
        let x = *process_indi;
        let (x_nominal, x_id, x_gone) = {
            let n = calc_alg_context.process_context().node(x);
            (
                n.is_nominal_individual_node(),
                n.individual_node_id(),
                n.has_merged_into_individual_node_id()
                    || n.has_purged_blocked_processing_restriction_flags(),
            )
        };
        if !x_nominal || x_gone {
            return NnRuleOutcome::NotApplicable;
        }
        let trace = super::ht_nn_trace_enabled();
        let creator_id = |ctx: &CalculationAlgorithmContextBase, link: EdgeId| -> Option<Cint64> {
            let c = ctx.process_context().edge(link).get_creator_individual();
            if c.is_none() {
                None
            } else {
                Some(ctx.process_context().node(c).individual_node_id())
            }
        };
        let functional = cardinality == 1 && concept_linker.is_empty();
        if functional {
            // --- applyFUNCTIONALRule pre-scan (cpp 14756-14777).
            let links = self.ht_role_successor_links(x, role, calc_alg_context);
            if links.is_empty() {
                return NnRuleOutcome::NotApplicable;
            }
            let mut requires_nn = false;
            let mut nn_tp = TrackPointId::NONE;
            let mut first: Option<(EdgeId, NodeId)> = None;
            let mut has_blockable = false;
            let x_level = calc_alg_context.process_context().node(x).individual_nominal_level();
            for &(link, succ) in &links {
                if !requires_nn && creator_id(calc_alg_context, link) != Some(x_id) {
                    requires_nn = true;
                    nn_tp = calc_alg_context.process_context().edge(link).get_dependency_track_point();
                }
                let n = calc_alg_context.process_context().node(succ);
                // The merge target is a nominal of level at most
                // `level x + 1` (Lean `RStep.ni`); Konclude takes the first
                // nominal successor of any level.
                if first.is_none()
                    && n.is_nominal_individual_node()
                    && n.individual_nominal_level() <= x_level + 1
                {
                    first = Some((link, succ));
                }
                if n.is_blockable_individual() {
                    has_blockable = true;
                }
            }
            if !requires_nn || !has_blockable {
                return NnRuleOutcome::NotApplicable;
            }
            let (mut first_link, mut target) = match first {
                Some(f) => f,
                None => {
                    // createNominalsSuccessorIndividuals(processIndi,
                    //   role->getIndirectSuperRoleList(), role, ..., nnRequireDepTrackPoint, 1)
                    let created = self.create_nominals_successor_individuals(
                        x,
                        &self.ht_nn_role_linker(role, calc_alg_context),
                        role,
                        &[],
                        false,
                        nn_tp,
                        1,
                        calc_alg_context,
                    );
                    if calc_alg_context.has_pending_signal() {
                        return NnRuleOutcome::Signalled;
                    }
                    let Some(&(nom, anc_link)) = created.first() else {
                        return NnRuleOutcome::NotApplicable;
                    };
                    let link = if anc_link.is_some() {
                        anc_link
                    } else {
                        match self
                            .ht_role_successor_links(x, role, calc_alg_context)
                            .into_iter()
                            .find(|&(_, n)| n == nom)
                        {
                            Some((l, _)) => l,
                            None => return NnRuleOutcome::NotApplicable,
                        }
                    };
                    if trace {
                        eprintln!(
                            "NN-RULE functional: nominal {} created as {} successor of nominal {}",
                            calc_alg_context.process_context().node(nom).individual_node_id(),
                            calc_alg_context.ontology_arenas().role(role).get_role_tag(),
                            x_id
                        );
                    }
                    (link, nom)
                }
            };
            // --- the merge loop (cpp 14812-14864): every other R-successor
            // into the target, re-gathered after each merge. A merge can
            // bring further successors: the links of the node merged away,
            // for an individual also those of its record. So the loop ends
            // only when no other successor is left. Each merge removes a node
            // and makes none; should the guard be reached all the same, the
            // at-most merge of the caller goes on with the rest.
            let mut remaining_merges = calc_alg_context.process_context().node_count() + 1;
            loop {
                {
                    let n = calc_alg_context.process_context().node(*process_indi);
                    if n.has_purged_blocked_processing_restriction_flags()
                        || n.has_merged_into_individual_node_id()
                    {
                        break;
                    }
                }
                target = self.get_up_to_date_individual(target, calc_alg_context);
                let next = self
                    .ht_role_successor_links(*process_indi, role, calc_alg_context)
                    .into_iter()
                    .find(|&(_, n)| n != target);
                let Some((link, succ)) = next else { break };
                if remaining_merges == 0 {
                    return NnRuleOutcome::NotApplicable;
                }
                remaining_merges -= 1;
                let mut clashes: super::super::process::ClashDescId = Id::NONE;
                if self.ht_individuals_mergeable_with_clashes(target, succ, &mut clashes, calc_alg_context) {
                    let mut pi = *process_indi;
                    self.set_individual_node_concept_label_set_modified(&mut pi, calc_alg_context);
                    let first_tp = calc_alg_context.process_context().edge(first_link).get_dependency_track_point();
                    let link_tp = calc_alg_context.process_context().edge(link).get_dependency_track_point();
                    let mut next_tp = TrackPointId::NONE;
                    let mut pi = *process_indi;
                    self.create_functional_dependency(
                        &mut next_tp,
                        &mut pi,
                        con_des,
                        dep_track_point,
                        first_tp,
                        link_tp,
                        calc_alg_context,
                    );
                    let merge_tp = if next_tp.is_some() { next_tp } else { dep_track_point };
                    let mut into = target;
                    let mut from = succ;
                    let merged = self.get_merged_individual_nodes(&mut into, &mut from, merge_tp, calc_alg_context);
                    if calc_alg_context.has_pending_signal() {
                        return NnRuleOutcome::Signalled;
                    }
                    let gone = if merged == target { succ } else { target };
                    if trace {
                        eprintln!(
                            "NN-RULE functional: merged {} into {} at nominal {}",
                            calc_alg_context.process_context().node(gone).individual_node_id(),
                            calc_alg_context.process_context().node(merged).individual_node_id(),
                            x_id
                        );
                    }
                    self.ht_relocate_incoming_links(*process_indi, gone, merged, merge_tp, calc_alg_context);
                    if calc_alg_context.has_pending_signal() {
                        return NnRuleOutcome::Signalled;
                    }
                    if merged == succ {
                        first_link = link;
                    }
                    target = merged;
                } else {
                    if calc_alg_context.has_pending_signal() {
                        return NnRuleOutcome::Signalled;
                    }
                    let mut pi = *process_indi;
                    let clash = self.create_clashed_concept_descriptor(
                        clashes,
                        &mut pi,
                        con_des,
                        dep_track_point,
                        calc_alg_context,
                    );
                    let clash = self.ht_create_individual_merge_causing_descriptors(
                        clash, target, first_link, &[], calc_alg_context,
                    );
                    let clash = self.ht_create_individual_merge_causing_descriptors(
                        clash, succ, link, &[], calc_alg_context,
                    );
                    calc_alg_context.raise_clash(clash);
                    return NnRuleOutcome::Signalled;
                }
            }
            return NnRuleOutcome::Functional;
        }

        // --- The restricted new-nominal step (Lean `RStep.ni`, NStrat.lean;
        // docs/KONCLUDE-PORT-FIXES.md, task 3), in place of Konclude's
        // fixed distinct set with its slot budget (cpp 15201-15257,
        // 15331-15560). A side (lateral) candidate is a qualified blockable
        // `R`-neighbour `y` of the nominal `x` that `x` did not create (it
        // reaches `x` from outside; the probe root is one). For the first
        // side candidate the step branches over
        //   (a) merging `y` into a nominal `R`-neighbour `z` of `x` with the
        //       qualifier whose nominal level is at most `level x + 1` (one
        //       alternative per mergeable `z`), and
        //   (b) turning `y` into a new nominal of level `level x + 1`, the
        //       `i`-th one made for `(x, ≤)`, unequal to every such `z`
        //       (`ht_nn_make_representative`).
        // The step applies whatever the count; while a side candidate is
        // left, the pairwise at-most merge below does not run, so a `≤` merge
        // at a nominal never takes a side candidate. Nominal neighbours and
        // the nominal's own blockable successors are left to that merge,
        // whose nominal pairs keep the lower level (`ht_orient_nominal_merge_pair`).
        // More than `n` new nominals are pairwise unequal and qualified, so
        // the at-most rule clashes on them: the step cannot repeat without
        // bound at one `(x, ≤)`.
        let qualified = self.ht_role_successors_with_concepts(
            x,
            role,
            concept_linker,
            negate,
            calc_alg_context,
        );
        let x_level = calc_alg_context.process_context().node(x).individual_nominal_level();
        let links = self.ht_role_successor_links(x, role, calc_alg_context);
        let cand = links.iter().find_map(|&(link, succ)| {
            let node = calc_alg_context.process_context().node(succ);
            let side = qualified.contains(&succ)
                && node.is_blockable_individual()
                && !node.has_merged_into_individual_node_id()
                && !node.has_purged_blocked_processing_restriction_flags()
                && creator_id(calc_alg_context, link) != Some(x_id);
            if side { Some(succ) } else { None }
        });
        let Some(cand) = cand else {
            return NnRuleOutcome::NotApplicable;
        };
        let zs = self.ht_nn_level_targets(x, cand, &qualified, calc_alg_context);
        let mut mergeable: Vec<NodeId> = Vec::new();
        for &z in &zs {
            let mut scratch: ClashDescId = Id::NONE;
            if self.ht_individuals_mergeable_with_clashes(z, cand, &mut scratch, calc_alg_context) {
                mergeable.push(z);
            }
            if calc_alg_context.has_pending_signal() {
                return NnRuleOutcome::Signalled;
            }
        }
        // Alternative order as before: the merges first (last target
        // first, Konclude's prepended task list), the new nominal last;
        // `KM_HT_NN_DISTINCT_FIRST` puts the new nominal first.
        let mut alternatives: Vec<(NodeId, NodeId)> = Vec::new();
        let distinct_first = super::ht_nn_distinct_first();
        if distinct_first {
            alternatives.push((NodeId::NONE, cand));
        }
        for &z in mergeable.iter().rev() {
            alternatives.push((z, cand));
        }
        if !distinct_first {
            alternatives.push((NodeId::NONE, cand));
        }
        if trace {
            eprintln!(
                "NN-RULE atmost: candidate {} at nominal {} level {} (card {}, targets {}, mergeable {})",
                calc_alg_context.process_context().node(cand).individual_node_id(),
                x_id,
                x_level,
                cardinality,
                zs.len(),
                mergeable.len()
            );
        }
        let _ = dep_track_point;
        NnRuleOutcome::Decide { cand, reps: zs, alternatives }
    }

    /// The merge targets of the restricted new-nominal step at `x` for the
    /// side candidate `cand`: the qualified nominal `R`-neighbours of `x`
    /// (`qualified`, already filtered by the qualifier) of nominal level at
    /// most `level x + 1`, up to date and alive, without `cand`.
    fn ht_nn_level_targets(
        &self,
        x: NodeId,
        cand: NodeId,
        qualified: &[NodeId],
        calc_alg_context: &CalculationAlgorithmContextBase,
    ) -> Vec<NodeId> {
        let pc = calc_alg_context.process_context();
        let max_level = pc.node(x).individual_nominal_level() + 1;
        let mut zs: Vec<NodeId> = Vec::new();
        for &z in qualified {
            let node = pc.node(z);
            if z == cand
                || zs.contains(&z)
                || !node.is_nominal_individual_node()
                || node.has_merged_into_individual_node_id()
                || node.has_purged_blocked_processing_restriction_flags()
                || node.individual_nominal_level() > max_level
            {
                continue;
            }
            zs.push(z);
        }
        zs
    }

    /// The new-representative alternative of one NN-rule decision (section
    /// 24): Konclude's distinct branch (`createDistinctBranchingTask` with
    /// `createAsNominal`, cpp 15582-15625, or the deterministic arm cpp
    /// 15430-15470). A nominal candidate joins the distinct set as it is; a
    /// blockable one is moved into a fresh nominal node by
    /// `getIntoEmptyMergedIndividualNode(candidate, true, x, ...)` (cpp
    /// 21047-21063), which is queued. Either way one slot is spent.
    pub(super) fn ht_nn_make_representative(
        &mut self,
        x: NodeId,
        cand: NodeId,
        role: RoleId,
        concept_linker: &[NegLink<ConceptId>],
        con_des: ConDescId,
        negate: bool,
        merge_tp: TrackPointId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        let concept = calc_alg_context.process_context().con_desc(con_des).get_concept();
        let cand = self.get_up_to_date_individual(cand, calc_alg_context);
        // The merge targets of the decision (`ht_nn_level_targets`), read
        // before the conversion: the state is the one the decision saw.
        let qualified = self.ht_role_successors_with_concepts(
            x,
            role,
            concept_linker,
            negate,
            calc_alg_context,
        );
        let zs = self.ht_nn_level_targets(x, cand, &qualified, calc_alg_context);
        let rep = if calc_alg_context.process_context().node(cand).is_nominal_individual_node() {
            cand
        } else {
            let mut pi = x;
            self.set_individual_node_concept_label_set_modified(&mut pi, calc_alg_context);
            let succ_tp = calc_alg_context.process_context().node(cand).dependency_track_point();
            let mut c = cand;
            let nominal = self.get_into_empty_merged_individual_node(
                &mut c,
                true,
                x,
                merge_tp,
                calc_alg_context,
            );
            if calc_alg_context.has_pending_signal() {
                return;
            }
            // Merge phase 7 (cpp 21440-21442, deferred in the port's merge):
            // an empty merge target inherits the merged node's creation
            // dependency, here joined with the conversion's.
            if succ_tp.is_some()
                && calc_alg_context
                    .process_context()
                    .node(nominal)
                    .dependency_track_point()
                    .is_none()
            {
                let mut node_tp = TrackPointId::NONE;
                let mut nm = nominal;
                self.create_merged_individual_dependency(
                    &mut node_tp,
                    &mut nm,
                    merge_tp,
                    succ_tp,
                    calc_alg_context,
                );
                let node_tp = if node_tp.is_some() { node_tp } else { succ_tp };
                calc_alg_context
                    .process_context_mut()
                    .node_mut(nominal)
                    .set_dependency_track_point(node_tp);
            }
            if super::ht_nn_trace_enabled() {
                eprintln!(
                    "NN-RULE atmost: blockable {} moved into new nominal {} at nominal {} (level {})",
                    calc_alg_context.process_context().node(cand).individual_node_id(),
                    calc_alg_context.process_context().node(nominal).individual_node_id(),
                    calc_alg_context.process_context().node(x).individual_node_id(),
                    calc_alg_context.process_context().node(nominal).individual_nominal_level(),
                );
            }
            self.ht_relocate_incoming_links(x, cand, nominal, merge_tp, calc_alg_context);
            if calc_alg_context.has_pending_signal() {
                return;
            }
            self.add_individual_to_processing_queue(nominal, calc_alg_context);
            if calc_alg_context.has_pending_signal() {
                return;
            }
            nominal
        };
        // The new nominal is unequal to every merge target of the decision
        // (`RStep.ni`), under the alternative's dependency.
        for z in zs {
            let z = self.get_up_to_date_individual(z, calc_alg_context);
            if z != rep {
                self.ht_make_individuals_distinct(&[rep, z], merge_tp, calc_alg_context);
            }
        }
        // The `i`-th new nominal of `(x, ≤)`: the Lean step names it by the
        // position `niPos x k i`; the port records the list per restriction
        // (journaled with `x`), which gives `i`.
        let pos = calc_alg_context
            .process_context()
            .node(x)
            .nn_atmost_states
            .iter()
            .position(|s| s.concept == concept && s.negate == negate);
        let states = &mut calc_alg_context.process_context_mut().node_mut(x).nn_atmost_states;
        let idx = match pos {
            Some(i) => i,
            None => {
                states.push(super::super::process::node::NnAtmostState {
                    concept,
                    negate,
                    reps: Vec::new(),
                    slots: 0,
                    base_tp: TrackPointId::NONE,
                    relocation_tps: Vec::new(),
                });
                states.len() - 1
            }
        };
        states[idx].reps.push(rep);
        if super::ht_nn_trace_enabled() {
            let i = calc_alg_context.process_context().node(x).nn_atmost_states[idx].reps.len() - 1;
            eprintln!(
                "NN-RULE atmost: new nominal {} is position ({}, {}, {})",
                calc_alg_context.process_context().node(rep).individual_node_id(),
                calc_alg_context.process_context().node(x).individual_node_id(),
                calc_alg_context.ontology_arenas().concept(concept).get_concept_tag(),
                i
            );
        }
    }

    /// The direction of an NN-rule merge of candidate `cand` into
    /// representative `rep`, as `getMergedIndividualNodes(rep, cand)` decides
    /// it (cpp 20993-21038; the constructed node is never a candidate here):
    /// a blockable candidate merges into the nominal representative; between
    /// nominals the lower nominal level survives, and on equal levels the
    /// higher node id. Returns `(into, from)`.
    /// The NN state's `baseDepTrackPoint` for the at-most `con_des` at `x`
    /// (section 24), `NONE` before the first decision.
    pub(super) fn ht_nn_base_track_point(
        &self,
        x: NodeId,
        con_des: ConDescId,
        negate: bool,
        calc_alg_context: &CalculationAlgorithmContextBase,
    ) -> TrackPointId {
        let pc = calc_alg_context.process_context();
        let concept = pc.con_desc(con_des).get_concept();
        pc.node(x)
            .nn_atmost_states
            .iter()
            .find(|s| s.concept == concept && s.negate == negate)
            .map(|s| s.base_tp)
            .unwrap_or(TrackPointId::NONE)
    }

    /// The merge dependencies of the representatives the NN state of the
    /// at-most `con_des` at `x` lost (section 24).
    pub(super) fn ht_nn_relocation_track_points(
        &self,
        x: NodeId,
        con_des: ConDescId,
        negate: bool,
        calc_alg_context: &CalculationAlgorithmContextBase,
    ) -> Vec<TrackPointId> {
        let pc = calc_alg_context.process_context();
        let concept = pc.con_desc(con_des).get_concept();
        pc.node(x)
            .nn_atmost_states
            .iter()
            .find(|s| s.concept == concept && s.negate == negate)
            .map(|s| s.relocation_tps.clone())
            .unwrap_or_default()
    }

    /// Record the track point of the alternative that decides the current
    /// candidate as the set's `baseDepTrackPoint` (cpp 15453-15455; the port
    /// records it for every alternative, a superset of Konclude's chain).
    pub(super) fn ht_nn_set_base_track_point(
        &mut self,
        x: NodeId,
        con_des: ConDescId,
        negate: bool,
        tp: TrackPointId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        if tp.is_none() {
            return;
        }
        let concept = calc_alg_context.process_context().con_desc(con_des).get_concept();
        let pos = calc_alg_context
            .process_context()
            .node(x)
            .nn_atmost_states
            .iter()
            .position(|s| s.concept == concept && s.negate == negate);
        if let Some(i) = pos {
            calc_alg_context.process_context_mut().node_mut(x).nn_atmost_states[i].base_tp = tp;
        }
    }

    fn ht_nn_merge_direction(
        &self,
        rep: NodeId,
        cand: NodeId,
        calc_alg_context: &CalculationAlgorithmContextBase,
    ) -> (NodeId, NodeId) {
        let pc = calc_alg_context.process_context();
        let (nr, nc) = (pc.node(rep), pc.node(cand));
        let switch = if nr.is_nominal_individual_node() && nc.is_nominal_individual_node() {
            nc.individual_nominal_level() < nr.individual_nominal_level()
                || (nc.individual_nominal_level() == nr.individual_nominal_level()
                    && nc.individual_node_id() > nr.individual_node_id())
        } else {
            !nr.is_nominal_individual_node() && nc.is_nominal_individual_node()
        };
        if switch {
            (cand, rep)
        } else {
            (rep, cand)
        }
    }

    /// Whether `x` has a live `role`-link to a blockable node that `x` did
    /// not create: the situation in which the NN-rule of `ht_apply_nn_rule`
    /// can apply at a nominal `x` (both arms test a subset of it).
    pub(crate) fn ht_nn_rule_candidate_link(
        &self,
        x: NodeId,
        role: RoleId,
        calc_alg_context: &CalculationAlgorithmContextBase,
    ) -> bool {
        if super::ht_no_nn_rule() {
            return false;
        }
        let pc = calc_alg_context.process_context();
        let x_id = pc.node(x).individual_node_id();
        self.ht_role_successor_links(x, role, calc_alg_context)
            .into_iter()
            .any(|(link, succ)| {
                let creator = pc.edge(link).get_creator_individual();
                pc.node(succ).is_blockable_individual()
                    && (creator.is_none() || pc.node(creator).individual_node_id() != x_id)
            })
    }

    /// The merge direction of one at-most pair `(into, from)` when a nominal
    /// is involved, as `getMergedIndividualNodes` decides it (cpp
    /// 20993-21038): a blockable node merges into a nominal, and of two
    /// nominals of different nominal levels the deeper one merges into the
    /// shallower. Every other pair keeps the order of the successor scan.
    /// Pairs of a nominal and a blockable node keep the nominal, which is what
    /// bounds the NN-rule's new nominals (section 22); nominal levels differ
    /// only for nominals the NN-rule created.
    pub(super) fn ht_orient_nominal_merge_pair(
        &self,
        a: NodeId,
        b: NodeId,
        calc_alg_context: &CalculationAlgorithmContextBase,
    ) -> (NodeId, NodeId) {
        if super::ht_no_nn_rule() {
            return (a, b);
        }
        let pc = calc_alg_context.process_context();
        let (na, nb) = (pc.node(a), pc.node(b));
        match (na.is_nominal_individual_node(), nb.is_nominal_individual_node()) {
            (false, true) => (b, a),
            (true, true) if nb.individual_nominal_level() < na.individual_nominal_level() => (b, a),
            _ => (a, b),
        }
    }

    /// `role->getIndirectSuperRoleList()` for a created successor, made
    /// reflexive as at the at-least creation.
    fn ht_nn_role_linker(
        &self,
        role: RoleId,
        calc_alg_context: &CalculationAlgorithmContextBase,
    ) -> Vec<NegLink<RoleId>> {
        let mut role_linker = calc_alg_context
            .ontology_arenas()
            .role(role)
            .get_indirect_super_role_list()
            .to_vec();
        if !role_linker.iter().any(|link| !link.negated && link.target == role) {
            role_linker.insert(0, NegLink { target: role, negated: false });
        }
        role_linker
    }

    /// KONCLUDE-PORT-NOTE[api]: the NN-rule runs first (`ht_apply_nn_rule`,
    /// section 22); the choose-triggering for
    /// neither-polarity successors (cpp 15934+) is the pending completeness half.
    pub fn ht_apply_atmost_merge(
        &mut self,
        process_indi: &mut NodeId,
        role: RoleId,
        concept_linker: &[NegLink<ConceptId>],
        negate: bool,
        cardinality: Cint64,
        dep_track_point: TrackPointId,
        con_des: ConDescId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        let watch = super::bridge_watch_merge_enabled();
        loop {
            // --- choose rule (`qualifyMergingIndividualNodes`, cpp 15677–15816).
            // A `role`-successor whose label decides NEITHER polarity of the
            // qualifier is qualified BEFORE any merging — regardless of the
            // current qualified count (in the positive alternative it becomes a
            // merge candidate and can push the count over the bound; skipping
            // undecided successors loses that refutation = incompleteness).
            // One candidate per iteration (Konclude forks + reapplication
            // re-fires for the rest).
            if !concept_linker.is_empty() {
                if let Some(qsucc) = self.ht_find_both_qualify_successor(
                    *process_indi,
                    role,
                    concept_linker,
                    calc_alg_context,
                ) {
                    // KM_BRIDGE_WATCH_ATMOST: identify the at-most driving a
                    // choose qualification (concept/role/bound/negate + the
                    // at-most descriptor's own track point tag).
                    if super::bridge_watch_atmost_enabled() && self.ddb_analysis_dumps < 12 {
                        self.ddb_analysis_dumps += 1;
                        let am_tag = calc_alg_context
                            .process_context()
                            .con_desc(con_des)
                            .get_concept();
                        let am_tag = calc_alg_context
                            .ontology_arenas()
                            .concept(am_tag)
                            .get_concept_tag();
                        let quals: Vec<String> = concept_linker
                            .iter()
                            .map(|nl| {
                                format!(
                                    "{}{}",
                                    if nl.negated { "¬" } else { "" },
                                    calc_alg_context
                                        .ontology_arenas()
                                        .concept(nl.target)
                                        .get_concept_tag()
                                )
                            })
                            .collect();
                        let dep_tag = if dep_track_point.is_some() {
                            calc_alg_context
                                .process_context()
                                .track_point(dep_track_point)
                                .process_tag
                        } else {
                            -1
                        };
                        eprintln!(
                            "WATCH-ATMOST choose: atmost_tag={} card={} negate={} role_tag={} quals=[{}] parent=n{} succ=n{} dep_tag={}",
                            am_tag,
                            cardinality,
                            negate,
                            calc_alg_context.ontology_arenas().role(role).get_role_tag(),
                            quals.join(","),
                            process_indi.index(),
                            qsucc.index(),
                            dep_tag
                        );
                    }
                    // `createQUALIFYDependency` — the decision node.
                    let qualify_dep: DependencyId = {
                        let mut pi = *process_indi;
                        self.create_qualify_dependency(
                            &mut pi,
                            con_des,
                            dep_track_point,
                            calc_alg_context,
                        )
                    };
                    // `qualifyDepNode->addBranchClashes(clashDes)` with the
                    // qualified successor's LINK descriptor (cpp 15711–15716):
                    // the choose decision's refutation must carry the link's
                    // branch taint.
                    if let Some(&(qlink, _)) = self
                        .ht_role_successor_links(*process_indi, role, calc_alg_context)
                        .iter()
                        .find(|&&(_, n)| n == qsucc)
                    {
                        let qlink_tp = calc_alg_context
                            .process_context()
                            .edge(qlink)
                            .get_dependency_track_point();
                        let qclash = self.create_clashed_individual_link_descriptor(
                            Id::NONE,
                            qlink,
                            qlink_tp,
                            calc_alg_context,
                        );
                        self.ht_add_branch_clashes(qualify_dep, qclash, calc_alg_context);
                    }
                    let parent_used_branch_node = calc_alg_context.base.used_branch_tree_node;
                    if cardinality <= 0 {
                        // ≤0 R.C: only the NEGATED qualification is consistent —
                        // deterministic (cpp 15721–15733, "qualify only negated").
                        let tps = self.ht_mint_alternative_track_points(
                            qualify_dep,
                            1,
                            parent_used_branch_node,
                            calc_alg_context,
                        );
                        let add_tp = tps.first().copied().unwrap_or(dep_track_point);
                        for nl in concept_linker {
                            if calc_alg_context.has_pending_signal() {
                                return;
                            }
                            let mut s = qsucc;
                            self.add_concept_to_individual(
                                nl.target,
                                !nl.negated,
                                &mut s,
                                add_tp,
                                true,
                                true,
                                calc_alg_context,
                            );
                        }
                        self.add_individual_to_processing_queue(qsucc, calc_alg_context);
                        if calc_alg_context.has_pending_signal() {
                            return;
                        }
                        continue;
                    }
                    // choose branching: alternative 0 = ¬C (qualNeg = true first),
                    // alternative 1 = C. Own-epoch: the qualification's downstream
                    // derivations must be undone before the sibling alternative.
                    if self.defer_atmost_branching && con_des.is_some() {
                        self.deferred_or_branchings.push((
                            *process_indi,
                            con_des,
                            dep_track_point,
                        ));
                        return;
                    }
                    let parent_branch: BranchNodeId = self
                        .or_branch_stack
                        .last()
                        .map(|bp| bp.branch_node)
                        .unwrap_or(BranchNodeId::NONE);
                    let root_branch: BranchNodeId = self
                        .or_branch_stack
                        .first()
                        .map(|bp| bp.branch_node)
                        .unwrap_or(BranchNodeId::NONE);
                    let alt_track_points = self.ht_mint_alternative_track_points(
                        qualify_dep,
                        2,
                        parent_used_branch_node,
                        calc_alg_context,
                    );
                    let branch_node: BranchNodeId = calc_alg_context
                        .process_context_mut()
                        .alloc_branch_node(BranchTreeNode {
                            process_tag: 0,
                            parent_node: parent_branch,
                            root_node: root_branch,
                            branched_dep_track_point: Id::NONE,
                            sat_calc_task: INVALID,
                        });
                    let node_count_at_push = calc_alg_context.process_context().node_count();
                    let first_alt_tp = alt_track_points.first().copied().unwrap_or(Id::NONE);
                    if !self.branch_epoch_within_budget(calc_alg_context) {
                        return;
                    }
                    calc_alg_context.push_branch_epoch();
                    super::branch_census::note(super::branch_census::KIND_CHOOSE, None, calc_alg_context.databox_epoch_stack.len());
                    self.record_or_branch_open(qsucc, calc_alg_context);
                    self.or_branch_stack.push(OrBranchPoint {
                        node: qsucc,
                        disjuncts: Vec::new(),
                        alternative_order: Vec::new(),
                        current_alt: 0,
                        branching_concept: ConceptId::NONE,
                        negate: false,
                        next_alt: 1,
                        dep_track_point,
                        branch_node,
                        or_dependency_node: qualify_dep,
                        alt_track_points,
                        parent_used_branch_node,
                        node_label_snapshot: Default::default(),
                        node_queue_snapshot: Default::default(),
                        node_count_at_push,
                        kind: BranchKind::AtMostQualify {
                            succ: qsucc,
                            atmost: AtMostMergeBranch {
                                pairs: Vec::new(),
                                parent: *process_indi,
                                role,
                                concept_linker: concept_linker.to_vec(),
                                negate,
                                cardinality,
                                con_des,
                                rest: Id::NONE,
                                nn_decision: false,
                                candidate: NodeId::NONE,
                            },
                        },
                        own_epoch: true,
                    });
                    let add_tp = if first_alt_tp.is_some() {
                        calc_alg_context.base.used_branch_tree_node = calc_alg_context
                            .process_context()
                            .track_point(first_alt_tp)
                            .get_branch_node();
                        first_alt_tp
                    } else {
                        dep_track_point
                    };
                    if watch {
                        eprintln!(
                            "ATMOST-QUALIFY parent=n{} succ=n{} qualNeg=true",
                            process_indi.index(),
                            qsucc.index()
                        );
                    }
                    for nl in concept_linker {
                        if calc_alg_context.has_pending_signal() {
                            return;
                        }
                        let mut s = qsucc;
                        self.add_concept_to_individual(
                            nl.target,
                            !nl.negated,
                            &mut s,
                            add_tp,
                            true,
                            true,
                            calc_alg_context,
                        );
                    }
                    self.add_individual_to_processing_queue(qsucc, calc_alg_context);
                    if calc_alg_context.has_pending_signal() {
                        return;
                    }
                    // re-gather: the ¬C successor is now decided (excluded);
                    // further undecided successors branch one at a time.
                    continue;
                }
            }

            // --- NN-rule (applyFUNCTIONALRule cpp 14756-14790; the lazy new
            // nominals of mergeMergingIndividualNodes cpp 15201-15240 and
            // 15335-15470): a blockable neighbour of a nominal under an
            // at-most restriction becomes a nominal before any counting.
            // docs/HYBRID-CB-HT.md section 22.
            // With a fixed distinct set (section 24) the rule decides one
            // candidate at a time, whatever the count (`requiresNNOperating`,
            // cpp 15201-15214); its alternatives replace the pairs below.
            let nn_decision: Option<(NodeId, Vec<NodeId>, Vec<(NodeId, NodeId)>)> =
                match self.ht_apply_nn_rule(
                    process_indi,
                    role,
                    concept_linker,
                    negate,
                    cardinality,
                    dep_track_point,
                    con_des,
                    calc_alg_context,
                ) {
                    NnRuleOutcome::Signalled => return,
                    // Every successor is merged into one node: the bound holds.
                    NnRuleOutcome::Functional => return,
                    NnRuleOutcome::NotApplicable => None,
                    NnRuleOutcome::Decide { cand, reps, alternatives } => {
                        Some((cand, reps, alternatives))
                    }
                };
            let mut succs = self.ht_role_successors_with_concepts(
                *process_indi,
                role,
                concept_linker,
                negate,
                calc_alg_context,
            );
            if nn_decision.is_none() && (succs.len() as Cint64) <= cardinality {
                return;
            }
            // merge-causing descriptors for every counted successor (link +
            // contained qualifier descriptors, cpp 15062/15069): the branch
            // taint of WHY each successor counts — chained into the at-most
            // clash AND recorded on the MERGE decision (`addBranchClashes`)
            // so a fully refuted merge decision propagates them upward.
            // For an NN-rule decision (section 24) the causes are Konclude's
            // (cpp 15363-15418): the candidate, the representatives and the
            // rejected merges, on the dependency of the set's last decision
            // (`baseDepTrackPoint`), not every counted successor.
            let succ_links = self.ht_role_successor_links(*process_indi, role, calc_alg_context);
            let mut merge_causing: super::super::process::ClashDescId = Id::NONE;
            // The decision about one successor (`AtMostMergeBranch::candidate`).
            // The representatives are successors that cannot merge with one
            // another, gathered in order; the candidate is the first successor
            // that can merge with one of them, and its partners are those
            // representatives. No candidate: no two successors can merge.
            let canonical = nn_decision.is_none() && !super::atmost_all_pairs_enabled();
            // If `succs` already contains `cardinality + 1` pairwise-distinct
            // successors (e.g. from `≥n`), restrict to that minimal clique so
            // the loop raises an immediate clash with zero merge branches.
            // Satisfiable merges keep `succs` in original creation order.
            if canonical && cardinality >= 0 && succs.len() > 2 && succs.len() <= 128 {
                if let Some(clique) = self.ht_find_pairwise_distinct_subset(
                    &succs,
                    cardinality + 1,
                    4096,
                    calc_alg_context,
                ) {
                    succs = clique;
                }
            }
            let mut candidate = NodeId::NONE;
            let mut candidate_pairs: Vec<(NodeId, NodeId)> = Vec::new();
            let mut representatives: Vec<NodeId> = Vec::new();
            let mut seen_distinct_tps: Vec<TrackPointId> = Vec::new();
            if canonical {
                for &s in &succs {
                    for &r in &representatives {
                        let ok = self.ht_individuals_mergeable_with_clashes_dedup(
                            r,
                            s,
                            &mut merge_causing,
                            &mut seen_distinct_tps,
                            calc_alg_context,
                        );
                        if calc_alg_context.has_pending_signal() {
                            return;
                        }
                        if ok {
                            candidate_pairs.push(self.ht_orient_nominal_merge_pair(r, s, calc_alg_context));
                        }
                    }
                    if candidate_pairs.is_empty() {
                        representatives.push(s);
                        if (representatives.len() as Cint64) > cardinality {
                            break;
                        }
                    } else {
                        candidate = s;
                        break;
                    }
                }
            }
            let (causing_nodes, base_tp): (Vec<NodeId>, TrackPointId) = match &nn_decision {
                Some((cand, reps, _)) => {
                    let mut v = vec![*cand];
                    v.extend(reps.iter().copied());
                    let tp = self.ht_nn_base_track_point(
                        *process_indi,
                        con_des,
                        negate,
                        calc_alg_context,
                    );
                    (v, if tp.is_some() { tp } else { dep_track_point })
                }
                None if canonical => {
                    let mut v = representatives.clone();
                    if candidate.is_some() {
                        v.push(candidate);
                    }
                    (v, dep_track_point)
                }
                None => (succs.clone(), dep_track_point),
            };
            for &s in &causing_nodes {
                if let Some(&(link, _)) = succ_links.iter().find(|&&(_, n)| n == s) {
                    merge_causing = self.ht_create_individual_merge_causing_descriptors(
                        merge_causing,
                        s,
                        link,
                        concept_linker,
                        calc_alg_context,
                    );
                }
            }
            // enumerate every mergeable pair — the merge alternatives
            // (`isIndividualNodesMergeable` per pair, cpp 15071).
            let mut pairs: Vec<(NodeId, NodeId)> = Vec::new();
            let pair_log = super::bridge_search_log_enabled();
            let mut pair_verdicts: Vec<String> = Vec::new();
            if let Some((cand, reps, alternatives)) = &nn_decision {
                // Representatives the set lost by a merge (section 24).
                let lost: Vec<TrackPointId> = self.ht_nn_relocation_track_points(
                    *process_indi,
                    con_des,
                    negate,
                    calc_alg_context,
                );
                for tp in lost {
                    let mut pi = *process_indi;
                    merge_causing = self.create_clashed_concept_descriptor(
                        merge_causing,
                        &mut pi,
                        ConDescId::NONE,
                        tp,
                        calc_alg_context,
                    );
                }
                // The candidate against each representative (cpp 15381-15418):
                // the causes of every rejected merge join the branch clashes.
                for &r in reps {
                    let _ = self.ht_individuals_mergeable_with_clashes_dedup(
                        r,
                        *cand,
                        &mut merge_causing,
                        &mut seen_distinct_tps,
                        calc_alg_context,
                    );
                    if calc_alg_context.has_pending_signal() {
                        return;
                    }
                }
                pairs = alternatives.clone();
            }
            let pair_scan = if nn_decision.is_some() || canonical { 0 } else { succs.len() };
            for i in 0..pair_scan {
                for j in (i + 1)..succs.len() {
                    // Rejected pairs are premises of the bound clash too.
                    // Retain their branch causes even when other pairs can
                    // still merge, so exhausting those alternatives cannot
                    // incorrectly turn a local conflict into a root clash.
                    let ok = self.ht_individuals_mergeable_with_clashes_dedup(
                        succs[i],
                        succs[j],
                        &mut merge_causing,
                        &mut seen_distinct_tps,
                        calc_alg_context,
                    );
                    if calc_alg_context.has_pending_signal() {
                        return;
                    }
                    if pair_log {
                        // annotate WHY a pair is blocked (distinct edge vs
                        // label clash-set) — the cross-pair-exclusion hunt.
                        let why = if ok {
                            "ok".to_string()
                        } else {
                            let dh = calc_alg_context
                                .process_context()
                                .node(succs[i])
                                .use_distinct_hash;
                            let dist = dh.is_some() && {
                                let id2 = calc_alg_context
                                    .process_context()
                                    .node(succs[j])
                                    .individual_node_id();
                                calc_alg_context
                                    .process_context()
                                    .distinct_hash(dh)
                                    .is_individual_distinct(id2)
                            };
                            if dist {
                                "DISTINCT".into()
                            } else {
                                "LABELCLASH".into()
                            }
                        };
                        pair_verdicts.push(format!(
                            "({},{}):{}",
                            succs[i].index(),
                            succs[j].index(),
                            why
                        ));
                    }
                    if ok {
                        pairs.push(self.ht_orient_nominal_merge_pair(
                            succs[i],
                            succs[j],
                            calc_alg_context,
                        ));
                    }
                }
            }
            if pair_log {
                let am_tag = {
                    let c = calc_alg_context
                        .process_context()
                        .con_desc(con_des)
                        .get_concept();
                    calc_alg_context
                        .ontology_arenas()
                        .concept(c)
                        .get_concept_tag()
                };
                let succ_labels: Vec<String> = succs
                    .iter()
                    .map(|&n| {
                        let pc = calc_alg_context.process_context();
                        let ls = pc.node(n).use_reapply_con_label_set;
                        if ls.is_none() {
                            return format!("n{}:[]", n.index());
                        }
                        let mut v: Vec<(i64, bool)> = pc
                            .label_set(ls)
                            .concept_des_dep_map
                            .iter()
                            .filter_map(|(tag, data)| {
                                let cd = data.concept_descriptor;
                                if cd.is_none() {
                                    return None;
                                }
                                Some((*tag, pc.con_desc(cd).is_negated()))
                            })
                            .collect();
                        v.sort_unstable();
                        format!(
                            "n{}:[{}]",
                            n.index(),
                            v.iter()
                                .map(|(t, neg)| format!("{}{}", if *neg { "-" } else { "" }, t))
                                .collect::<Vec<_>>()
                                .join(",")
                        )
                    })
                    .collect();
                let m = format!(
                    "atmost-pairs am={} card={} parent={} {} verdicts=[{}]",
                    am_tag,
                    cardinality,
                    process_indi.index(),
                    succ_labels.join(" "),
                    pair_verdicts.join(" ")
                );
                self.ht_search_log(&m);
            }
            if candidate.is_some() {
                pairs = candidate_pairs;
                pairs.push((NodeId::NONE, candidate));
            }
            if pairs.is_empty() {
                // every excess successor is pairwise-distinct ⇒ at-most violated
                // (the `!newTaskList` clash, cpp 15085–15088), blamed on the
                // merge-causing descriptors + the at-most concept.
                let clash = self.create_clashed_concept_descriptor(
                    merge_causing,
                    process_indi,
                    con_des,
                    base_tp,
                    calc_alg_context,
                );
                calc_alg_context.raise_clash(clash);
                return;
            }

            // --- push the merge branch point (the sibling task fan-out). ---
            // Records that belong to the PARENT state (dependency node,
            // alternative track points) are created BEFORE the epoch opens,
            // mirroring the OR-rule push (u03).
            if self.defer_atmost_branching && con_des.is_some() {
                self.deferred_or_branchings
                    .push((*process_indi, con_des, base_tp));
                return;
            }
            let parent_branch: BranchNodeId = self
                .or_branch_stack
                .last()
                .map(|bp| bp.branch_node)
                .unwrap_or(BranchNodeId::NONE);
            let root_branch: BranchNodeId = self
                .or_branch_stack
                .first()
                .map(|bp| bp.branch_node)
                .unwrap_or(BranchNodeId::NONE);
            // `createMERGEDependency` (cpp 15054) — the non-deterministic
            // decision node the DDB analysis walks through.
            let merge_dependency_node: DependencyId = {
                let mut pi = *process_indi;
                self.create_merge_dependency(&mut pi, con_des, base_tp, calc_alg_context)
            };
            // `mergeDependencyNode->addBranchClashes(clashDescriptors)`
            // (cpp 15078–15080).
            self.ht_add_branch_clashes(merge_dependency_node, merge_causing, calc_alg_context);
            let parent_used_branch_node = calc_alg_context.base.used_branch_tree_node;
            let alt_track_points = self.ht_mint_alternative_track_points(
                merge_dependency_node,
                pairs.len(),
                parent_used_branch_node,
                calc_alg_context,
            );
            let branch_node: BranchNodeId = calc_alg_context
                .process_context_mut()
                .alloc_branch_node(BranchTreeNode {
                    process_tag: 0,
                    parent_node: parent_branch,
                    root_node: root_branch,
                    branched_dep_track_point: Id::NONE,
                    sat_calc_task: INVALID,
                });
            let node_count_at_push = calc_alg_context.process_context().node_count();
            let (into, from) = pairs[0];
            let first_alt_tp = alt_track_points.first().copied().unwrap_or(Id::NONE);

            // the merge epoch: everything from here to this branch point's
            // discard/advance is rolled back by the epoch pop.
            if !self.branch_epoch_within_budget(calc_alg_context) {
                return;
            }
            calc_alg_context.push_branch_epoch();
            super::branch_census::note(super::branch_census::KIND_MERGE, None, calc_alg_context.databox_epoch_stack.len());
            self.record_or_branch_open(*process_indi, calc_alg_context);
            self.or_branch_stack.push(OrBranchPoint {
                node: *process_indi,
                disjuncts: Vec::new(),
                alternative_order: Vec::new(),
                current_alt: 0,
                branching_concept: ConceptId::NONE,
                negate: false,
                next_alt: 1,
                dep_track_point,
                branch_node,
                or_dependency_node: merge_dependency_node,
                alt_track_points,
                parent_used_branch_node,
                node_label_snapshot: Default::default(),
                node_queue_snapshot: Default::default(),
                node_count_at_push,
                kind: BranchKind::AtMostMerge(AtMostMergeBranch {
                    pairs,
                    parent: *process_indi,
                    role,
                    concept_linker: concept_linker.to_vec(),
                    negate,
                    cardinality,
                    con_des,
                    rest: Id::NONE,
                    nn_decision: nn_decision.is_some(),
                    candidate,
                }),
                own_epoch: true,
            });

            // --- perform alternative 0: merge `from` INTO `into`. ---
            let add_tp = if first_alt_tp.is_some() {
                calc_alg_context.base.used_branch_tree_node = calc_alg_context
                    .process_context()
                    .track_point(first_alt_tp)
                    .get_branch_node();
                first_alt_tp
            } else {
                dep_track_point
            };
            if watch {
                eprintln!(
                    "ATMOST-MERGE parent=n{} merge n{} -> n{} (alternatives={})",
                    process_indi.index(),
                    from.index(),
                    into.index(),
                    self.or_branch_stack
                        .last()
                        .map(|bp| bp.alternatives_len())
                        .unwrap_or(0),
                );
            }
            if nn_decision.is_some() {
                self.ht_nn_set_base_track_point(*process_indi, con_des, negate, add_tp, calc_alg_context);
            }
            if into.is_none() {
                // The NN-rule's new-representative alternative (section 24).
                self.ht_nn_make_representative(
                    *process_indi,
                    from,
                    role,
                    concept_linker,
                    con_des,
                    negate,
                    add_tp,
                    calc_alg_context,
                );
                if calc_alg_context.has_pending_signal() {
                    return;
                }
                continue;
            }
            self.merge_individual_node_into(into, from, add_tp, calc_alg_context);
            if calc_alg_context.has_pending_signal() {
                return;
            }
            // phase-5 relocation from the COUNTED parent: the merge's
            // ancestor-scoped relocation covers `from`'s creator; when
            // `process_indi` reached `from` through an earlier relocation
            // its own link must be re-pointed too (idempotent — the
            // helper skips existing links).
            self.ht_relocate_incoming_links(*process_indi, from, into, add_tp, calc_alg_context);
            if calc_alg_context.has_pending_signal() {
                return;
            }
            // loop: re-gather on the merged graph (count dropped by one); if
            // still over the bound, a NESTED merge branch point is pushed.
        }
    }

    // =======================================================================
    // At-most resume — the `branchingMergingProcRest` machinery
    // (`KM_HT_ATMOST_REST`; cpp 14891–14980 / 15820–16063 / 15677–15816).
    // =======================================================================

    /// Take the rest out of its arena slot, run `f` on it with the process
    /// context borrowable, and put it back. The take journals the slot's
    /// pre-epoch state (first touch), so branch-epoch pops restore it.
    ///
    /// `f` MUST NOT push or pop a branch epoch: the put-back must land in the
    /// same epoch as the take, or the new epoch's first-touch save would
    /// capture the placeholder instead of the real record.
    pub(super) fn ht_with_atmost_rest<R>(
        &mut self,
        rest_id: RestrictionSpecId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
        f: impl FnOnce(
            &mut Self,
            &mut super::super::process::satellites::BranchingMergingProcessingRestrictionSpecification,
            &mut CalculationAlgorithmContextBase,
        ) -> R,
    ) -> R {
        let mut rest = std::mem::take(
            calc_alg_context
                .process_context_mut()
                .restriction_spec_mut(rest_id),
        );
        let r = f(self, &mut rest, calc_alg_context);
        *calc_alg_context
            .process_context_mut()
            .restriction_spec_mut(rest_id) = rest;
        r
    }

    /// Resolve or create the branching-merging rest for one at-most firing —
    /// the `procRest` split of `applyATMOSTRule` (cpp 14891–14980).
    ///
    /// KONCLUDE-PORT-NOTE[api]: Konclude allocates a NEW rest per
    /// (re)application, copy-initialised from the previous one, because forked
    /// SIBLING tasks share the previous rest read-only. The port keeps ONE
    /// rest per installed reapply descriptor and mutates it in place: sibling
    /// isolation is the branch-epoch journal's job (`restriction_spec_mut`
    /// journals the first pre-epoch touch, and merge/qualify branch points
    /// always own an epoch), so a per-fire copy would only orphan the
    /// descriptor's pointer.
    fn ht_atmost_resolve_rest(
        &mut self,
        process_indi: &mut NodeId,
        con_des: ConDescId,
        dep_track_point: TrackPointId,
        proc_rest: RestrictionSpecId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> RestrictionSpecId {
        if proc_rest.is_some()
            && calc_alg_context
                .process_context()
                .restriction_spec(proc_rest)
                .is_branching_merging
        {
            return proc_rest;
        }
        // fresh application: `createATMOSTDependency` + the non-deterministic
        // basis track point (cpp 14948–14956). With dependency building off
        // both stay NONE and the callers fall back to `dep_track_point`.
        let atmost_dep =
            self.create_atmost_dependency(process_indi, con_des, dep_track_point, calc_alg_context);
        let atmost_tp = self.create_non_deterministic_dependency_track_point_branch(
            atmost_dep,
            true,
            calc_alg_context,
        );
        let mut rest =
            super::super::process::satellites::BranchingMergingProcessingRestrictionSpecification::new(
                INVALID,
            );
        rest.init_branching_merging_processing_restriction(None);
        rest.set_dependency_track_point(atmost_tp);
        rest.init_merging_dependency_node(atmost_dep);
        calc_alg_context
            .process_context_mut()
            .alloc_restriction_spec(rest)
    }

    /// Classify one successor's label against the at-most qualifier:
    /// `Some(true)` = counted (every operand present at its own polarity),
    /// `Some(false)` = excluded (all tags present, some at the opposite
    /// polarity), `None` = undecided (some operand tag absent — the choose
    /// rule's input). Mirrors the legacy pair
    /// `ht_role_successors_with_concepts` / `ht_find_both_qualify_successor`
    /// exactly (including the raw operand polarity; the rule-level `negate`
    /// does not flip the filler — see the KONCLUDE-PORT-NOTE there).
    fn ht_atmost_classify_successor(
        &self,
        succ: NodeId,
        concept_linker: &[NegLink<ConceptId>],
        calc_alg_context: &CalculationAlgorithmContextBase,
    ) -> Option<bool> {
        if concept_linker.is_empty() {
            // unqualified (functional-family) at-most: every successor counts.
            return Some(true);
        }
        let ls = calc_alg_context
            .process_context()
            .node(succ)
            .use_reapply_con_label_set;
        if ls.is_none() {
            return None;
        }
        let mut all_expected = true;
        for nl in concept_linker {
            let t = calc_alg_context
                .ontology_arenas()
                .concept(nl.target)
                .get_concept_tag();
            let mut cd: ConDescId = Id::NONE;
            let mut dtp: TrackPointId = TrackPointId::NONE;
            if !calc_alg_context
                .process_context()
                .label_set(ls)
                .get_concept_descriptor_by_tag(t, &mut cd, &mut dtp)
            {
                return None;
            }
            if calc_alg_context.process_context().con_desc(cd).is_negated() != nl.negated {
                all_expected = false;
            }
        }
        Some(all_expected)
    }

    /// Is a recorded merge candidate still usable: its node alive (not
    /// merged away / purged) and its link intact (same role, still between
    /// the counted parent and the candidate). The at-most bound check and
    /// the pair enumeration filter through this instead of re-scanning the
    /// full successor list (`hasRoleSuccessorToIndividual`, cpp 15130).
    fn ht_atmost_candidate_valid(
        &self,
        parent: NodeId,
        role: RoleId,
        cand: NodeId,
        link: EdgeId,
        calc_alg_context: &CalculationAlgorithmContextBase,
    ) -> bool {
        let pc = calc_alg_context.process_context();
        if cand.is_none() || link.is_none() {
            return false;
        }
        let n = pc.node(cand);
        if n.has_merged_into_individual_node_id()
            || n.has_purged_blocked_processing_restriction_flags()
        {
            return false;
        }
        if link.index() >= pc.edges().len() {
            return false;
        }
        let e = pc.edge(link);
        e.get_link_role() == role
            && e.get_source_individual() == parent
            && e.get_destination_individual() == cand
    }

    /// The incremental successor initialization — the port of
    /// `initializeMergingIndividualNodes` (cpp 15820–16063) over the links
    /// added since the rest's last scan (`scan_edge_watermark`; Konclude's
    /// `getRoleSuccessorHistoryLinkIterator(role, mIndiLink)`).
    ///
    /// New links' successors are classified into the rest's lists: counted →
    /// merging candidates, excluded → dropped, undecided → both-qualify (the
    /// choose rule branches these in the spine; Konclude's choose-TRIGGER
    /// reapply deferral needs `CConceptRoleBranchingTrigger` and stays
    /// PORT-PENDING). Counted candidates also feed the DISTINCT-CLIQUE greedy
    /// (cpp 15886–15928 + 15981–16021): a maximal run of pairwise-distinct
    /// counted successors; more than `cardinality` of them refutes the ≤n
    /// immediately — with the distinct edges' own dependencies — without any
    /// merge search. Returns `true` when it raised that clash.
    ///
    /// KONCLUDE-PORT-NOTE[api]: the merging-INITIALIZATION candidate split
    /// (`addMergingInitializationCandidateNodeLinker` + the recorded init
    /// clash descriptors) is input to the NON-pairwise merge state machine
    /// (`mergeMergingIndividualNodes`); the port ships the pairwise spine, so
    /// clique members join the plain candidate list (their mutual distinct
    /// edges already exclude the intra-clique pairs) and only the clique
    /// CLASH half is live. The nominal-merging and blockable-predecessor
    /// halves stay W3-DEFER on this opt-in path (`KM_HT_ATMOST_REST`); the
    /// production at-most path runs the NN-rule (`ht_apply_nn_rule`,
    /// docs/HYBRID-CB-HT.md section 22).
    #[allow(clippy::too_many_arguments)]
    fn ht_atmost_initialize_merging_nodes(
        &mut self,
        process_indi: &mut NodeId,
        role: RoleId,
        concept_linker: &[NegLink<ConceptId>],
        cardinality: Cint64,
        con_des: ConDescId,
        dep_track_point: TrackPointId,
        rest_id: RestrictionSpecId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        let edge_len = calc_alg_context.process_context().edges().len();
        let watermark = {
            let r = calc_alg_context.process_context().restriction_spec(rest_id);
            // defensive clamp — see `scan_edge_watermark` in satellites.rs.
            (r.scan_edge_watermark.max(0) as usize).min(edge_len)
        };
        // gather the NEW links only (edge-arena order == insertion order).
        let mut new_links: Vec<(EdgeId, NodeId)> = Vec::new();
        for (link, succ) in self.ht_role_successor_links(*process_indi, role, calc_alg_context) {
            if link.index() >= watermark {
                new_links.push((link, succ));
            }
        }
        calc_alg_context
            .process_context_mut()
            .restriction_spec_mut(rest_id)
            .scan_edge_watermark = edge_len as Cint64;
        if new_links.is_empty() {
            return false;
        }
        // the distinct-clique greedy run over the counted candidates
        // ((node, link) with a distinct hash, pairwise distinct).
        let mut dis_run: Vec<(NodeId, EdgeId)> = Vec::new();
        let mut max_run: Vec<(NodeId, EdgeId)> = Vec::new();
        for (link, succ) in new_links {
            match self.ht_atmost_classify_successor(succ, concept_linker, calc_alg_context) {
                Some(true) => {
                    // counted → merge candidate.
                    let linker = {
                        let mut l = super::super::process::stubs::BranchingMergingIndividualNodeCandidateLinker::new();
                        l.init_branching_merging_individual_node_candidate(succ, link);
                        calc_alg_context
                            .process_context_mut()
                            .alloc_branching_merging_candidate_linker(l)
                    };
                    self.ht_with_atmost_rest(rest_id, calc_alg_context, |_alg, rest, ctx| {
                        rest.add_merging_candidate_node_linker(linker, ctx.process_context_mut());
                    });
                    // clique run tracking (cpp 15886–15928).
                    let dh = calc_alg_context
                        .process_context()
                        .node(succ)
                        .use_distinct_hash;
                    if dh.is_some() {
                        let distinct_to_all = dis_run.iter().all(|&(prev, _)| {
                            let prev_id = calc_alg_context
                                .process_context()
                                .node(prev)
                                .individual_node_id();
                            calc_alg_context
                                .process_context()
                                .distinct_hash(dh)
                                .is_individual_distinct(prev_id)
                        });
                        if distinct_to_all {
                            dis_run.push((succ, link));
                        } else {
                            if dis_run.len() > max_run.len() {
                                max_run = std::mem::take(&mut dis_run);
                            } else {
                                dis_run.clear();
                            }
                            dis_run.push((succ, link));
                        }
                    }
                }
                Some(false) => {}
                None => {
                    // undecided → both-qualify (choose input).
                    let linker = {
                        let mut l = super::super::process::stubs::BranchingMergingIndividualNodeCandidateLinker::new();
                        l.init_branching_merging_individual_node_candidate(succ, link);
                        calc_alg_context
                            .process_context_mut()
                            .alloc_branching_merging_candidate_linker(l)
                    };
                    self.ht_with_atmost_rest(rest_id, calc_alg_context, |_alg, rest, ctx| {
                        rest.add_both_qualify_candidate_node_linker(
                            linker,
                            ctx.process_context_mut(),
                        );
                    });
                }
            }
        }
        if dis_run.len() > max_run.len() {
            max_run = dis_run;
        }
        // the clique clash (cpp 15988–16015): more than `cardinality`
        // pairwise-distinct counted successors — collect each pair's distinct
        // edge dependency (deduped by track point), the members' merge-causing
        // descriptors, and the at-most concept itself.
        if (max_run.len() as Cint64) > cardinality {
            let mut clashes: super::super::process::ClashDescId = Id::NONE;
            let mut seen_tps: Vec<TrackPointId> = Vec::new();
            for (i, &(cand, link)) in max_run.iter().enumerate() {
                for &(other, _) in &max_run[i + 1..] {
                    let dis_tp = {
                        let pc = calc_alg_context.process_context();
                        let dh = pc.node(cand).use_distinct_hash;
                        if dh.is_none() {
                            continue;
                        }
                        let other_id = pc.node(other).individual_node_id();
                        pc.distinct_hash(dh)
                            .distinct_dependency(other_id, pc.distinct_edges())
                    };
                    let Some(dis_tp) = dis_tp else {
                        continue;
                    };
                    if !seen_tps.contains(&dis_tp) {
                        let dis_edge = calc_alg_context
                            .process_context_mut()
                            .node_materialize_distinct_edge(cand, other);
                        if dis_edge.is_none() {
                            continue;
                        }
                        seen_tps.push(dis_tp);
                        clashes = self.create_clashed_individual_distinct_descriptor(
                            clashes,
                            dis_edge,
                            dis_tp,
                            calc_alg_context,
                        );
                    }
                }
                clashes = self.ht_create_individual_merge_causing_descriptors(
                    clashes,
                    cand,
                    link,
                    concept_linker,
                    calc_alg_context,
                );
            }
            let clash = self.create_clashed_concept_descriptor(
                clashes,
                process_indi,
                con_des,
                dep_track_point,
                calc_alg_context,
            );
            calc_alg_context.raise_clash(clash);
            return true;
        }
        false
    }

    /// The REST-driven qualify + merge spine: `qualifyMergingIndividualNodes`
    /// (cpp 15677–15816) over the persistent both-qualify list, then the
    /// pairwise bound check / merge branching over the persistent candidate
    /// lists. Same search tree as the legacy `ht_apply_atmost_merge` (one
    /// nested choose branch per undecided successor, then merge pairs), but
    /// each fire touches only state the previous fires haven't settled.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn ht_atmost_qualify_merge_rest(
        &mut self,
        process_indi: &mut NodeId,
        role: RoleId,
        concept_linker: &[NegLink<ConceptId>],
        negate: bool,
        cardinality: Cint64,
        dep_track_point: TrackPointId,
        con_des: ConDescId,
        rest_id: RestrictionSpecId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        loop {
            // --- qualify: the next still-undecided both-qualify candidate ---
            let mut choose: Option<(NodeId, EdgeId)> = None;
            loop {
                let head = calc_alg_context
                    .process_context()
                    .restriction_spec(rest_id)
                    .get_both_qualify_candidate_node_linker();
                if head.is_none() {
                    break;
                }
                let (cand, link, next) = {
                    let pc = calc_alg_context.process_context();
                    let l = pc.branching_merging_candidate_linker(head);
                    (l.merging_indi_node_candidate, l.merging_link, l.next)
                };
                calc_alg_context
                    .process_context_mut()
                    .restriction_spec_mut(rest_id)
                    .set_both_qualify_candidate_node_linker(next);
                if !self.ht_atmost_candidate_valid(
                    *process_indi,
                    role,
                    cand,
                    link,
                    calc_alg_context,
                ) {
                    continue;
                }
                match self.ht_atmost_classify_successor(cand, concept_linker, calc_alg_context) {
                    Some(true) => {
                        // decided positive since classification → merge
                        // candidate (cpp 15700–15707, fresh linker).
                        let linker = {
                            let mut l = super::super::process::stubs::BranchingMergingIndividualNodeCandidateLinker::new();
                            l.init_branching_merging_individual_node_candidate(cand, link);
                            calc_alg_context
                                .process_context_mut()
                                .alloc_branching_merging_candidate_linker(l)
                        };
                        self.ht_with_atmost_rest(rest_id, calc_alg_context, |_alg, rest, ctx| {
                            rest.add_merging_candidate_node_linker(
                                linker,
                                ctx.process_context_mut(),
                            );
                        });
                    }
                    Some(false) => {}
                    None => {
                        // CHOOSE-TRIGGER deferral (Konclude's
                        // installedChoiseTriggering, cpp 15933–15957): for an
                        // ALL-ATOMIC qualifier the eager C-vs-¬C branch is
                        // replaced by reactivation hooks on the missing
                        // operands. Completeness is the read-off's own
                        // argument: in a clash-free SATURATED graph an
                        // underived atom is FALSE in the canonical model, so
                        // the undecided successor simply never counts; if any
                        // rule later derives a missing operand, the hook
                        // re-queues the ≤n on the parent and the candidate
                        // re-enters this loop. COMPLEX qualifiers keep the
                        // eager choose branch (Konclude covers those via
                        // absorption-computed triggers — PORT-PENDING).
                        let all_atomic = concept_linker.iter().all(|nl| {
                            let opc = calc_alg_context
                                .ontology_arenas()
                                .concept(nl.target)
                                .get_operator_code();
                            opc == op::CCATOM || opc == op::CCSUB
                        });
                        if all_atomic {
                            self.ht_atmost_install_choose_triggers(
                                *process_indi,
                                cand,
                                link,
                                concept_linker,
                                con_des,
                                dep_track_point,
                                rest_id,
                                calc_alg_context,
                            );
                            continue;
                        }
                        choose = Some((cand, link));
                        break;
                    }
                }
            }
            if let Some((qsucc, qlink)) = choose {
                // --- the choose rule on one undecided successor (mirrors the
                // legacy block in `ht_apply_atmost_merge`). ---
                let qualify_dep: DependencyId = {
                    let mut pi = *process_indi;
                    self.create_qualify_dependency(
                        &mut pi,
                        con_des,
                        dep_track_point,
                        calc_alg_context,
                    )
                };
                let qlink_tp = calc_alg_context
                    .process_context()
                    .edge(qlink)
                    .get_dependency_track_point();
                let qclash = self.create_clashed_individual_link_descriptor(
                    Id::NONE,
                    qlink,
                    qlink_tp,
                    calc_alg_context,
                );
                self.ht_add_branch_clashes(qualify_dep, qclash, calc_alg_context);
                let parent_used_branch_node = calc_alg_context.base.used_branch_tree_node;
                if cardinality <= 0 {
                    // ≤0 R.C: only the NEGATED qualification is consistent —
                    // deterministic (cpp 15721–15733).
                    let tps = self.ht_mint_alternative_track_points(
                        qualify_dep,
                        1,
                        parent_used_branch_node,
                        calc_alg_context,
                    );
                    let add_tp = tps.first().copied().unwrap_or(dep_track_point);
                    for nl in concept_linker {
                        if calc_alg_context.has_pending_signal() {
                            return;
                        }
                        let mut s = qsucc;
                        self.add_concept_to_individual(
                            nl.target,
                            !nl.negated,
                            &mut s,
                            add_tp,
                            true,
                            true,
                            calc_alg_context,
                        );
                    }
                    self.add_individual_to_processing_queue(qsucc, calc_alg_context);
                    if calc_alg_context.has_pending_signal() {
                        return;
                    }
                    continue;
                }
                if self.defer_atmost_branching && con_des.is_some() {
                    self.deferred_or_branchings
                        .push((*process_indi, con_des, dep_track_point));
                    return;
                }
                let parent_branch: BranchNodeId = self
                    .or_branch_stack
                    .last()
                    .map(|bp| bp.branch_node)
                    .unwrap_or(BranchNodeId::NONE);
                let root_branch: BranchNodeId = self
                    .or_branch_stack
                    .first()
                    .map(|bp| bp.branch_node)
                    .unwrap_or(BranchNodeId::NONE);
                let alt_track_points = self.ht_mint_alternative_track_points(
                    qualify_dep,
                    2,
                    parent_used_branch_node,
                    calc_alg_context,
                );
                let branch_node: BranchNodeId = calc_alg_context
                    .process_context_mut()
                    .alloc_branch_node(BranchTreeNode {
                        process_tag: 0,
                        parent_node: parent_branch,
                        root_node: root_branch,
                        branched_dep_track_point: Id::NONE,
                        sat_calc_task: INVALID,
                    });
                let node_count_at_push = calc_alg_context.process_context().node_count();
                let first_alt_tp = alt_track_points.first().copied().unwrap_or(Id::NONE);
                calc_alg_context.push_branch_epoch();
                super::branch_census::note(super::branch_census::KIND_CHOOSE, None, calc_alg_context.databox_epoch_stack.len());
                self.record_or_branch_open(qsucc, calc_alg_context);
                self.or_branch_stack.push(OrBranchPoint {
                    node: qsucc,
                    disjuncts: Vec::new(),
                    alternative_order: Vec::new(),
                    current_alt: 0,
                    branching_concept: ConceptId::NONE,
                    negate: false,
                    next_alt: 1,
                    dep_track_point,
                    branch_node,
                    or_dependency_node: qualify_dep,
                    alt_track_points,
                    parent_used_branch_node,
                    node_label_snapshot: Default::default(),
                    node_queue_snapshot: Default::default(),
                    node_count_at_push,
                    kind: BranchKind::AtMostQualify {
                        succ: qsucc,
                        atmost: AtMostMergeBranch {
                            pairs: Vec::new(),
                            parent: *process_indi,
                            role,
                            concept_linker: concept_linker.to_vec(),
                            negate,
                            cardinality,
                            con_des,
                            rest: rest_id,
                            nn_decision: false,
                                candidate: NodeId::NONE,
                        },
                    },
                    own_epoch: true,
                });
                let add_tp = if first_alt_tp.is_some() {
                    calc_alg_context.base.used_branch_tree_node = calc_alg_context
                        .process_context()
                        .track_point(first_alt_tp)
                        .get_branch_node();
                    first_alt_tp
                } else {
                    dep_track_point
                };
                for nl in concept_linker {
                    if calc_alg_context.has_pending_signal() {
                        return;
                    }
                    let mut s = qsucc;
                    self.add_concept_to_individual(
                        nl.target,
                        !nl.negated,
                        &mut s,
                        add_tp,
                        true,
                        true,
                        calc_alg_context,
                    );
                }
                self.add_individual_to_processing_queue(qsucc, calc_alg_context);
                if calc_alg_context.has_pending_signal() {
                    return;
                }
                continue;
            }

            // --- merge bound check over the persistent candidates. ---
            let cands =
                self.ht_atmost_valid_candidates(*process_indi, role, rest_id, calc_alg_context);
            if (cands.len() as Cint64) <= cardinality {
                return;
            }
            let mut merge_causing: super::super::process::ClashDescId = Id::NONE;
            for &(s, link) in &cands {
                merge_causing = self.ht_create_individual_merge_causing_descriptors(
                    merge_causing,
                    s,
                    link,
                    concept_linker,
                    calc_alg_context,
                );
            }
            let mut seen_distinct_tps: Vec<TrackPointId> = Vec::new();
            let mut pairs: Vec<(NodeId, NodeId)> = Vec::new();
            for i in 0..cands.len() {
                for j in (i + 1)..cands.len() {
                    let mergeable = self.ht_individuals_mergeable_with_clashes_dedup(
                        cands[i].0,
                        cands[j].0,
                        &mut merge_causing,
                        &mut seen_distinct_tps,
                        calc_alg_context,
                    );
                    if calc_alg_context.has_pending_signal() {
                        return;
                    }
                    if mergeable {
                        pairs.push((cands[i].0, cands[j].0));
                    }
                }
            }
            if pairs.is_empty() {
                let clash = self.create_clashed_concept_descriptor(
                    merge_causing,
                    process_indi,
                    con_des,
                    dep_track_point,
                    calc_alg_context,
                );
                calc_alg_context.raise_clash(clash);
                return;
            }
            if self.defer_atmost_branching && con_des.is_some() {
                self.deferred_or_branchings
                    .push((*process_indi, con_des, dep_track_point));
                return;
            }
            let parent_branch: BranchNodeId = self
                .or_branch_stack
                .last()
                .map(|bp| bp.branch_node)
                .unwrap_or(BranchNodeId::NONE);
            let root_branch: BranchNodeId = self
                .or_branch_stack
                .first()
                .map(|bp| bp.branch_node)
                .unwrap_or(BranchNodeId::NONE);
            let merge_dependency_node: DependencyId = {
                let mut pi = *process_indi;
                self.create_merge_dependency(&mut pi, con_des, dep_track_point, calc_alg_context)
            };
            self.ht_add_branch_clashes(merge_dependency_node, merge_causing, calc_alg_context);
            let parent_used_branch_node = calc_alg_context.base.used_branch_tree_node;
            let alt_track_points = self.ht_mint_alternative_track_points(
                merge_dependency_node,
                pairs.len(),
                parent_used_branch_node,
                calc_alg_context,
            );
            let branch_node: BranchNodeId = calc_alg_context
                .process_context_mut()
                .alloc_branch_node(BranchTreeNode {
                    process_tag: 0,
                    parent_node: parent_branch,
                    root_node: root_branch,
                    branched_dep_track_point: Id::NONE,
                    sat_calc_task: INVALID,
                });
            let node_count_at_push = calc_alg_context.process_context().node_count();
            let (into, from) = pairs[0];
            let first_alt_tp = alt_track_points.first().copied().unwrap_or(Id::NONE);
            calc_alg_context.push_branch_epoch();
            super::branch_census::note(super::branch_census::KIND_MERGE, None, calc_alg_context.databox_epoch_stack.len());
            self.record_or_branch_open(*process_indi, calc_alg_context);
            self.or_branch_stack.push(OrBranchPoint {
                node: *process_indi,
                disjuncts: Vec::new(),
                alternative_order: Vec::new(),
                current_alt: 0,
                branching_concept: ConceptId::NONE,
                negate: false,
                next_alt: 1,
                dep_track_point,
                branch_node,
                or_dependency_node: merge_dependency_node,
                alt_track_points,
                parent_used_branch_node,
                node_label_snapshot: Default::default(),
                node_queue_snapshot: Default::default(),
                node_count_at_push,
                kind: BranchKind::AtMostMerge(AtMostMergeBranch {
                    pairs,
                    parent: *process_indi,
                    role,
                    concept_linker: concept_linker.to_vec(),
                    negate,
                    cardinality,
                    con_des,
                    rest: rest_id,
                    nn_decision: false,
                                candidate: NodeId::NONE,
                }),
                own_epoch: true,
            });
            let add_tp = if first_alt_tp.is_some() {
                calc_alg_context.base.used_branch_tree_node = calc_alg_context
                    .process_context()
                    .track_point(first_alt_tp)
                    .get_branch_node();
                first_alt_tp
            } else {
                dep_track_point
            };
            self.merge_individual_node_into(into, from, add_tp, calc_alg_context);
            if calc_alg_context.has_pending_signal() {
                return;
            }
            self.ht_relocate_incoming_links(*process_indi, from, into, add_tp, calc_alg_context);
            if calc_alg_context.has_pending_signal() {
                return;
            }
            // loop: bound re-check on the merged graph (the merged-away
            // candidate drops out via the validity filter).
        }
    }

    /// Install the ATMOST-reactivation hooks for one undecided successor —
    /// the choose-trigger deferral's arming half (Konclude installs
    /// `CExtendedCondensedReapplyConceptDescriptorATMOSTReactivation` on the
    /// successor's concept reapply queue, cpp 15949–15957). One STATIC hook
    /// per MISSING qualifier operand, keyed (tag, counted polarity): when the
    /// operand lands, the condensed fire path (u10) hands the candidate back
    /// to the rest's both-qualify list and re-queues the ≤n on `parent`.
    /// Duplicate installs are cheap no-ops at fire time (the qualify loop
    /// dedups candidates by node).
    #[allow(clippy::too_many_arguments)]
    fn ht_atmost_install_choose_triggers(
        &mut self,
        parent: NodeId,
        succ: NodeId,
        link: EdgeId,
        concept_linker: &[NegLink<ConceptId>],
        con_des: ConDescId,
        dep_track_point: TrackPointId,
        rest_id: RestrictionSpecId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        let ls = calc_alg_context
            .process_context()
            .node(succ)
            .use_reapply_con_label_set;
        for nl in concept_linker {
            let tag = calc_alg_context
                .ontology_arenas()
                .concept(nl.target)
                .get_concept_tag();
            // only the MISSING operands need hooks; present ones are decided.
            if ls.is_some() {
                let mut cd: ConDescId = Id::NONE;
                let mut dtp: TrackPointId = TrackPointId::NONE;
                if calc_alg_context
                    .process_context()
                    .label_set(ls)
                    .get_concept_descriptor_by_tag(tag, &mut cd, &mut dtp)
                {
                    continue;
                }
            }
            let mut desc =
                super::super::process::reapply_sat::CondensedReapplyConceptDescriptor::new(
                    con_des,
                    dep_track_point,
                    !nl.negated,
                );
            desc.init_atmost_extended_reapply_descriptor(
                con_des,
                dep_track_point,
                !nl.negated,
                rest_id.raw,
                parent,
                link,
            );
            let desc = calc_alg_context
                .process_context_mut()
                .alloc_cond_reapply_con_desc(desc);
            calc_alg_context
                .process_context_mut()
                .node_add_concept_reapply_concept_descriptor_by_tag(succ, tag, nl.negated, desc);
        }
    }

    /// The live merge candidates of one at-most rest: walk the
    /// init/nominal/plain candidate chains, validity-filter, dedup by node.
    fn ht_atmost_valid_candidates(
        &self,
        parent: NodeId,
        role: RoleId,
        rest_id: RestrictionSpecId,
        calc_alg_context: &CalculationAlgorithmContextBase,
    ) -> Vec<(NodeId, EdgeId)> {
        let mut out: Vec<(NodeId, EdgeId)> = Vec::new();
        let heads = {
            let r = calc_alg_context.process_context().restriction_spec(rest_id);
            [
                r.get_merging_initialization_candidate_node_linker(),
                r.nominal_merging_nodes_linker,
                r.get_merging_candidate_node_linker(),
            ]
        };
        for head in heads {
            let mut it = head;
            while it.is_some() {
                let (cand, link, next) = {
                    let pc = calc_alg_context.process_context();
                    let l = pc.branching_merging_candidate_linker(it);
                    (l.merging_indi_node_candidate, l.merging_link, l.next)
                };
                it = next;
                if out.iter().any(|&(n, _)| n == cand) {
                    continue;
                }
                if self.ht_atmost_candidate_valid(parent, role, cand, link, calc_alg_context) {
                    out.push((cand, link));
                }
            }
        }
        out
    }

    /// Port of `CCalculationTableauCompletionTaskHandleAlgorithm::applyVALUERule`.
    ///
    /// PORT-PENDING: ∀-value to a named nominal. Faithful structure (cpp 14608–14685):
    /// ```text
    /// STATINC(VALUERULEAPPLICATIONCOUNT)
    /// conDes=conProDes->getConceptDescriptor(); concept=conDes->getConcept(); role=concept->getRole()
    /// indi=concept->getNominalIndividual(); depTrackPoint=conProDes->getDependencyTrackPoint()
    /// if indi:
    ///   hasAppropriateNominalConnection = checkBackendCachedNominalConnection(processIndi, role, indi->getIndividualID(), depTrackPoint)
    ///   if hasAppropriateNominalConnection && !negate:
    ///       markIndividualNodeBackendNonConceptSetRelatedProcessing(processIndi); mark…ForDisjointRoles(processIndi, role); return
    /// if indi:
    ///   markIndividualNodeBackendNonConceptSetRelatedProcessing(processIndi)
    ///   locNominalIndi = getLocalizedForcedBackendInitializedNominalIndividualNode(indi->getIndividualID())
    ///   mark…NonConceptSetRelatedAndNeighbourLabelRelatedProcessing(locNominalIndi); mark…ForDisjointRoles(processIndi, role)
    ///   nominalConDepTrackPoint=null
    ///   if -indi->getIndividualID()!=locNominalIndi->getIndividualNodeID() && locNominalIndi->getIndividualMergingHash(false):
    ///       nominalConDepTrackPoint = locNominalIndi->getIndividualMergingHash(false)->value(indi->getIndividualID()).getDependencyTrackPoint()
    ///   if !negate:
    ///     if !hasIndividualsLink(processIndi, locNominalIndi, role, true):
    ///       valueDepNode=createVALUEDependency(nextDepTrackPoint, processIndi, conDes, depTrackPoint, nominalConDepTrackPoint)
    ///       createNewIndividualsLinksReapplyed(processIndi, locNominalIndi, role->getIndirectSuperRoleList(), role, nextDepTrackPoint, true)
    ///       if !processIndi nominal: propagateIndividualNodeNominalConnectionStatusToAncestors(processIndi, locNominalIndi)
    ///       propagateIndividualNodeModified(locNominalIndi); addIndividualToProcessingQueue(locNominalIndi)
    ///   else:
    ///     negValueDepNode=createNEGVALUEDependency(nextDepTrackPoint, processIndi, conDes, depTrackPoint, nominalConDepTrackPoint)
    ///     createIndividualNodeNegationLink(processIndi, locNominalIndi, role, nextDepTrackPoint)
    ///     if !processIndi nominal: propagateIndividualNodeNominalConnectionStatusToAncestors(processIndi, locNominalIndi)
    ///     addIndividualToProcessingQueue(locNominalIndi)
    /// ```
    pub fn apply_value_rule(
        &mut self,
        process_indi: &mut NodeId,
        con_pro_des: &mut ConProcDescId,
        negate: bool,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        // W3-DEFER[macro]: STATINC(VALUERULEAPPLICATIONCOUNT, calc_alg_context)
        // Prelude (cpp 14608–14612), all deps available: the rule's first unported
        // dependency is `checkBackendCachedNominalConnection`.
        let con_des: ConDescId = calc_alg_context
            .process_context()
            .con_proc_desc(*con_pro_des)
            .get_concept_descriptor();
        let concept: ConceptId = calc_alg_context
            .process_context()
            .con_desc(con_des)
            .get_concept();
        let role = calc_alg_context
            .ontology_arenas()
            .concept(concept)
            .get_role();
        let indi = calc_alg_context
            .ontology_arenas()
            .concept(concept)
            .get_nominal_individual();
        let dep_track_point: TrackPointId = calc_alg_context
            .process_context()
            .con_proc_desc(*con_pro_des)
            .get_dependency_track_point();
        let _ = (process_indi, negate, role, indi, dep_track_point);
        // PORT-PENDING: past the prelude the rule needs
        // `checkBackendCachedNominalConnection` /
        // `getLocalizedForcedBackendInitializedNominalIndividualNode` (backend-cache
        // nominal subsystem, units 16/17 + W6 Cache), the individual-merging-hash
        // satellite (W2-DEFER) and the VALUE/NEGVALUE dependency creators + link
        // creators (units 28/29) — none ported.
        todo!("W3-DEFER: applyVALUERule — backend-cache nominal connection / merging-hash / link creators unported");
    }

    // =======================================================================
    // Functional / cardinality merging (cpp 14689–15006).
    // =======================================================================

    /// Port of `CCalculationTableauCompletionTaskHandleAlgorithm::applyFUNCTIONALRule`.
    ///
    /// PORT-PENDING: merges all role successors into one. Faithful structure
    /// (cpp 14689–14820):
    /// ```text
    /// STATINC(FUNCTIONALRULEAPPLICATIONCOUNT); conDes/concept/role/depTrackPoint/conceptOpLinkerIt; reapplied=conProDes->isConceptReapplied()
    /// baseRoleSuccIt = processIndi->getRoleSuccessorLinkIterator(role); roleSuccIt=baseRoleSuccIt
    /// firstSuccNode=null; firstLink=null; nominalNode=processIndi->isNominalIndividualNode()
    /// requiresNNRule=false; hasAlreadyMergingNominal=false
    /// if nominalNode && roleSuccIt.hasNext():   // NN-rule pre-scan
    ///   while !hasAlreadyMergingNominal && checkNNRoleSuccIt.hasNext():
    ///     link=checkNNRoleSuccIt.next()
    ///     if !requiresNNRule && link->getCreatorIndividualID()!=processIndi->getIndividualNodeID(): requiresNNRule=true; nnRequireDepTrackPoint=link->getDependencyTrackPoint()
    ///     succIndi=getSuccessorIndividual(processIndi, link); if succIndi nominal: hasAlreadyMergingNominal=true; firstSuccNode=succIndi; firstLink=link
    /// if !hasAlreadyMergingNominal:
    ///   if requiresNNRule: createNominalsSuccessorIndividuals(processIndi, role->getIndirectSuperRoleList(), role, conceptOpLinkerIt, false, nnRequireDepTrackPoint, 1); lastRoleSuccIt=processIndi->getRoleSuccessorHistoryLinkIterator(role,null); if hasNext: firstSuccNode/firstLink = that successor
    ///   else: while !firstSuccNode && roleSuccIt.hasNext(): firstLink=roleSuccIt.next(); if roleSuccIt.hasNext(): firstSuccNode=getSuccessorIndividual(processIndi, firstLink)
    /// if firstSuccNode:
    ///   // pick minimum-id successor as merge target
    ///   minIndiId=firstSuccNode->getIndividualNodeID(); search roleSuccIt for the smallest (signed, nominal-aware) id → update firstSuccNode/firstLink; if changed: roleSuccIt=baseRoleSuccIt
    ///   locFirstSuccNode=null
    ///   while roleSuccIt.hasNext() && !processIndi->hasPurgedBlockedProcessingRestrictionFlags():
    ///     link=roleSuccIt.next()
    ///     if link!=firstLink && processIndi->hasRoleSuccessorToIndividual(role, link->getOppositeIndividual(processIndi), true):
    ///       succIndi=getSuccessorIndividual(processIndi, link); clashDescriptors=null
    ///       if isIndividualNodesMergeable(firstSuccNode, succIndi, clashDescriptors):
    ///         setIndividualNodeConceptLabelSetModified(processIndi)
    ///         if !locFirstSuccNode: locFirstSuccNode=getLocalizedIndividual(firstSuccNode, link); firstSuccNode=locFirstSuccNode
    ///         locSuccIndiNode=getLocalizedIndividual(succIndi, false)
    ///         funcDepNode=createFUNCTIONALDependency(nextDepTrackPoint, processIndi, conDes, depTrackPoint, firstLink->getDependencyTrackPoint(), link->getDependencyTrackPoint())
    ///         locFirstSuccNode=getMergedIndividualNodes(locFirstSuccNode, locSuccIndiNode, nextDepTrackPoint); firstSuccNode=locFirstSuccNode; if locFirstSuccNode==locSuccIndiNode: firstLink=link
    ///         roleSuccIt=processIndi->getRoleSuccessorLinkIterator(role)
    ///         if mConfSatExpCachedSuccAbsorp && flags && locFirstSuccNode==getAncestorIndividual(processIndi): reapplySatisfiableCachedAbsorbedGeneratingConcepts(processIndi)
    ///       else: // clash
    ///         clashDescriptors=createClashedConceptDescriptor(clashDescriptors, processIndi, conDes, depTrackPoint)
    ///         clashDescriptors=createIndividualMergeCausingDescriptors(clashDescriptors, firstSuccNode, firstLink, null)
    ///         clashDescriptors=createIndividualMergeCausingDescriptors(clashDescriptors, succIndi, link, null)
    ///         throw CCalculationClashProcessingException(clashDescriptors)
    /// if !reapplied: addConceptToReapplyQueue(conDes, role, processIndi, true, depTrackPoint)
    /// ```
    pub fn apply_functional_rule(
        &mut self,
        process_indi: &mut NodeId,
        con_pro_des: &mut ConProcDescId,
        negate: bool,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        // W3-DEFER[macro]: STATINC(FUNCTIONALRULEAPPLICATIONCOUNT, calc_alg_context)
        // W3-DEFER[memory-pool]: taskMemMan / processContext
        // Prelude (cpp 14689–14694), all deps available: the rule's first unported
        // dependency is `processIndi->getRoleSuccessorLinkIterator(role)`.
        let con_des: ConDescId = calc_alg_context
            .process_context()
            .con_proc_desc(*con_pro_des)
            .get_concept_descriptor();
        let concept: ConceptId = calc_alg_context
            .process_context()
            .con_desc(con_des)
            .get_concept();
        let role = calc_alg_context
            .ontology_arenas()
            .concept(concept)
            .get_role();
        let dep_track_point: TrackPointId = calc_alg_context
            .process_context()
            .con_proc_desc(*con_pro_des)
            .get_dependency_track_point();
        let reapplied: bool = calc_alg_context
            .process_context()
            .con_proc_desc(*con_pro_des)
            .is_concept_reapplied();
        let _ = (process_indi, negate, role, dep_track_point, reapplied);
        // PORT-PENDING: past the prelude the rule needs the role-successor link
        // iterators (`getRoleSuccessorLinkIterator` / `…HistoryLinkIterator`, W2-DEFER
        // satellite), the merge subsystem (`isIndividualNodesMergeable`,
        // `getMergedIndividualNodes`, units 14/15), the NN-rule successor creator
        // (`createNominalsSuccessorIndividuals`, unit 27), the FUNCTIONAL dependency
        // creator + clash-descriptor factory (units 28–30), the `[exceptions]` clash
        // channel and the trailing `if !reapplied: addConceptToReapplyQueue(conDes,
        // role, processIndi, true, depTrackPoint)` — none ported.
        todo!("W3-DEFER: applyFUNCTIONALRule — role-successor iterators / merge subsystem / NN creator / clash channel unported");
    }

    /// Port of `CCalculationTableauCompletionTaskHandleAlgorithm::applyATMOSTRule`.
    ///
    /// PORT-PENDING: at-most-`n` qualified merging. Faithful structure
    /// (cpp 14861–15006):
    /// ```text
    /// STATINC(ATMOSTRULEAPPLICATIONCOUNT); taskMemMan/processContext; conDes/concept/role/depTrackPoint/conceptOpLinkerIt
    /// procRest=conProDes->getProcessingRestrictionSpecification(); cardinality=concept->getParameter() - 1*negate
    /// if cardinality<0: clash → createClashedConceptDescriptor; throw
    /// if cardinality==1 && !conceptOpLinkerIt: return applyFUNCTIONALRule(processIndi, conProDes, negate)
    /// if mConfSatExpCachedMergAbsorp && processIndi->hasPartialProcessingRestrictionFlags(PRFSATISFIABLECACHED|PRFCOMPLETIONGRAPHCACHED): return addSatisfiableCachedAbsorbedDisjunctionConcept(conDes, processIndi, procRest, depTrackPoint)
    /// roleSuccHash=processIndi->getReapplyRoleSuccessorHash(false); branchingMergingProcRest=null; roleSuccIt; usingLastLink=null; linkCount=0
    /// if !procRest:
    ///   if roleSuccHash: roleSuccIt=roleSuccHash->getRoleSuccessorLinkIterator(role,&linkCount,usingLastLink)
    ///   if !roleSuccIt.hasNext(): // no merging
    ///   else if cardinality<=0 && !conceptOpLinkerIt: clash (concept + link descriptor); throw
    ///   if mConfAtleastAtmostFastClashCheck: walk label set for a conflicting CCATLEAST whose role is a super-role → clash; throw
    ///   atMostDepNode=createATMOSTDependency(processIndi, conDes, depTrackPoint); atMostNonDetDepTrackPoint=createNonDeterministicDependencyTrackPointBranch(atMostDepNode, true)
    ///   branchingMergingProcRest = new CBranchingMergingProcessingRestrictionSpecification(); init…(); initDependencyTracker(atMostNonDetDepTrackPoint); initMergingDependencyNode(atMostDepNode)
    ///   if getUsedUnsatisfiableCacheRetrievalStrategy()->testUnsatisfiableCacheForMergingInitialization(conProDes, processIndi): testIndividualNodeUnsatisfiableCached(processIndi)
    /// else:
    ///   prevBranchingMergingProcRest=(…)procRest; roleSuccIt=roleSuccHash->getRoleSuccessorHistoryLinkIterator(role, prevBranchingMergingProcRest->getLastIndividualLink(), &linkCount)
    ///   if cardinality<=0 && linkCount>0 && !conceptOpLinkerIt: clash; throw
    ///   newBranchingMergingProcRest = new CBranchingMergingProcessingRestrictionSpecification(prevBranchingMergingProcRest); branchingMergingProcRest=newBranchingMergingProcRest
    /// initializeMergingIndividualNodes(processIndi, conProDes, &roleSuccIt, usingLastLink, conceptOpLinkerIt, branchingMergingProcRest)
    /// qualifyMergingIndividualNodes(processIndi, conProDes, branchingMergingProcRest)
    /// if mConfPairwiseMerging: mergeMergingIndividualNodesPairwise(processIndi, conProDes, linkCount, cardinality, branchingMergingProcRest)
    /// else: mergeMergingIndividualNodes(processIndi, conProDes, linkCount, cardinality, branchingMergingProcRest)
    /// addConceptToReapplyQueue(conDes, role, processIndi, branchingMergingProcRest, depTrackPoint)
    /// ```
    pub fn apply_atmost_rule(
        &mut self,
        process_indi: &mut NodeId,
        con_pro_des: &mut ConProcDescId,
        negate: bool,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        // W3-DEFER[macro]: STATINC(ATMOSTRULEAPPLICATIONCOUNT, calc_alg_context)
        // W3-DEFER[memory-pool]: taskMemMan / processContext
        let con_des: ConDescId = calc_alg_context
            .process_context()
            .con_proc_desc(*con_pro_des)
            .get_concept_descriptor();
        let concept: ConceptId = calc_alg_context
            .process_context()
            .con_desc(con_des)
            .get_concept();
        let role = calc_alg_context
            .ontology_arenas()
            .concept(concept)
            .get_role();
        let dep_track_point: TrackPointId = calc_alg_context
            .process_context()
            .con_proc_desc(*con_pro_des)
            .get_dependency_track_point();
        // conceptOpLinkerIt = concept->getOperandList(); `!conceptOpLinkerIt` ≡ unqualified.
        let has_operands: bool = !calc_alg_context
            .ontology_arenas()
            .concept(concept)
            .get_operand_list()
            .is_empty();
        let proc_rest: RestrictionSpecId = calc_alg_context
            .process_context()
            .con_proc_desc(*con_pro_des)
            .get_processing_restriction_specification();
        let mut cardinality: Cint64 = calc_alg_context
            .ontology_arenas()
            .concept(concept)
            .get_parameter();
        if negate {
            cardinality -= 1;
        }
        if cardinality < 0 {
            // clash: createClashedConceptDescriptor + throw CCalculationClashProcessingException
            let clash = self.create_clashed_concept_descriptor(
                Id::NONE,
                process_indi,
                con_des,
                dep_track_point,
                calc_alg_context,
            );
            calc_alg_context.raise_clash(clash);
            return;
        } else if cardinality == 1 && !has_operands {
            // KONCLUDE-PORT-NOTE[api]: Konclude delegates unqualified at-most-1 to
            // applyFUNCTIONALRule (the NN-rule pre-scan + min-id merge target). That rule
            // is PORT-PENDING, so the W14 port handles the functional case uniformly
            // through the generic at-most merge/clash path below with an empty (⊤)
            // qualifier filter (every R-successor counts). The NN-rule for nominal
            // predecessors runs at the head of that path (`ht_apply_nn_rule`,
            // docs/HYBRID-CB-HT.md section 22). Fall through (no early return).
        }
        let concept_op_linker: Vec<NegLink<ConceptId>> = calc_alg_context
            .ontology_arenas()
            .concept(concept)
            .get_operand_list()
            .to_vec();
        // Konclude cpp 14902-14933 (`mConfAtleastAtmostFastClashCheck`): before
        // initializing merging or absorbing, detect a direct label clash with
        // an existing `≥n R'.C` / `¬≤(n-1) R'.C` / `∃R'.C` where `n > cardinality`,
        // `R' ⊑* role`, and `C_atmost` is unqualified or identical to `C`.
        if self.ht_atmost_fast_clash_check(
            process_indi,
            con_des,
            dep_track_point,
            role,
            &concept_op_linker,
            cardinality,
            calc_alg_context,
        ) {
            return;
        }
        // An unqualified `≤1 R` is Konclude's `applyFUNCTIONALRule` (cpp
        // 14933-14935), which runs before this absorption test and is never
        // absorbed (docs/HYBRID-CB-HT.md section 23).
        if self.conf_sat_exp_cached_merg_absorp
            && !super::satexp_absorb::atmost_is_functional_rule(
                calc_alg_context.ontology_arenas(),
                concept,
                negate,
            )
            && calc_alg_context
                .process_context()
                .node(*process_indi)
                .has_partial_processing_restriction_flags(
                    IndividualProcessNode::PRF_SATISFIABLECACHED
                        | IndividualProcessNode::PRF_COMPLETIONGRAPHCACHED,
                )
        {
            self.saturation_cached_absorbed_disjunction_count += 1; // STATINC(SATCACHEDABSORBEDMERGINGCONCEPTSCOUNT)
            self.add_satisfiable_cached_absorbed_disjunction_concept(
                con_des,
                *process_indi,
                proc_rest,
                dep_track_point,
                calc_alg_context,
            );
            return;
        }
        if super::satexp_absorb::parent_is_live_sat_cached(
            calc_alg_context
                .process_context()
                .node(*process_indi)
                .processing_restriction_flags(),
        ) {
            let is_functional_rule = super::satexp_absorb::atmost_is_functional_rule(
                calc_alg_context.ontology_arenas(),
                concept,
                negate,
            );
            let anc_depth = calc_alg_context
                .process_context()
                .node(*process_indi)
                .individual_ancestor_depth();
            let links = self.ht_role_successor_links(*process_indi, role, calc_alg_context);
            if !is_functional_rule || links.len() > 1 {
                for &(_, succ_indi) in &links {
                    let needs_unblock = {
                        let s = calc_alg_context.process_context().node(succ_indi);
                        s.individual_ancestor_depth() > anc_depth
                            && s.has_partial_processing_restriction_flags(
                                IndividualProcessNode::PRF_ANCESTORSATURATIONBLOCKINGCACHED,
                            )
                            && !s.has_partial_processing_restriction_flags(
                                IndividualProcessNode::PRF_ANCESTORSATURATIONBLOCKINGCACHEDABOLISHED,
                            )
                    };
                    if needs_unblock {
                        let loc =
                            self.get_localized_individual(succ_indi, false, calc_alg_context);
                        calc_alg_context
                            .process_context_mut()
                            .node_mut(loc)
                            .add_processing_restriction_flags(
                                IndividualProcessNode::PRF_ANCESTORSATURATIONBLOCKINGCACHEDABOLISHED,
                            );
                        self.add_individual_to_processing_queue(loc, calc_alg_context);
                    }
                }
            }
        }
        if self.conf_atmost_rest {
            // --- the `branchingMergingProcRest` resume path (KM_HT_ATMOST_REST,
            // cpp 14891–15005): resolve/create the rest, scan only the links
            // added since the last fire, then run the rest-driven spine. ---
            let rest_id = self.ht_atmost_resolve_rest(
                process_indi,
                con_des,
                dep_track_point,
                proc_rest,
                calc_alg_context,
            );
            // Unsat-cache probe after the fresh merging-restriction init (cpp
            // 14959: `testUnsatisfiableCacheForMergingInitialization`,
            // constant-true; Konclude throws out of the rule on a hit).
            // Pending-gated: `raise_clash` overwrites the signal.
            if !calc_alg_context.has_pending_signal() {
                self.test_individual_node_unsatisfiable_cached(*process_indi, calc_alg_context);
                if calc_alg_context.has_pending_signal() {
                    return;
                }
            }
            // fast clash (cpp 14902–14908 / 14967–14973): an unqualified ≤0
            // with any `role`-link is refuted by the link itself.
            if cardinality <= 0 && !has_operands {
                if let Some(&(link, _)) = self
                    .ht_role_successor_links(*process_indi, role, calc_alg_context)
                    .first()
                {
                    let link_tp = calc_alg_context
                        .process_context()
                        .edge(link)
                        .get_dependency_track_point();
                    let clash = self.create_clashed_concept_descriptor(
                        Id::NONE,
                        process_indi,
                        con_des,
                        dep_track_point,
                        calc_alg_context,
                    );
                    let clash = self.create_clashed_individual_link_descriptor(
                        clash,
                        link,
                        link_tp,
                        calc_alg_context,
                    );
                    calc_alg_context.raise_clash(clash);
                    return;
                }
            }
            if self.ht_atmost_initialize_merging_nodes(
                process_indi,
                role,
                &concept_op_linker,
                cardinality,
                con_des,
                dep_track_point,
                rest_id,
                calc_alg_context,
            ) {
                return;
            }
            self.ht_atmost_qualify_merge_rest(
                process_indi,
                role,
                &concept_op_linker,
                negate,
                cardinality,
                dep_track_point,
                con_des,
                rest_id,
                calc_alg_context,
            );
            if calc_alg_context.has_pending_signal() {
                return;
            }
            // installReapplication (cpp 15001–15005), rest-carrying: a STATIC
            // descriptor installed once per (node, ≤n concept) — see the
            // KONCLUDE-PORT-NOTE on `add_concept_to_reapply_queue_role_restricted_static`.
            let is_concept_reapplied: bool = calc_alg_context
                .process_context()
                .con_proc_desc(*con_pro_des)
                .is_concept_reapplied();
            if !is_concept_reapplied {
                self.add_concept_to_reapply_queue_role_restricted_static(
                    con_des,
                    role,
                    *process_indi,
                    rest_id.raw,
                    dep_track_point,
                    calc_alg_context,
                );
            }
            return;
        }
        let _ = proc_rest;
        // W14-number: the merge/clash spine, over the live role-successor iterator +
        // the real distinct-edge hash. conceptOpLinkerIt = concept->getOperandList()
        // (the at-most qualifier C; empty ⇒ unqualified/functional). The role-succ-hash
        // satellite iterators (W2-DEFER), the at-most fast-clash label walk, the
        // unsat-cache retrieval strategy stay PORT-PENDING; the ATMOST dependency +
        // branching-merging restriction-spec resume machinery is LIVE behind
        // `KM_HT_ATMOST_REST` (see `ht_atmost_qualify_merge_rest`).
        self.ht_apply_atmost_merge(
            process_indi,
            role,
            &concept_op_linker,
            negate,
            cardinality,
            dep_track_point,
            con_des,
            calc_alg_context,
        );

        // A merge clash throws in the C++ (skipping the registration below) — the
        // port signals instead of unwinding, so return here like the exception would.
        if calc_alg_context.has_pending_signal() {
            return;
        }

        // installReapplication (cpp 15001–15005): keep the ≤n restriction armed so a
        // LATER `role`-link re-fires this rule — without it the merge/clash check only
        // sees the successors that happen to exist NOW, an order-dependent closure.
        // KONCLUDE-PORT-NOTE[api]: Konclude registers the dynamic
        // `branchingMergingProcRest` descriptor to resume its branching-merging state
        // machine; the greedy merge has no state to resume, so the port registers the
        // plain-role STATIC descriptor (the `applyALLRule` pattern) — every future
        // link re-runs the whole rule, a sound superset. The `is_concept_reapplied`
        // guard keeps the queue duplicate-free.
        let is_concept_reapplied: bool = calc_alg_context
            .process_context()
            .con_proc_desc(*con_pro_des)
            .is_concept_reapplied();
        if !is_concept_reapplied {
            self.add_concept_to_reapply_queue_role(
                con_des,
                role,
                *process_indi,
                true,
                dep_track_point,
                calc_alg_context,
            );
        }
    }

    // =======================================================================
    // At-least / nominal generation (cpp 16068–16259).
    // =======================================================================

    /// Port of `CCalculationTableauCompletionTaskHandleAlgorithm::applyATLEASTRule`.
    ///
    /// PORT-PENDING: at-least-`n` distinct-successor generation. Faithful structure
    /// (cpp 16068–16153):
    /// ```text
    /// STATINC(ATLEASTRULEAPPLICATIONCOUNT); conDes/concept/role/depTrackPoint/conceptOpLinkerIt
    /// cardinality = concept->getParameter() + 1*negate
    /// if cardinality<=0: return
    /// else if cardinality==1: applySOMERule(processIndi, conProDes, false)
    /// if mConfSatExpCachedSuccAbsorp && processIndi->hasPartialProcessingRestrictionFlags(PRFSATISFIABLECACHED|PRFSIGNATUREBLOCKINGCACHED|PRFCOMPLETIONGRAPHCACHED|PRFSATURATIONSUCCESSORCREATIONBLOCKINGCACHED): return addSatisfiableCachedAbsorbedGeneratingConcept(conDes, processIndi, depTrackPoint)
    /// alreadyExistSuitableSuccessors = hasDistinctRoleSuccessorConcepts(processIndi, role, conceptOpLinkerIt, false, cardinality)
    /// if !alreadyExistSuitableSuccessors:
    ///   if mConfAtleastAtmostFastClashCheck: walk label set for a conflicting CCATMOST whose role is a super-role of this role → clash; throw
    ///   if getUsedUnsatisfiableCacheRetrievalStrategy()->testUnsatisfiableCacheForSuccessorGeneration(conProDes, processIndi): testIndividualNodeUnsatisfiableCached(processIndi)
    ///   ++mAppliedATLEASTRuleCount
    ///   atleastDepNode=createATLEASTDependency(nextDepTrackPoint, processIndi, conDes, depTrackPoint)
    ///   indiList=PROCESSINGLIST; createDistinctSuccessorIndividuals(processIndi, conDes, indiList, role->getIndirectSuperRoleList(), role, conceptOpLinkerIt, false, nextDepTrackPoint, cardinality)
    ///   for succIndi in indiList: STATINC(DISTINCTSUCCESSORINDINODECREATIONCOUNT); if processIndi nominal && level<=0: succIndi->setExtendedQueueProcessing(true); addIndividualToProcessingQueue(succIndi)
    /// ```
    pub fn apply_atleast_rule(
        &mut self,
        process_indi: &mut NodeId,
        con_pro_des: &mut ConProcDescId,
        negate: bool,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        // W3-DEFER[macro]: STATINC(ATLEASTRULEAPPLICATIONCOUNT, calc_alg_context)
        let con_des: ConDescId = calc_alg_context
            .process_context()
            .con_proc_desc(*con_pro_des)
            .get_concept_descriptor();
        let concept: ConceptId = calc_alg_context
            .process_context()
            .con_desc(con_des)
            .get_concept();
        let role = calc_alg_context
            .ontology_arenas()
            .concept(concept)
            .get_role();
        let dep_track_point: TrackPointId = calc_alg_context
            .process_context()
            .con_proc_desc(*con_pro_des)
            .get_dependency_track_point();
        let mut cardinality: Cint64 = calc_alg_context
            .ontology_arenas()
            .concept(concept)
            .get_parameter();
        if negate {
            cardinality += 1;
        }
        if cardinality <= 0 {
            return;
        } else if cardinality == 1 {
            // at-least-1 ≡ ∃.
            self.apply_some_rule(process_indi, con_pro_des, false, calc_alg_context);
        } else {
            // W14-number: distinct-successor generation, over the live ∃-rule
            // primitives. conceptOpLinkerIt = concept->getOperandList() (the qualifier C).
            let concept_op_linker: Vec<NegLink<ConceptId>> = calc_alg_context
                .ontology_arenas()
                .concept(concept)
                .get_operand_list()
                .to_vec();
            let is_value_shortcut = super::satexp_absorb::some_is_value_shortcut(
                calc_alg_context.ontology_arenas(),
                &concept_op_linker,
                false,
            );
            if self.conf_sat_exp_cached_succ_absorp
                && !is_value_shortcut
                && calc_alg_context
                    .process_context()
                    .node(*process_indi)
                    .has_partial_processing_restriction_flags(
                        IndividualProcessNode::PRF_SATISFIABLECACHED
                            | IndividualProcessNode::PRF_SIGNATUREBLOCKINGCACHED
                            | IndividualProcessNode::PRF_COMPLETIONGRAPHCACHED
                            | IndividualProcessNode::PRF_SATURATIONSUCCESSORCREATIONBLOCKINGCACHED,
                    )
                && self.is_generating_concept_satisfiable_cached_absorpable(
                    process_indi,
                    con_des,
                    calc_alg_context,
                )
            {
                self.saturation_cached_absorbed_generating_count += 1; // STATINC(SATCACHEDABSORBEDGENERATINGCONCEPTSCOUNT)
                self.add_satisfiable_cached_absorbed_generating_concept(
                    con_des,
                    *process_indi,
                    dep_track_point,
                    calc_alg_context,
                );
                return;
            }
            // alreadyExistSuitableSuccessors = hasDistinctRoleSuccessorConcepts(...) —
            // if `cardinality` distinct R-successors already carry C, nothing to do.
            let existing = self.ht_role_successors_with_concepts(
                *process_indi,
                role,
                &concept_op_linker,
                negate,
                calc_alg_context,
            );
            // Konclude's test (cpp 16145, `hasDistinctRoleSuccessorConcepts`,
            // cpp 20255–20290) counts only successors that the distinct hash
            // separates. Counting every qualified neighbour, as the port did,
            // let one ≥n R.C be satisfied by neighbours that a later merge
            // identifies: a self edge `R(x,x)` of a reflexive role made `x`
            // its own R-neighbour, so `≥2 R⁻` on `x` found `x` and a ∃R⁻
            // successor `y`; `y`'s functional `R` then merged `y` into `x`
            // and the at-least was never applied again (docs/HYBRID-CB-HT.md
            // section 21, `min1722`, `min526`). The rule is now skipped only
            // when `cardinality` of the qualified successors are pairwise
            // distinct, the condition of the SROIQ ≥-rule.
            if (existing.len() as Cint64) >= cardinality
                && self.ht_has_pairwise_distinct_subset(
                    &existing,
                    cardinality,
                    calc_alg_context,
                )
            {
                return;
            }
            // Konclude cpp 16086-16117 (`mConfAtleastAtmostFastClashCheck`):
            // detect a direct label clash with an existing `≤m R'.C` /
            // `¬≥(m+1) R'.C` where `cardinality > m`, `role ⊑* R'`, and
            // `C_atmost` is unqualified or identical to `concept_op_linker`.
            if self.ht_atleast_fast_clash_check(
                process_indi,
                con_des,
                dep_track_point,
                role,
                &concept_op_linker,
                cardinality,
                false,
                calc_alg_context,
            ) {
                return;
            }
            // Unsat-cache probe before generating the ≥n successors (cpp
            // 16132: `testUnsatisfiableCacheForSuccessorGeneration`,
            // constant-true). A hit clashes the parent and aborts the
            // generation. Pending-gated: `raise_clash` overwrites the signal.
            if !calc_alg_context.has_pending_signal() {
                self.test_individual_node_unsatisfiable_cached(*process_indi, calc_alg_context);
                if calc_alg_context.has_pending_signal() {
                    return;
                }
            }
            self.applied_atleast_rule_count += 1; // ++mAppliedATLEASTRuleCount

            // Konclude cpp 16237–16252 does not use the reduced W14 helper here.
            // It creates the ATLEAST dependency and calls the full
            // `createDistinctSuccessorIndividuals`, whose per-successor loop replays
            // the creation saturation node before installing the role links and
            // qualifier.  Skipping that replay left every cardinality-created
            // successor to rediscover a large deterministic closure by branching
            // (ORE 14817: the first three successor pairs, nodes 1001–1006).
            let mut next_dep_track_point = TrackPointId::NONE;
            self.create_atleast_dependency(
                &mut next_dep_track_point,
                process_indi,
                con_des,
                dep_track_point,
                calc_alg_context,
            );
            let mut role_linker = calc_alg_context
                .ontology_arenas()
                .role(role)
                .get_indirect_super_role_list()
                .to_vec();
            if !role_linker
                .iter()
                .any(|link| !link.negated && link.target == role)
            {
                // Konclude's preprocessed indirect-super-role list is
                // reflexive. Keep the faithful successor routine usable for
                // hand-built roles and bridge inputs that only retain strict
                // super roles, just as the SOME path does above.
                role_linker.insert(
                    0,
                    NegLink {
                        target: role,
                        negated: false,
                    },
                );
            }
            if !self.completion_distinct_successor_within_budget(
                cardinality,
                role_linker.len(),
                calc_alg_context,
            ) {
                return;
            }
            let mut created_successors = Vec::new();
            self.create_distinct_successor_individuals(
                process_indi,
                con_des,
                &mut created_successors,
                &role_linker,
                role,
                &concept_op_linker,
                false,
                next_dep_track_point,
                cardinality,
                calc_alg_context,
            );
            if calc_alg_context.has_pending_signal() {
                return;
            }
            let source_is_low_nominal = {
                let source = calc_alg_context.process_context().node(*process_indi);
                source.is_nominal_individual_node() && source.individual_nominal_level() <= 0
            };
            for successor in created_successors {
                if is_value_shortcut {
                    calc_alg_context
                        .process_context_mut()
                        .node_mut(successor)
                        .clear_processing_restriction_flags(
                            super::satexp_absorb::VALUE_SHORTCUT_CLEARED_ANCESTOR_FLAGS,
                        );
                }
                if self.should_clear_unabsorbed_ancestor_sat_block_for_atleast(
                    calc_alg_context,
                    *process_indi,
                    successor,
                    role,
                ) {
                    calc_alg_context
                        .process_context_mut()
                        .node_mut(successor)
                        .clear_processing_restriction_flags(
                            IndividualProcessNode::PRF_ANCESTORSATURATIONBLOCKINGCACHED,
                        );
                }
                if source_is_low_nominal {
                    calc_alg_context
                        .process_context_mut()
                        .node_mut(successor)
                        .set_extended_queue_processing(true);
                }
                self.add_individual_to_processing_queue(successor, calc_alg_context);
            }
        }
    }

    #[inline]
    fn ht_role_subsumes(
        onto: &super::super::model::ontology::OntologyArenas,
        sub: RoleId,
        sup: RoleId,
    ) -> bool {
        sub.is_some()
            && sup.is_some()
            && (sub == sup
                || onto
                    .role(sub)
                    .get_indirect_super_role_list()
                    .iter()
                    .any(|link| !link.negated && link.target == sup))
    }

    /// Port of Konclude's `mConfAtleastAtmostFastClashCheck` in `applyATMOSTRule`
    /// (`cpp 14902-14933`): detects a direct contradiction between `≤m role.C`
    /// and an existing `≥n R'.C'` / `¬≤(n-1) R'.C'` / `∃R'.C'` on `*process_indi`
    /// when `n > m`, `R' ⊑* role`, and `C` is unqualified (`⊤`) or identical to `C'`.
    fn ht_atmost_fast_clash_check(
        &mut self,
        process_indi: &mut NodeId,
        con_des: ConDescId,
        dep_track_point: TrackPointId,
        role: RoleId,
        concept_op_linker: &[NegLink<ConceptId>],
        cardinality: Cint64,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        if !self.conf_atleast_atmost_fast_clash_check || role.is_none() {
            return false;
        }
        if cardinality > 0
            && !calc_alg_context
                .process_context()
                .node(*process_indi)
                .has_partial_processing_restriction_flags(
                    IndividualProcessNode::PRF_HAS_ATLEAST_CONCEPT,
                )
        {
            return false;
        }
        let clash_partner: Option<(ConDescId, TrackPointId)> = {
            let pc = calc_alg_context.process_context();
            let onto = calc_alg_context.ontology_arenas();
            let n = pc.node(*process_indi);
            let con_set = if n.use_reapply_con_label_set.is_some() {
                n.use_reapply_con_label_set
            } else {
                n.reapply_con_label_set
            };
            let mut found = None;
            if con_set.is_some() {
                let mut cur = pc
                    .label_set(con_set)
                    .get_adding_sorted_concept_description_linker();
                while cur.is_some() {
                    let cd = pc.con_desc(cur);
                    let other_con = cd.get_concept();
                    let other_neg = cd.is_negated();
                    let other_c = onto.concept(other_con);
                    let other_op = other_c.get_operator_code();
                    let other_atleast: Option<(Cint64, bool)> = if !other_neg
                        && other_op == op::CCATLEAST
                    {
                        Some((other_c.get_parameter(), false))
                    } else if other_neg && other_op == op::CCATMOST {
                        Some((other_c.get_parameter() + 1, false))
                    } else if !other_neg && other_op == op::CCSOME {
                        Some((1, false))
                    } else if other_neg && other_op == op::CCALL {
                        Some((1, true))
                    } else {
                        None
                    };
                    if let Some((atleast_card, unqualified_only)) = other_atleast {
                        if atleast_card > cardinality
                            && Self::ht_role_subsumes(onto, other_c.get_role(), role)
                            && (concept_op_linker.is_empty()
                                || (!unqualified_only
                                    && self.has_identical_concept_operands(
                                        other_c.get_operand_list(),
                                        concept_op_linker,
                                    )))
                        {
                            found = Some((cur, cd.get_dependency_track_point()));
                            break;
                        }
                    }
                    cur = cd.get_next_concept_descriptor();
                }
            }
            found
        };
        if let Some((other_cd, other_dep_tp)) = clash_partner {
            let mut clash = self.create_clashed_concept_descriptor(
                Id::NONE,
                process_indi,
                con_des,
                dep_track_point,
                calc_alg_context,
            );
            clash = self.create_clashed_concept_descriptor(
                clash,
                process_indi,
                other_cd,
                other_dep_tp,
                calc_alg_context,
            );
            calc_alg_context.raise_clash(clash);
            return true;
        }
        false
    }

    /// Port of Konclude's `mConfAtleastAtmostFastClashCheck` in `applyATLEASTRule`
    /// (`cpp 16086-16117`): detects a direct contradiction between `≥n role.C`
    /// (or `∃role.C` / `¬∀role.C`) and an existing `≤m R'.C'` / `¬≥(m+1) R'.C'`
    /// on `*process_indi` when `n > m`, `role ⊑* R'`, and `C'` is unqualified (`⊤`)
    /// or (when `!unqualified_only`) identical to `C`.
    fn ht_atleast_fast_clash_check(
        &mut self,
        process_indi: &mut NodeId,
        con_des: ConDescId,
        dep_track_point: TrackPointId,
        role: RoleId,
        concept_op_linker: &[NegLink<ConceptId>],
        cardinality: Cint64,
        unqualified_only: bool,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        if !self.conf_atleast_atmost_fast_clash_check || role.is_none() {
            return false;
        }
        // Global functional role (or functional super-role): any large `≥n role.C`
        // (`n >= 64`) is immediately unsatisfiable in O(1) without allocating
        // `n` distinct successors. Small bounds (`n < 64`) use the standard
        // `≤1` clash path so existing clash-dependency schedules stay untouched.
        if cardinality >= 64 {
            let role_is_functional = {
                let onto = calc_alg_context.ontology_arenas();
                let r = onto.role(role);
                r.is_functional()
                    || r.get_indirect_super_role_list()
                        .iter()
                        .any(|link| !link.negated && onto.role(link.target).is_functional())
            };
            if role_is_functional {
                let clash = self.create_clashed_concept_descriptor(
                    Id::NONE,
                    process_indi,
                    con_des,
                    dep_track_point,
                    calc_alg_context,
                );
                calc_alg_context.raise_clash(clash);
                return true;
            }
        }
        let need_flag = if cardinality <= 1 {
            IndividualProcessNode::PRF_HAS_ZERO_ATMOST_CONCEPT
        } else {
            IndividualProcessNode::PRF_HAS_ATMOST_CONCEPT
        };
        if !calc_alg_context
            .process_context()
            .node(*process_indi)
            .has_partial_processing_restriction_flags(need_flag)
        {
            return false;
        }
        let clash_partner: Option<(ConDescId, TrackPointId)> = {
            let pc = calc_alg_context.process_context();
            let onto = calc_alg_context.ontology_arenas();
            let n = pc.node(*process_indi);
            let con_set = if n.use_reapply_con_label_set.is_some() {
                n.use_reapply_con_label_set
            } else {
                n.reapply_con_label_set
            };
            let mut found = None;
            if con_set.is_some() {
                let mut cur = pc
                    .label_set(con_set)
                    .get_adding_sorted_concept_description_linker();
                while cur.is_some() {
                    let cd = pc.con_desc(cur);
                    let other_con = cd.get_concept();
                    let other_neg = cd.is_negated();
                    let other_c = onto.concept(other_con);
                    let other_op = other_c.get_operator_code();
                    let other_atmost: Option<Cint64> = if !other_neg && other_op == op::CCATMOST {
                        Some(other_c.get_parameter())
                    } else if other_neg && other_op == op::CCATLEAST {
                        Some(other_c.get_parameter() - 1)
                    } else {
                        None
                    };
                    if let Some(atmost_card) = other_atmost {
                        if cardinality > atmost_card
                            && Self::ht_role_subsumes(onto, role, other_c.get_role())
                        {
                            let other_ops = other_c.get_operand_list();
                            if other_ops.is_empty()
                                || (!unqualified_only
                                    && self.has_identical_concept_operands(
                                        concept_op_linker,
                                        other_ops,
                                    ))
                            {
                                found = Some((cur, cd.get_dependency_track_point()));
                                break;
                            }
                        }
                    }
                    cur = cd.get_next_concept_descriptor();
                }
            }
            found
        };
        if let Some((other_cd, other_dep_tp)) = clash_partner {
            let mut clash = self.create_clashed_concept_descriptor(
                Id::NONE,
                process_indi,
                con_des,
                dep_track_point,
                calc_alg_context,
            );
            clash = self.create_clashed_concept_descriptor(
                clash,
                process_indi,
                other_cd,
                other_dep_tp,
                calc_alg_context,
            );
            calc_alg_context.raise_clash(clash);
            return true;
        }
        false
    }

    /// Port of `CCalculationTableauCompletionTaskHandleAlgorithm::applyNOMINALRule`.
    ///
    /// PORT-PENDING: nominal merging (positive) / distinctness (negated). Faithful
    /// structure (cpp 16162–16259):
    /// ```text
    /// STATINC(NOMINALRULEAPPLICATIONCOUNT); conDes/concept; indi=concept->getNominalIndividual(); depTrackPoint
    /// nominalNode = getCorrectedNominalIndividualNode(-indi->getIndividualID())
    /// if !negate:
    ///   if nominalNode->getIndividualNodeID()!=processIndi->getIndividualNodeID():
    ///     locNominalNode=getLocalizedForcedBackendInitializedNominalIndividualNode(nominalNode); mark…NonConceptSetRelatedAndNeighbourLabelRelatedProcessing(locNominalNode)
    ///     locNominalNodeConSet=locNominalNode->getReapplyConceptLabelSet(true); nominalConcept=indi->getIndividualNominalConcept(); nominalConDes=null; nominalConDepTrackPoint=null
    ///     if -indi->getIndividualID()!=locNominalNode->getIndividualNodeID(): locNominalNodeConSet->getConceptDescriptor(nominalConcept, nominalConDes, nominalConDepTrackPoint)
    ///     STATINC(INDINODENOMINALMERGECOUNT); clashDescriptors=null
    ///     if isIndividualNodesMergeable(processIndi, locNominalNode, clashDescriptors):
    ///       propagateIndividualNodeNominalConnectionStatusToAncestors(processIndi, locNominalNode)
    ///       nominalDepNode=createNOMINALDependency(nextDepTrackPoint, processIndi, conDes, depTrackPoint, nominalConDepTrackPoint)
    ///       mergedNode=getMergedIndividualNodes(processIndi, locNominalNode, nextDepTrackPoint)
    ///     else: clashDescriptors=createClashedConceptDescriptor(…, processIndi, conDes, depTrackPoint); if nominalConDes: createClashedConceptDescriptor(…, locNominalNode, nominalConDes, nominalConDepTrackPoint); throw
    /// else:  // negated: enforce distinctness, detect identity clash
    ///   clashed=false; clashDescriptors=null
    ///   if processIndi->getNominalIndividual() && processIndi->getNominalIndividual()->getIndividualID()==indi->getIndividualID(): clashed=true; descriptors=conDes + nominalNode->getDependencyTrackPoint()
    ///   indiMergingHash=processIndi->getIndividualMergingHash(false); if indiMergingHash && indiMergingHash->hasMergedIndividual(indi->getIndividualID()): clashed=true; descriptors=conDes + mergingData.getDependencyTrackPoint()
    ///   if clashed: throw CCalculationClashProcessingException(clashDescriptors)
    ///   locNominalNode=getLocalizedIndividual(nominalNode, false); nominalConDepTrackPoint = (-indi id != loc id) ? locNominalNode->getIndividualMergingHash(true)->value(indi id).getDependencyTrackPoint() : null
    ///   nominalDepNode=createNOMINALDependency(nextDepTrackPoint, processIndi, conDes, depTrackPoint, nominalConDepTrackPoint)
    ///   disEdge = new CDistinctEdge(); disEdge->initDistinctEdge(processIndi, locNominalNode, nextDepTrackPoint)
    ///   processIndi->getDistinctHash(true)->insertDistinctIndividual(locNominalNode->getIndividualNodeID(), disEdge)
    ///   locNominalNode->getDistinctHash(true)->insertDistinctIndividual(processIndi->getIndividualNodeID(), disEdge)
    /// ```
    pub fn apply_nominal_rule(
        &mut self,
        process_indi: &mut NodeId,
        con_pro_des: &mut ConProcDescId,
        negate: bool,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        // W3-DEFER[macro]: STATINC(NOMINALRULEAPPLICATIONCOUNT, calc_alg_context)
        // Prelude (cpp 16162–16166), all deps available: the rule's first unported
        // dependency is `getCorrectedNominalIndividualNode`.
        let con_des: ConDescId = calc_alg_context
            .process_context()
            .con_proc_desc(*con_pro_des)
            .get_concept_descriptor();
        let concept: ConceptId = calc_alg_context
            .process_context()
            .con_desc(con_des)
            .get_concept();
        let indi = calc_alg_context
            .ontology_arenas()
            .concept(concept)
            .get_nominal_individual();
        let dep_track_point: TrackPointId = calc_alg_context
            .process_context()
            .con_proc_desc(*con_pro_des)
            .get_dependency_track_point();
        if indi.is_none() {
            // A CCNOMINAL without its ontology individual violates the typed
            // bridge contract. Unknown is safer than fabricating a singleton.
            calc_alg_context.raise_stop(false);
            return;
        }
        let nominal_id = -calc_alg_context
            .ontology_arenas()
            .individual(indi)
            .get_individual_id();
        // Follow a prior forced merge of the currently processed node. The
        // nominal target helper already performs the same correction by id.
        let mut current = calc_alg_context.get_up_to_date_individual(*process_indi);
        while current.is_some()
            && calc_alg_context
                .process_context()
                .node(current)
                .has_merged_into_individual_node_id()
        {
            let merged_id = calc_alg_context
                .process_context()
                .node(current)
                .merged_into_individual_node_id();
            current = calc_alg_context.get_up_to_date_individual_by_id(merged_id);
        }
        if current.is_none() {
            calc_alg_context.raise_stop(false);
            return;
        }
        *process_indi = current;

        // Materializing a delayed named individual installs its positive
        // singleton `{a}` at `nominal_tag`, which immediately clashes with
        // `current`'s `¬{a}` in `ht_main_labels_clash_at_tag` below and returns
        // without adding a distinct edge. Keep the delayed target unmaterialized
        // until a positive reference or role link touches it.
        if negate {
            let existing = calc_alg_context.get_up_to_date_individual_by_id(nominal_id);
            if existing.is_some()
                && existing != current
                && calc_alg_context
                    .process_context()
                    .node(existing)
                    .nominal_individual()
                    == indi
                && !calc_alg_context
                    .process_context()
                    .node(existing)
                    .has_merged_into_individual_node_id()
                && calc_alg_context
                    .process_context()
                    .node(existing)
                    .has_partial_processing_restriction_flags(
                        IndividualProcessNode::PRF_SYNCHRONIZEDBACKENPROCESSINGDELAYING,
                    )
            {
                return;
            }
        }

        // Konclude materialises a nominal target on demand through
        // `getUpToDateIndividual`; its representative-cache jobs queue only
        // selected roots and let NOMINAL references load further named nodes
        // lazily. Rust's conservative authoritative task initializes the
        // complete ABox, but ordinary classification probes can still reach a
        // named node through this generic lazy path.
        let raw_nominal = self.get_up_to_date_individual_by_id(nominal_id, calc_alg_context);
        if raw_nominal.is_none() {
            calc_alg_context.raise_stop(false);
            return;
        }
        if calc_alg_context
            .process_context()
            .node(raw_nominal)
            .nominal_individual()
            != indi
        {
            if super::bridge_progress_enabled() {
                eprintln!(
                    "BRIDGE-NOMINAL-COLLISION: slot {nominal_id} holds {:?}, expected {:?}",
                    calc_alg_context
                        .process_context()
                        .node(raw_nominal)
                        .nominal_individual(),
                    indi
                );
            }
            calc_alg_context.raise_stop(false);
            return;
        }
        let nominal_node = self.get_corrected_nominal_individual_node(nominal_id, calc_alg_context);
        if nominal_node.is_none() {
            calc_alg_context.raise_stop(false);
            return;
        }

        let raise_nominal_clash =
            |this: &mut Self, current: &mut NodeId, ctx: &mut CalculationAlgorithmContextBase| {
                let clash = this.create_clashed_concept_descriptor(
                    Id::NONE,
                    current,
                    con_des,
                    dep_track_point,
                    ctx,
                );
                ctx.raise_clash(clash);
            };

        if !negate {
            if current == nominal_node {
                return;
            }
            // Konclude adds the corrected target's nominal descriptor only when
            // that named individual has itself already been merged. It carries
            // the dependency for the correction into both the NOMINAL
            // dependency and a possible merge clash.
            let (nominal_con_des, nominal_con_dep_track_point) = {
                let pc = calc_alg_context.process_context();
                let corrected_nominal_id = pc.node(nominal_node).individual_node_id();
                if nominal_id == corrected_nominal_id {
                    (ConDescId::NONE, TrackPointId::NONE)
                } else {
                    let nominal_concept = calc_alg_context
                        .ontology_arenas()
                        .individual(indi)
                        .get_individual_nominal_concept();
                    let nominal_set = pc.node(nominal_node).use_reapply_con_label_set;
                    let mut nominal_con_des = ConDescId::NONE;
                    let mut nominal_con_dep_track_point = TrackPointId::NONE;
                    if nominal_concept.is_some() && nominal_set.is_some() {
                        let nominal_tag = calc_alg_context
                            .ontology_arenas()
                            .concept(nominal_concept)
                            .get_concept_tag();
                        pc.label_set(nominal_set)
                            .get_concept_descriptor_by_tag_in_context(
                                pc,
                                nominal_tag,
                                &mut nominal_con_des,
                                &mut nominal_con_dep_track_point,
                            );
                    }
                    (nominal_con_des, nominal_con_dep_track_point)
                }
            };
            let mut clash_descriptors = ClashDescId::NONE;
            if !self.ht_individuals_mergeable_with_clashes(
                current,
                nominal_node,
                &mut clash_descriptors,
                calc_alg_context,
            ) {
                if calc_alg_context.has_pending_signal() {
                    return;
                }
                clash_descriptors = self.create_clashed_concept_descriptor(
                    clash_descriptors,
                    &mut current,
                    con_des,
                    dep_track_point,
                    calc_alg_context,
                );
                if nominal_con_des.is_some() {
                    let mut nominal_node_for_clash = nominal_node;
                    clash_descriptors = self.create_clashed_concept_descriptor(
                        clash_descriptors,
                        &mut nominal_node_for_clash,
                        nominal_con_des,
                        nominal_con_dep_track_point,
                        calc_alg_context,
                    );
                }
                calc_alg_context.raise_clash(clash_descriptors);
                return;
            }
            let mut merge_dep_track_point = TrackPointId::NONE;
            self.create_nominal_dependency(
                &mut merge_dep_track_point,
                &mut current,
                con_des,
                dep_track_point,
                nominal_con_dep_track_point,
                calc_alg_context,
            );
            self.propagate_individual_node_nominal_connection_status_to_ancestors(
                current,
                nominal_node,
                calc_alg_context,
            );
            // The named nominal is the canonical merge target. This preserves
            // its fixed process id and all explicit inequality edges.
            self.merge_individual_node_into(
                nominal_node,
                current,
                merge_dep_track_point,
                calc_alg_context,
            );
            if calc_alg_context.has_pending_signal() {
                return;
            }
            *process_indi = nominal_node;
            self.add_individual_to_processing_queue(nominal_node, calc_alg_context);
            return;
        }

        // ¬{a}: identity is an immediate clash; otherwise install a symmetric
        // distinct edge. A pre-existing distinct edge or permanent label clash
        // already witnesses that the two nodes cannot be merged.
        if current == nominal_node {
            raise_nominal_clash(self, &mut current, calc_alg_context);
            return;
        }
        // The processed negative nominal gives a likely opposing tag. Probe
        // both current main maps before the unchanged full mergeability scan.
        // A direct hit changes lookup cost only: the old scan necessarily
        // returned unmergeable and skipped this same distinct-edge insertion.
        let nominal_tag = calc_alg_context
            .ontology_arenas()
            .concept(concept)
            .get_concept_tag();
        if self.ht_main_labels_clash_at_tag(current, nominal_node, nominal_tag, calc_alg_context)
            || !self.ht_individuals_mergeable(current, nominal_node, calc_alg_context)
        {
            return;
        }
        let nominal_dep_track_point = calc_alg_context
            .process_context()
            .node(nominal_node)
            .dependency_track_point();
        let mut distinct_dep_track_point = TrackPointId::NONE;
        self.create_nominal_dependency(
            &mut distinct_dep_track_point,
            &mut current,
            con_des,
            dep_track_point,
            nominal_dep_track_point,
            calc_alg_context,
        );
        self.ht_make_individuals_distinct(
            &[current, nominal_node],
            distinct_dep_track_point,
            calc_alg_context,
        );
    }
}

/// Test mode for the single-pair clash explanation of
/// `ht_label_concept_clash_set_with_descriptors`. With
/// `KM_CLASH_SET_COMPARE=<file>` each process appends one line
/// `clash-set-compare pid=<pid> clashes=<n> differ=<m>` at exit, where
/// `clashes` counts calls that found a clash and `differ` those where the
/// pre-engine10 explanation (every opposite pair on the direct-lookup branch,
/// the first pair on the sorted walk) is not exactly the chosen pair. Both
/// versions return the same boolean in every call.
pub(crate) mod clash_set_compare {
    use super::{ConDescId, TrackPointId};
    use std::sync::atomic::{AtomicU64, Ordering};
    use std::sync::OnceLock;

    static CLASHES: AtomicU64 = AtomicU64::new(0);
    static DIFFER: AtomicU64 = AtomicU64::new(0);
    static ENABLED: OnceLock<bool> = OnceLock::new();

    extern "C" fn dump() {
        if let Some(path) = super::super::clash_set_compare_path() {
            use std::io::Write;
            if let Ok(mut file) = std::fs::OpenOptions::new().create(true).append(true).open(path) {
                let _ = writeln!(
                    file,
                    "clash-set-compare pid={} clashes={} differ={}",
                    std::process::id(),
                    CLASHES.load(Ordering::Relaxed),
                    DIFFER.load(Ordering::Relaxed)
                );
            }
        }
    }

    pub(crate) fn enabled() -> bool {
        *ENABLED.get_or_init(|| {
            let enabled = super::super::clash_set_compare_path().is_some();
            if enabled {
                // SAFETY: `dump` is a plain `extern "C" fn` without arguments.
                unsafe {
                    libc::atexit(dump);
                }
            }
            enabled
        })
    }

    pub(crate) fn record(
        chosen: Option<(ConDescId, TrackPointId, ConDescId, TrackPointId)>,
        old: &[(ConDescId, TrackPointId, ConDescId, TrackPointId)],
    ) {
        assert_eq!(chosen.is_some(), !old.is_empty(), "clash verdicts differ");
        if let Some(chosen) = chosen {
            CLASHES.fetch_add(1, Ordering::Relaxed);
            if old.len() != 1 || old[0] != chosen {
                DIFFER.fetch_add(1, Ordering::Relaxed);
            }
        }
    }
}

#[cfg(test)]
mod branch_memory_tests {
    use super::{branch_memory_over_budget, BranchMemoryWatch};

    const MIB: u64 = 1 << 20;

    #[test]
    fn a_single_search_stops_on_its_own_growth() {
        let decide = |grown| branch_memory_over_budget(5_000 * MIB, grown, 1_000 * MIB, Some(64_000 * MIB), false);
        assert_eq!(decide(500 * MIB), None);
        // 950 MiB grow past 1,000 before the next reading.
        assert_eq!(decide(950 * MIB), Some(950 * MIB));
    }

    #[test]
    fn several_searches_stop_only_near_the_limit_of_the_process() {
        let decide = |resident| branch_memory_over_budget(resident, 3_000 * MIB, 1_000 * MIB, Some(10_000 * MIB), true);
        assert_eq!(decide(6_000 * MIB), None);
        assert_eq!(decide(7_000 * MIB), Some(7_000 * MIB));
    }

    #[test]
    fn a_reading_is_due_after_a_tenth_more() {
        let mut watch = BranchMemoryWatch { depth: 1, resident_bytes: u64::MAX, earlier_bytes: 0, next_reading: 0 };
        assert_eq!(watch.over_budget(1_000, u64::MAX), None);
        assert_eq!(watch.next_reading, 1_100);
        assert_eq!(watch.over_budget(1_099, 0), None);
        assert_eq!(watch.next_reading, 1_100);
        assert_eq!(watch.over_budget(1_100, u64::MAX), None);
        assert_eq!(watch.next_reading, 1_210);
    }
}
