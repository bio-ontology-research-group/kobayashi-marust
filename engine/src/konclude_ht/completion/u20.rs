//! `completion::u20` — port unit #20 of the completion task-handle algorithm
//! (family: Blocking (pairwise / label-optimized / dynamic); 24 methods,
//! cpp ranges 19326–27675).
//!
//! Source (READ-ONLY): Konclude
//! `Source/Reasoner/Kernel/Algorithm/CCalculationTableauCompletionTaskHandleAlgorithm.cpp`.
//! Ported methods (in cpp order):
//!   - `getAnywhereBlockingIndividualNodeLinkedCanidateHashed`           [19326]
//!   - `getAnywhereBlockingIndividualNodeCanidateHashed`                 [19467]
//!   - `getBlockingIndividualNodeCandidateIterator`                      [19571]
//!   - `propagateIndirectSuccessorBlocking`                              [19690]
//!   - `propagateAddingBlockedProcessingRestrictionToSuccessors`        [19789]
//!   - `reactivateIndirectBlockedSuccessors`                             [19851]
//!   - `reactivateBlockedIndividuals`                                    [19871]
//!   - `isIndividualNodeProcessingBlocked`                               [19997]
//!   - `isIndividualNodeExpansionBlocked`                               [20042]
//!   - `needsIndividualNodeExpansionBlockingTest`                        [20049]
//!   - `propagateIndirectSuccessorSaturationBlocked`                     [21861]
//!   - `tryEstablishExpansionBlockingWithBackendCacheSynchronisation`    [22587]
//!   - `testIndividualNodeBackendCacheExpansionBlockingCriticalCardinality` [23196]
//!   - `testIndividualNodeBackendCacheNeighbourExpansionBlockingCritical`   [26037]
//!   - `testIndividualNodeConceptBackendCacheNeighbourExpansionBlockingCritical` [26177]
//!   - `addBlockingCoreConcept`                                          [26871]
//!   - `addIndividualToBlockingUpdateReviewProcessingQueue`             [27643]
//!   - `getAppliedANDRuleCount`                                         [27650]
//!   - `getAppliedORRuleCount`                                          [27654]
//!   - `getAppliedSOMERuleCount`                                        [27658]
//!   - `getAppliedATLEASTRuleCount`                                     [27662]
//!   - `getAppliedALLRuleCount`                                         [27666]
//!   - `getAppliedATMOSTRuleCount`                                      [27670]
//!   - `getAppliedTotalRuleCount`                                       [27674]
//!
//! KONCLUDE-PORT-NOTE[ownership]: pointers become arena ids
//! (`CIndividualProcessNode*` → `NodeId`, `CConceptDescriptor*` → `ConDescId`,
//! `CConceptProcessDescriptor*` → `ConProcDescId`, `CIndividualLinkEdge*` →
//! `EdgeId`); the `calcAlgContext` pointer becomes a threaded
//! `&mut CalculationAlgorithmContextBase`. Per the W3.5 accessor convention a C++
//! `indi->getX()` resolves to `calc_alg_context.process_context().node(id).get_x()`
//! (read) / `…process_context_mut().node_mut(id).set_x(v)` (mutate); the static
//! `concept->...` resolves through `calc_alg_context.ontology_arenas().concept(id)`;
//! the databox is reached via `calc_alg_context.processing_data_box_mut()`.
//!
//! KONCLUDE-PORT-NOTE[api]: the anywhere-blocking + backend-cache machinery is
//! built on per-node SATELLITE / backend-cache types that are not yet ported —
//! `CIndividualNodeBlockingTestData` (`IndiBlockDataId`),
//! `CBlockingAlternativeData**` (opaque handle),
//! `CBlockingIndividualNodeLinkedCandidateHash` / `…CandidateData` / `…Linker`,
//! `CReapplyConceptLabelSet` (core-concept / adding-sorted descriptor chains),
//! `CReapplyRoleSuccessorHash`, `CIndividualNodeRepresentativeMemoryBackendCacheSynchronisationData`
//! and `CBackendRepresentativeMemoryCacheIndividualAssociationData` (+ their label /
//! cardinality cache entries), and `mBackendCacheHandler`. Each method on one of
//! these types is reproduced as a `// W6-DEFER[api]` stub returning the
//! null/empty value (`Id::NONE` / `INVALID` / `false` / empty `Vec`), so the
//! branch + loop structure and order of operations are preserved EXACTLY without
//! fabricating the absent behaviour. The node-flag operations, the databox / node
//! arena getters, the concept-arena reads, and the cross-unit `self.x(...)`
//! sibling completion calls are reproduced verbatim. No logic is dropped — only
//! the unported satellite-method dereferences are stubbed.
//!
//! Cross-unit sibling completion methods land in later units and are invoked as
//! `self.x(...)` per the port convention (`clear_blocking_cache`,
//! `continue_individual_node_block`, `signature_cached_individual_node_block`,
//! `is_individual_node_valid_blocker` (u18), `is_individual_node_blocking`,
//! `is_individual_node_concept_label_set_modified`, `get_up_to_date_individual`,
//! `get_up_to_date_individual_by_id`, `get_localized_individual`,
//! `get_ancestor_individual`, `get_successor_individual`,
//! `propagate_adding_blocked_processing_restriction_to_successors`,
//! `propagate_clearing_processing_restriction_to_successors` (u03),
//! `eliminiate_blocked_individuals` (u18), `add_individual_to_processing_queue`
//! (u04), `is_saturation_cached_processing_blocked`,
//! `is_individual_node_completion_graph_cached`,
//! `is_satisfiable_cached_processing_blocked`,
//! `is_signature_blocked_processing_blocked`,
//! `detect_individual_node_blocked_status`,
//! `test_individual_node_backend_cache_concepts_synchronization`,
//! `test_individual_node_backend_cache_new_mergings`,
//! `get_localized_individual_backend_cache_snychronisation_data`,
//! `get_backend_cache_role_representative_neighbour_count`,
//! `has_nondeterministic_dependency`).

#![allow(dead_code, unused_variables, unused_mut, unused_assignments)]

use super::super::model::op::{
    CCALL, CCAND, CCAQAND, CCAQSOME, CCATLEAST, CCATMOST, CCBRANCHAQAND, CCEQ, CCFS_ALL_AQALL_TYPE,
    CCFS_SOME_TYPE, CCF_ATLEAST, CCF_ATMOST, CCF_SELF, CCF_VALUE, CCIMPLAQAND, CCOR, CCSOME,
};
use super::super::model::substrate::{Cint64, Id, NegLink, INVALID};
use super::super::model::{ConceptId, ConceptProcessDataId, RoleId};
use super::super::process::blocking_hash::{
    BlockingIndividualNodeCandidateData, BlockingIndividualNodeCandidateHash,
    BlockingIndividualNodeCandidateIterator, BlockingIndividualNodeLinkedCandidateHash,
};
use super::super::process::node::IndividualProcessNode;
use super::super::process::reapply_sat::{BlockingAltDataId, IndividualNodeBlockingTestData};
use super::super::process::satellites::CoreConceptDescriptorId;
use super::super::process::stubs::{BackendSyncDataId, IndiBlockDataId};
use super::super::process::{ConDescId, ConProcDescId, EdgeId, LabelSetId, NodeId};

use super::context::CalculationAlgorithmContextBase;

type BlockingAlternativeDataHandle = BlockingAltDataId;

/// Stack value returned by `getBlockingIndividualNodeCandidateIterator`.
type BlockingIndividualNodeCandidateIteratorHandle = BlockingIndividualNodeCandidateIterator;

impl super::algorithm::CompletionTaskHandleAlgorithm {
    /// Port of `CCalculationTableauCompletionTaskHandleAlgorithm::getAnywhereBlockingIndividualNodeLinkedCanidateHashed`.
    ///
    /// KONCLUDE-PORT-NOTE[api]: the localized `CIndividualNodeBlockingTestData`
    /// setup/clear and `CReapplyConceptLabelSet::getCoreConceptDescriptorLinker`
    /// are live. The `CBlockingIndividualNodeLinkedCandidateHash` minimum-candidate
    /// search remains deferred; if a core linker exists and no linked candidate
    /// data is available, the method records the same block-data cursors Konclude
    /// would after an empty search and the candidate loop stays empty.
    pub fn get_anywhere_blocking_individual_node_linked_canidate_hashed(
        &mut self,
        blocking_test_indi: NodeId,
        mut block_alt_data: BlockingAlternativeDataHandle,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> NodeId {
        self.clear_blocking_cache(calc_alg_context);
        // W3-DEFER[memory-pool]: taskMemMan = calcAlgContext->getUsedProcessTaskMemoryAllocationManager();
        let mut blocker_node: NodeId = Id::NONE;
        let block_data: IndiBlockDataId = calc_alg_context
            .process_context()
            .node(blocking_test_indi)
            .individual_block_data(false);
        let mut loc_block_data: IndiBlockDataId = calc_alg_context
            .process_context()
            .node(blocking_test_indi)
            .individual_block_data(true);
        if loc_block_data == Id::NONE {
            // locBlockData = CObjectAllocator<CIndividualNodeBlockingTestData>::allocateAndConstruct(taskMemMan);
            // locBlockData->initBlockData(blockData); blockingTestIndi->setIndividualBlockData(locBlockData);
            let pc = calc_alg_context.process_context_mut();
            let new_block_data = pc.alloc_blocking_test_data(IndividualNodeBlockingTestData::new());
            if !block_data.is_none() {
                let taken = std::mem::replace(
                    pc.blocking_test_data_mut(block_data),
                    IndividualNodeBlockingTestData::new(),
                );
                pc.blocking_test_data_mut(new_block_data)
                    .init_block_data(Some(&taken));
                *pc.blocking_test_data_mut(block_data) = taken;
            } else {
                pc.blocking_test_data_mut(new_block_data)
                    .init_block_data(None);
            }
            pc.node_mut(blocking_test_indi)
                .set_individual_block_data(new_block_data);
            loc_block_data = new_block_data;
        }

        let mut continue_blocking_indi_node: NodeId = Id::NONE;
        if self.continue_individual_node_block(
            blocking_test_indi,
            loc_block_data,
            &mut continue_blocking_indi_node,
            &mut block_alt_data,
            calc_alg_context,
        ) {
            blocker_node = continue_blocking_indi_node;
        } else {
            let mut last_continue_tested_blocking_indi_node_id: Cint64 = -1;
            let previous_blocking_node = calc_alg_context
                .process_context()
                .blocking_test_data(loc_block_data)
                .get_blocking_individual_node();
            // The former blocker is left out of the loops below as "already
            // tested by the continue test". That holds only if the continue
            // test evaluated the predicate on it.
            let former_tested = self.block_continue_predicate_ran
                || !super::block_search_fix(super::BLOCK_FIX_FORMER_BLOCKER);
            if previous_blocking_node.is_some() && former_tested {
                let up_prev =
                    self.get_up_to_date_individual(previous_blocking_node, calc_alg_context);
                if up_prev.is_some()
                    && calc_alg_context
                        .process_context()
                        .node(up_prev)
                        .is_blockable_individual()
                {
                    last_continue_tested_blocking_indi_node_id = calc_alg_context
                        .process_context()
                        .node(up_prev)
                        .individual_node_id();
                }
            }
            calc_alg_context
                .process_context_mut()
                .blocking_test_data_mut(loc_block_data)
                .clear_blocking_individual_node();
            if self.signature_cached_individual_node_block(
                blocking_test_indi,
                loc_block_data,
                &mut continue_blocking_indi_node,
                &mut block_alt_data,
                calc_alg_context,
            ) {
                blocker_node = continue_blocking_indi_node;
            } else {

                let blocking_cand_hash =
                    calc_alg_context.blocking_individual_node_linked_candidate_hash(false);
                // conSet = blockingTestIndi->getReapplyConceptLabelSet(false)
                let con_set: LabelSetId = calc_alg_context
                    .process_context()
                    .node(blocking_test_indi)
                    .use_reapply_con_label_set;
                let core_con_des_linker = if con_set.is_some() {
                    calc_alg_context
                        .process_context()
                        .label_set(con_set)
                        .get_core_concept_descriptor_linker()
                } else {
                    CoreConceptDescriptorId::NONE
                };
                let blocking_test_indi_id = calc_alg_context
                    .process_context()
                    .node(blocking_test_indi)
                    .individual_node_id();

                if core_con_des_linker.is_none() {
                    blocker_node = self.get_anywhere_blocking_individual_node_canidate_hashed(
                        blocking_test_indi,
                        block_alt_data,
                        calc_alg_context,
                    );
                } else {
                    let mut min_blocking_ind_node_cand_data = Id::NONE;
                    let mut min_blocking_ind_node_cand_data_count: Cint64 = 0;
                    let mut min_blocking_con_des = ConDescId::NONE;
                    let mut last_min_blocking_ind_node_cand_data = Id::NONE;

                    let last_added_core_con_des = calc_alg_context
                        .process_context()
                        .blocking_test_data(loc_block_data)
                        .get_last_added_core_concept_descriptor();
                    let mut last_con_des = calc_alg_context
                        .process_context()
                        .blocking_test_data(loc_block_data)
                        .get_last_core_blocking_candidate_concept_descriptor();
                    let last_node_diff = calc_alg_context
                        .process_context()
                        .blocking_test_data(loc_block_data)
                        .get_last_core_blocking_candidate_concept_node_difference();
                    if last_added_core_con_des != core_con_des_linker {
                        last_con_des = ConDescId::NONE;
                    }

                    if blocking_cand_hash.is_some() && last_con_des.is_some() {
                        let blocking_cand_data =
                            BlockingIndividualNodeLinkedCandidateHash::get_blocking_individual_candidate_data_for_concept_descriptor(
                                calc_alg_context.process_context_mut(),
                                blocking_cand_hash,
                                last_con_des,
                                false,
                            );
                        if blocking_cand_data.is_some() {
                            let blocking_ind_node_cand_data_count = calc_alg_context
                                .process_context()
                                .blocking_indi_node_linked_cand_data(blocking_cand_data)
                                .get_candidate_count();
                            if blocking_ind_node_cand_data_count <= last_node_diff {
                                min_blocking_ind_node_cand_data = blocking_cand_data;
                                min_blocking_ind_node_cand_data_count =
                                    blocking_ind_node_cand_data_count;
                            }
                        }
                    }

                    if blocking_cand_hash.is_some() && min_blocking_ind_node_cand_data.is_none() {
                        let mut core_con_des_linker_it = core_con_des_linker;
                        while core_con_des_linker_it.is_some() {
                            let con_des = calc_alg_context
                                .process_context()
                                .core_con_desc(core_con_des_linker_it)
                                .get_concept_desciptor();
                            let blocking_cand_data =
                                BlockingIndividualNodeLinkedCandidateHash::get_blocking_individual_candidate_data_for_concept_descriptor(
                                    calc_alg_context.process_context_mut(),
                                    blocking_cand_hash,
                                    con_des,
                                    false,
                                );
                            if blocking_cand_data.is_some() {
                                let blocking_ind_node_cand_data_count = calc_alg_context
                                    .process_context()
                                    .blocking_indi_node_linked_cand_data(blocking_cand_data)
                                    .get_candidate_count();
                                if min_blocking_ind_node_cand_data.is_none()
                                    || blocking_ind_node_cand_data_count
                                        < min_blocking_ind_node_cand_data_count
                                {
                                    last_min_blocking_ind_node_cand_data =
                                        min_blocking_ind_node_cand_data;
                                    min_blocking_ind_node_cand_data_count =
                                        blocking_ind_node_cand_data_count;
                                    min_blocking_ind_node_cand_data = blocking_cand_data;
                                    min_blocking_con_des = con_des;
                                } else if last_min_blocking_ind_node_cand_data.is_none() {
                                    last_min_blocking_ind_node_cand_data = blocking_cand_data;
                                }
                            }
                            core_con_des_linker_it = calc_alg_context
                                .process_context()
                                .core_con_desc(core_con_des_linker_it)
                                .get_next();
                        }
                    }

                    calc_alg_context
                        .process_context_mut()
                        .blocking_test_data_mut(loc_block_data)
                        .set_last_added_core_concept_descriptor(core_con_des_linker)
                        .set_last_core_blocking_candidate_concept_descriptor(min_blocking_con_des)
                        .set_last_core_blocking_candidate_concept_node_difference(0);
                    if last_min_blocking_ind_node_cand_data.is_some() {
                        let diff_count = calc_alg_context
                            .process_context()
                            .blocking_indi_node_linked_cand_data(
                                last_min_blocking_ind_node_cand_data,
                            )
                            .get_candidate_count();
                        calc_alg_context
                            .process_context_mut()
                            .blocking_test_data_mut(loc_block_data)
                            .set_last_core_blocking_candidate_concept_node_difference(diff_count);
                    }

                    let blocking_cand_data = min_blocking_ind_node_cand_data;
                    let (mut blocking_ind_node_linker, cand_count, raw_last_blocker) =
                        if blocking_cand_data.is_some() {
                            let d = calc_alg_context
                                .process_context()
                                .blocking_indi_node_linked_cand_data(blocking_cand_data);
                            (
                                d.get_blocking_candidates_individual_node_linker(),
                                d.get_candidate_count(),
                                d.last_blocker,
                            )
                        } else {
                            (Id::NONE, 0, Id::NONE)
                        };
                    // Search-order hint for large candidate lists (>= 64): try
                    // the most recent successful blocker for this core concept
                    // first (the linker list is prepended newest-first, putting
                    // the already-expanded blocker at the tail behind O(n)
                    // unexpanded siblings). Preserves exact base candidate order
                    // and avoids COW undo-log writes on small candidate lists.
                    let use_last_blocker_hint = cand_count >= 64;
                    let hinted_blocker = if use_last_blocker_hint
                        && raw_last_blocker.is_some()
                        && raw_last_blocker.index()
                            < calc_alg_context.process_context().node_count()
                    {
                        raw_last_blocker
                    } else {
                        Id::NONE
                    };
                    if hinted_blocker.is_some() && blocker_node.is_none() {
                        let cand_id = calc_alg_context
                            .process_context()
                            .node(hinted_blocker)
                            .individual_node_id();
                        if cand_id != last_continue_tested_blocking_indi_node_id
                            && cand_id != blocking_test_indi_id
                        {
                            let up_cand = self.get_up_to_date_individual(
                                hinted_blocker,
                                calc_alg_context,
                            );
                            if up_cand.is_some()
                                && self.is_individual_node_valid_blocker(
                                    up_cand,
                                    calc_alg_context,
                                )
                            {
                                let mut invalid_descendant = false;
                                if calc_alg_context
                                    .process_context()
                                    .node(up_cand)
                                    .individual_ancestor_depth()
                                    >= calc_alg_context
                                        .process_context()
                                        .node(blocking_test_indi)
                                        .individual_ancestor_depth()
                                {
                                    let mut anc_prev_indi_node = up_cand;
                                    while !anc_prev_indi_node.is_none()
                                        && calc_alg_context
                                            .process_context()
                                            .node(anc_prev_indi_node)
                                            .individual_ancestor_depth()
                                            >= calc_alg_context
                                                .process_context()
                                                .node(blocking_test_indi)
                                                .individual_ancestor_depth()
                                        && !invalid_descendant
                                    {
                                        if calc_alg_context
                                            .process_context()
                                            .node(anc_prev_indi_node)
                                            .individual_node_id()
                                            == blocking_test_indi_id
                                        {
                                            invalid_descendant = true;
                                        }
                                        anc_prev_indi_node = self.get_ancestor_individual(
                                            &mut anc_prev_indi_node,
                                            calc_alg_context,
                                        );
                                    }
                                }
                                if !invalid_descendant
                                    && self.is_individual_node_blocking(
                                        blocking_test_indi,
                                        up_cand,
                                        loc_block_data,
                                        false,
                                        &mut block_alt_data,
                                        calc_alg_context,
                                    )
                                {
                                    blocker_node = up_cand;
                                }
                            }
                        }
                    }
                    while blocking_ind_node_linker.is_some() && blocker_node.is_none() {
                        let blocker_cand_indi_node = calc_alg_context
                            .process_context()
                            .blocking_indi_node_linker(blocking_ind_node_linker)
                            .get_candidate_individual_node();
                        if blocker_cand_indi_node.is_none() {
                            calc_alg_context.raise_stop(false);
                            return Id::NONE;
                        }
                        if blocker_node != Id::NONE {
                            break;
                        }
                        let blocker_cand_indi_node_id = calc_alg_context
                            .process_context()
                            .node(blocker_cand_indi_node)
                            .individual_node_id();
                        if blocker_cand_indi_node_id != last_continue_tested_blocking_indi_node_id
                            && blocker_cand_indi_node_id != blocking_test_indi_id
                        {
                            // W6-DEFER[macro]: STATINC(ANYWHERECORECONCEPTBLOCKINGCANDIDATEHASHSEARCHINDINODECOUNT)
                            let up_blocker_cand_indi_node = self.get_up_to_date_individual(
                                blocker_cand_indi_node,
                                calc_alg_context,
                            );
                            if up_blocker_cand_indi_node.is_none() {
                                calc_alg_context.raise_stop(false);
                                return Id::NONE;
                            }

                            if self.is_individual_node_valid_blocker(
                                up_blocker_cand_indi_node,
                                calc_alg_context,
                            ) {
                                let mut invalid_descendant = false;
                                if calc_alg_context
                                    .process_context()
                                    .node(up_blocker_cand_indi_node)
                                    .individual_ancestor_depth()
                                    >= calc_alg_context
                                        .process_context()
                                        .node(blocking_test_indi)
                                        .individual_ancestor_depth()
                                {
                                    // make sure the candidate is not a descendant
                                    let mut anc_prev_indi_node = up_blocker_cand_indi_node;
                                    while !anc_prev_indi_node.is_none()
                                        && calc_alg_context
                                            .process_context()
                                            .node(anc_prev_indi_node)
                                            .individual_ancestor_depth()
                                            >= calc_alg_context
                                                .process_context()
                                                .node(blocking_test_indi)
                                                .individual_ancestor_depth()
                                        && !invalid_descendant
                                    {
                                        if calc_alg_context
                                            .process_context()
                                            .node(anc_prev_indi_node)
                                            .individual_node_id()
                                            == calc_alg_context
                                                .process_context()
                                                .node(blocking_test_indi)
                                                .individual_node_id()
                                        {
                                            invalid_descendant = true;
                                        }
                                        anc_prev_indi_node = self.get_ancestor_individual(
                                            &mut anc_prev_indi_node,
                                            calc_alg_context,
                                        );
                                    }
                                }

                                if !invalid_descendant {
                                    if self.is_individual_node_blocking(
                                        blocking_test_indi,
                                        up_blocker_cand_indi_node,
                                        loc_block_data,
                                        false,
                                        &mut block_alt_data,
                                        calc_alg_context,
                                    ) {
                                        blocker_node = up_blocker_cand_indi_node;
                                    }
                                }
                            }
                        }
                        blocking_ind_node_linker = calc_alg_context
                            .process_context()
                            .blocking_indi_node_linker(blocking_ind_node_linker)
                            .get_next();
                    }
                    if use_last_blocker_hint
                        && blocker_node.is_some()
                        && blocking_cand_data.is_some()
                        && blocker_node != hinted_blocker
                    {
                        calc_alg_context
                            .process_context_mut()
                            .blocking_indi_node_linked_cand_data_mut(blocking_cand_data)
                            .last_blocker = blocker_node;
                    }
                }
            }
        }

        calc_alg_context
            .process_context_mut()
            .blocking_test_data_mut(loc_block_data)
            .set_blocking_individual_node(blocker_node);
        super::block_search_stat(7, 1);
        let used_core_lists = calc_alg_context
            .process_context()
            .blocking_test_data(loc_block_data)
            .get_last_added_core_concept_descriptor()
            .is_some();
        if blocker_node.is_none() && used_core_lists && super::block_search_verify_enabled() {
            let _ = self.verify_block_search_miss(blocking_test_indi, loc_block_data, true, calc_alg_context);
        }

        blocker_node
    }

    /// Port of `CCalculationTableauCompletionTaskHandleAlgorithm::getAnywhereBlockingIndividualNodeCanidateHashed`.
    ///
    /// KONCLUDE-PORT-NOTE[api]: the localized `CIndividualNodeBlockingTestData`
    /// and `CNodeSwitchHistory` tag/min-bound bookkeeping are live. The
    /// candidate-traversal branches are reproduced over the typed candidate
    /// iterator or the descending-id scan; remaining deferrals inside the
    /// downstream blocker predicates stay at their own call sites.
    pub fn get_anywhere_blocking_individual_node_canidate_hashed(
        &mut self,
        blocking_test_indi: NodeId,
        mut block_alt_data: BlockingAlternativeDataHandle,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> NodeId {
        self.clear_blocking_cache(calc_alg_context);
        // W3-DEFER[memory-pool]: taskMemMan = calcAlgContext->getUsedProcessTaskMemoryAllocationManager();
        let mut blocker_node: NodeId = Id::NONE;
        // nodeSwitchHistory = calcAlgContext->getUsedProcessingDataBox()->getNodeSwitchHistory(false);
        let node_switch_history = calc_alg_context
            .processing_data_box_mut()
            .node_switch_history(false);
        let block_data: IndiBlockDataId = calc_alg_context
            .process_context()
            .node(blocking_test_indi)
            .individual_block_data(false);
        let mut loc_block_data: IndiBlockDataId = calc_alg_context
            .process_context()
            .node(blocking_test_indi)
            .individual_block_data(true);
        if loc_block_data == Id::NONE {
            // locBlockData = CObjectAllocator<CIndividualNodeBlockingTestData>::allocateAndConstruct(taskMemMan);
            // locBlockData->initBlockData(blockData); blockingTestIndi->setIndividualBlockData(locBlockData);
            let pc = calc_alg_context.process_context_mut();
            let new_block_data = pc.alloc_blocking_test_data(IndividualNodeBlockingTestData::new());
            if !block_data.is_none() {
                let taken = std::mem::replace(
                    pc.blocking_test_data_mut(block_data),
                    IndividualNodeBlockingTestData::new(),
                );
                pc.blocking_test_data_mut(new_block_data)
                    .init_block_data(Some(&taken));
                *pc.blocking_test_data_mut(block_data) = taken;
            } else {
                pc.blocking_test_data_mut(new_block_data)
                    .init_block_data(None);
            }
            pc.node_mut(blocking_test_indi)
                .set_individual_block_data(new_block_data);
            loc_block_data = new_block_data;
        }
        // The filter "skip a candidate whose label is unchanged since my last
        // failed search" is exact only for candidates that were REJECTED ON THE
        // LABELS ALONE at that search: such a rejection is a function of
        // L(test) and L(candidate), and it is permanent while L(candidate) is
        // unchanged because L(test) only grows within a branch. A rejection by
        // B2..B6 (they read the predecessor's label and the edge to it), by the
        // propagation-binding test, or a candidate that was skipped as not a
        // valid blocker at that time, says nothing about a later search.
        // Konclude has the same filter and escapes through its task model:
        // each OR alternative re-localizes the node with fresh block data
        // (tags 0), so the first search of every task is unfiltered. KM
        // branches in process, so the filter has to be exact by itself:
        // `search_filter_valid` records that the last failed search rejected
        // every candidate on the labels alone; otherwise the tags are not used.
        let fix_filter = super::block_search_fix(super::BLOCK_FIX_FILTER_VALIDITY);
        let filter_usable = !fix_filter
            || calc_alg_context
                .process_context()
                .blocking_test_data(loc_block_data)
                .search_filter_valid;
        let prev_node_switch_tag = if filter_usable {
            calc_alg_context
                .process_context()
                .blocking_test_data(loc_block_data)
                .get_node_switch_tag()
        } else {
            0
        };
        let prev_node_concept_label_mod_tag = if filter_usable {
            calc_alg_context
                .process_context()
                .blocking_test_data(loc_block_data)
                .get_concept_label_set_modification_tag()
        } else {
            0
        };
        // Stays true only while every candidate of this search is rejected on
        // the labels alone or skipped by the (then valid) filter.
        let mut filter_clean = true;
        let mut searched_candidates = false;
        super::block_search_stat(0, 1);
        if filter_usable && prev_node_concept_label_mod_tag > 0 {
            super::block_search_stat(4, 1);
        }
        let mut min_test_indi_node_id: Cint64 = 0;
        let mut min_test_anc_indi_depth: Cint64 = 0;

        let mut continue_blocking_indi_node: NodeId = Id::NONE;
        if self.continue_individual_node_block(
            blocking_test_indi,
            loc_block_data,
            &mut continue_blocking_indi_node,
            &mut block_alt_data,
            calc_alg_context,
        ) {
            blocker_node = continue_blocking_indi_node;
        } else {
            let mut last_continue_tested_blocking_indi_node_id: Cint64 = -1;
            let previous_blocking_node = calc_alg_context
                .process_context()
                .blocking_test_data(loc_block_data)
                .get_blocking_individual_node();
            let former_tested = self.block_continue_predicate_ran
                || !super::block_search_fix(super::BLOCK_FIX_FORMER_BLOCKER);
            let mut former_is_descendant = false;
            if previous_blocking_node.is_some() && !former_tested {
                // Not tested by the continue test: offer it to the loop below
                // unless it is the node itself or one of its descendants.
                former_is_descendant = self.is_same_or_descendant_of(
                    previous_blocking_node,
                    blocking_test_indi,
                    calc_alg_context,
                );
            }
            if previous_blocking_node.is_some() && (former_tested || former_is_descendant) {
                last_continue_tested_blocking_indi_node_id = calc_alg_context
                    .process_context()
                    .node(previous_blocking_node)
                    .individual_node_id();
            }
            searched_candidates = true;
            if node_switch_history != Id::NONE && prev_node_switch_tag > 0 {
                (min_test_indi_node_id, min_test_anc_indi_depth) = calc_alg_context
                    .node_switch_history_min_bounds(
                        node_switch_history,
                        prev_node_switch_tag,
                        0,
                        0,
                    );
                if super::block_search_fix(super::BLOCK_FIX_SWITCH_BOUND) {
                    min_test_indi_node_id = min_test_indi_node_id.min(
                        calc_alg_context.node_switch_history_min_node_id_inclusive(
                            node_switch_history,
                            prev_node_switch_tag,
                        ),
                    );
                }
            }
            if calc_alg_context
                .process_context()
                .node(blocking_test_indi)
                .individual_initialization_concept()
                != Id::NONE
            {
                let mut indi_node_cand_it = self.get_blocking_individual_node_candidate_iterator(
                    blocking_test_indi,
                    calc_alg_context,
                );
                while blocker_node == Id::NONE && indi_node_cand_it.has_next() {
                    let Some(indi_node) = indi_node_cand_it.next_individual_candidate(true) else {
                        continue;
                    };
                    if indi_node.is_none() {
                        calc_alg_context.raise_stop(false);
                        return Id::NONE;
                    }
                    let mut up_indi_node =
                        self.get_up_to_date_individual(indi_node, calc_alg_context);
                    if up_indi_node.is_none() {
                        calc_alg_context.raise_stop(false);
                        return Id::NONE;
                    }
                    let up_indi_node_id = calc_alg_context
                        .process_context()
                        .node(up_indi_node)
                        .individual_node_id();
                    super::block_search_stat(1, 1);
                    if up_indi_node_id != last_continue_tested_blocking_indi_node_id {
                        if calc_alg_context
                            .process_context()
                            .node(up_indi_node)
                            .has_purged_blocked_processing_restriction_flags()
                            || !calc_alg_context
                                .process_context()
                                .node(up_indi_node)
                                .is_blockable_individual()
                        {
                            // W6-DEFER[macro]: STATINC(ANYWHEREBLOCKINGCANDIDATEHASHUDATEREMOVECOUNT)
                            indi_node_cand_it.remove_last_individual_candidate_in_context(
                                calc_alg_context.process_context_mut(),
                            );
                        } else if !self
                            .is_individual_node_valid_blocker(up_indi_node, calc_alg_context)
                        {
                            // Not a blocker now (blocked itself, cached, ...);
                            // it can become one without a label change.
                            filter_clean = false;
                        } else if self.is_individual_node_concept_label_set_modified(
                            &mut up_indi_node,
                            prev_node_concept_label_mod_tag,
                            calc_alg_context,
                        ) {
                            // W6-DEFER[macro]: STATINC(ANYWHEREBLOCKINGCANDIDATEHASHSEARCHINDINODECOUNT)
                            super::block_search_stat(2, 1);
                            if self.is_individual_node_blocking(
                                blocking_test_indi,
                                up_indi_node,
                                loc_block_data,
                                false,
                                &mut block_alt_data,
                                calc_alg_context,
                            ) {
                                blocker_node = up_indi_node;
                            } else if !self.block_test_label_only_fail {
                                filter_clean = false;
                            }
                        } else {
                            super::block_search_stat(3, 1);
                        }
                    } else {
                        // The former blocker was rejected by the continue test,
                        // which is not a label-only verdict.
                        filter_clean = false;
                    }
                }
            } else {
                let mut prev_indi_id = calc_alg_context
                    .process_context()
                    .node(blocking_test_indi)
                    .individual_node_id()
                    - 1;
                let mut prev_indi_node: NodeId;
                while blocker_node == Id::NONE
                    && prev_indi_id > 0
                    && prev_indi_id >= min_test_indi_node_id
                {
                    super::block_search_stat(1, 1);
                    if prev_indi_id != last_continue_tested_blocking_indi_node_id {
                        prev_indi_node =
                            self.get_up_to_date_individual_by_id(prev_indi_id, calc_alg_context);
                        if prev_indi_node != Id::NONE
                            && !self
                                .is_individual_node_valid_blocker(prev_indi_node, calc_alg_context)
                        {
                            filter_clean = false;
                        } else if prev_indi_node != Id::NONE
                            && self.is_individual_node_concept_label_set_modified(
                                &mut prev_indi_node,
                                prev_node_concept_label_mod_tag,
                                calc_alg_context,
                            )
                        {
                            // W6-DEFER[macro]: STATINC(ANYWHEREBLOCKINGCANDIDATEHASHSEARCHINDINODECOUNT)
                            super::block_search_stat(2, 1);
                            if self.is_individual_node_blocking(
                                blocking_test_indi,
                                prev_indi_node,
                                loc_block_data,
                                false,
                                &mut block_alt_data,
                                calc_alg_context,
                            ) {
                                blocker_node = prev_indi_node;
                            } else if !self.block_test_label_only_fail {
                                filter_clean = false;
                            }
                        }
                    } else {
                        filter_clean = false;
                    }
                    prev_indi_id -= 1;
                }
            }
        }
        calc_alg_context
            .process_context_mut()
            .blocking_test_data_mut(loc_block_data)
            .set_blocking_individual_node(blocker_node);
        if blocker_node == Id::NONE {
            let (current_node_switch_tag, current_label_mod_tag) = {
                let process_tagger = calc_alg_context.process_context().used_process_tagger();
                (
                    process_tagger.get_current_node_switch_tag(),
                    process_tagger.get_current_concept_label_set_modification_tag(),
                )
            };
            let loc_block_data_ref = calc_alg_context
                .process_context_mut()
                .blocking_test_data_mut(loc_block_data);
            loc_block_data_ref.update_node_switch_tag(current_node_switch_tag);
            loc_block_data_ref.update_concept_label_set_modification_tag(current_label_mod_tag);
            if searched_candidates {
                loc_block_data_ref.search_filter_valid = filter_clean;
            }
            if searched_candidates && super::block_search_verify_enabled() {
                let missed = self.verify_block_search_miss(
                    blocking_test_indi,
                    loc_block_data,
                    false,
                    calc_alg_context,
                );
                if missed > 0 {
                    let init = calc_alg_context
                        .process_context()
                        .node(blocking_test_indi)
                        .individual_initialization_concept();
                    let mut detail = String::from("no-init-concept");
                    if init.is_some() {
                        let hash = calc_alg_context.blocking_individual_node_candidate_hash(true);
                        let data = BlockingIndividualNodeCandidateHash::get_blocking_individual_candidate_data_for_concept_descriptor(
                            calc_alg_context.process_context_mut(),
                            hash,
                            init,
                            true,
                        );
                        let d = calc_alg_context.process_context().blocking_indi_node_cand_data(data);
                        detail = format!(
                            "in_map={} map_max_valid={} map_tag={} map_switch_tag={} map_len={}",
                            d.candidate_indi_map.contains_key(&-missed),
                            d.get_max_valid_individual_id(),
                            d.get_concept_label_set_modification_tag(),
                            d.get_node_switch_tag(),
                            d.candidate_indi_map.len()
                        );
                    }
                    let cand = self.get_up_to_date_individual_by_id(missed, calc_alg_context);
                    let ls = calc_alg_context.process_context().node(cand).use_reapply_con_label_set;
                    eprintln!(
                        "BLOCK-MISS-DETAIL blocker={missed} {detail} blocker_label_tag={} filter_usable={filter_usable} prev_tag={prev_node_concept_label_mod_tag} now_tag={current_label_mod_tag}",
                        calc_alg_context.process_context().label_set(ls).modification_tag.process_tag
                    );
                }
            }
        }
        blocker_node
    }

    /// Diagnostic (`KM_HT_BLOCK_SEARCH_VERIFY`): a candidate search found no
    /// blocker for `test_indi`; test every other node with the same conditions
    /// as the search loops and report one the search did not offer.
    /// `linked` = the core-concept search (any id, no descendant) instead of
    /// the initialization-concept search (smaller ids only).
    pub fn verify_block_search_miss(
        &mut self,
        test_indi: NodeId,
        loc_block_data: IndiBlockDataId,
        linked: bool,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> Cint64 {
        let mut missed: Cint64 = 0;
        let test_id = calc_alg_context
            .process_context()
            .node(test_indi)
            .individual_node_id();
        let hi = if linked {
            calc_alg_context
                .processing_data_box_mut()
                .next_individual_node_id(false)
                - 1
        } else {
            test_id - 1
        };
        let saved_blocker = calc_alg_context
            .process_context()
            .blocking_test_data(loc_block_data)
            .get_blocking_individual_node();
        let saved_flag = self.block_test_label_only_fail;
        let mut id = hi;
        while id > 0 {
            if id != test_id {
                let cand = self.get_up_to_date_individual_by_id(id, calc_alg_context);
                if cand.is_some()
                    && calc_alg_context.process_context().node(cand).is_blockable_individual()
                    && !calc_alg_context
                        .process_context()
                        .node(cand)
                        .has_purged_blocked_processing_restriction_flags()
                    && self.is_individual_node_valid_blocker(cand, calc_alg_context)
                    && !(linked && self.is_same_or_descendant_of(cand, test_indi, calc_alg_context))
                {
                    let mut scratch_alt: BlockingAlternativeDataHandle = Id::NONE;
                    if self.is_individual_node_blocking(
                        test_indi,
                        cand,
                        loc_block_data,
                        false,
                        &mut scratch_alt,
                        calc_alg_context,
                    ) {
                        static N: std::sync::atomic::AtomicU64 =
                            std::sync::atomic::AtomicU64::new(0);
                        let n = N.fetch_add(1, std::sync::atomic::Ordering::Relaxed) + 1;
                        if n <= 20 || n.is_power_of_two() {
                            eprintln!(
                                "BLOCK-MISS n={n} path={} test={test_id} blocker={id}",
                                if linked { "core" } else { "init" }
                            );
                        }
                        missed = id;
                        break;
                    }
                }
            }
            id -= 1;
        }
        self.block_test_label_only_fail = saved_flag;
        calc_alg_context
            .process_context_mut()
            .blocking_test_data_mut(loc_block_data)
            .set_blocking_individual_node(saved_blocker);
        missed
    }

    /// Port of `CCalculationTableauCompletionTaskHandleAlgorithm::getBlockingIndividualNodeCandidateIterator`.
    ///
    /// KONCLUDE-PORT-NOTE[api]: the returned `CBlockingIndividualNodeCandidateIterator`,
    /// the `CBlockingIndividualNodeCandidateHash` / `…CandidateData` lazy-hash update
    /// (max-valid-id / tag bookkeeping + descending-id rebuild) and the
    /// `CNodeSwitchHistory` min-ancestor lookup are live over the Rust arenas. The
    /// remaining explicit deferrals in this method are statistics/memory-pool
    /// bookkeeping and whatever downstream blocker checks still defer.
    pub fn get_blocking_individual_node_candidate_iterator(
        &mut self,
        blocking_test_indi: NodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> BlockingIndividualNodeCandidateIteratorHandle {
        // W3-DEFER[memory-pool]: taskMemMan = nullptr;
        let testing_indi_id = calc_alg_context
            .process_context()
            .node(blocking_test_indi)
            .individual_node_id();
        let initialization_concept_des: ConDescId = calc_alg_context
            .process_context()
            .node(blocking_test_indi)
            .individual_initialization_concept();
        if initialization_concept_des.is_none() {
            return BlockingIndividualNodeCandidateIterator::empty();
        }
        // procDataBox->getNodeSwitchHistory(false)
        let node_switch_history = calc_alg_context.node_switch_history(false);
        // test whether hash has to be updated
        let mut needs_hash_update = true;
        // blockingCandHash = procDataBox->getBlockingIndividualNodeCandidateHash(true);
        let blocking_cand_hash = calc_alg_context.blocking_individual_node_candidate_hash(true);
        let blocking_cand_data = BlockingIndividualNodeCandidateHash::get_blocking_individual_candidate_data_for_concept_descriptor(
            calc_alg_context.process_context_mut(),
            blocking_cand_hash,
            initialization_concept_des,
            true,
        );

        if self.conf_anywhere_blocking_lazy_exact_hashing {
            self.seed_blocking_candidates_from_base_index(
                blocking_cand_data,
                initialization_concept_des,
                testing_indi_id,
                calc_alg_context,
            );
            let mut max_valid_indi_id = calc_alg_context
                .process_context()
                .blocking_indi_node_cand_data(blocking_cand_data)
                .get_max_valid_individual_id()
                + 1;
            let con_label_set_mod_tag = calc_alg_context
                .process_context()
                .blocking_indi_node_cand_data(blocking_cand_data)
                .get_concept_label_set_modification_tag();
            let node_switch_tag = calc_alg_context
                .process_context()
                .blocking_indi_node_cand_data(blocking_cand_data)
                .get_node_switch_tag();
            let mut min_test_indi_node_id: Cint64 = 1;
            let mut min_test_anc_indi_depth: Cint64 = 0;
            if node_switch_history != Id::NONE && node_switch_tag > 0 {
                (min_test_indi_node_id, min_test_anc_indi_depth) = calc_alg_context
                    .node_switch_history_min_bounds(node_switch_history, node_switch_tag, 1, 0);
                // The bound above leaves out the switch period in which the
                // previous update ran (entry tag == node_switch_tag) and the
                // period that is still open. A label that gained the
                // initialization concept later in either of them would never
                // be scanned again. Include both.
                if super::block_search_fix(super::BLOCK_FIX_SWITCH_BOUND) {
                    min_test_indi_node_id = min_test_indi_node_id
                        .min(calc_alg_context.node_switch_history_min_node_id_inclusive(
                            node_switch_history,
                            node_switch_tag,
                        ))
                        .max(1);
                }
            }
            if let Some(index) = &self.blocking_base_index {
                if max_valid_indi_id > index.base_hi
                    && calc_alg_context
                        .process_context()
                        .retained_blocking_base_unmodified(
                            index.base_node_count,
                            index.base_label_set_count,
                            index.base_epoch_depth,
                        )
                {
                    min_test_indi_node_id = min_test_indi_node_id.max(index.base_hi + 1);
                }
            }
            if max_valid_indi_id >= testing_indi_id && min_test_indi_node_id >= testing_indi_id {
                needs_hash_update = false;
            }
            if needs_hash_update {
                // W6-DEFER[macro]: STATINC(ANYWHEREBLOCKINGCANDIDATEHASHUDATECOUNT)
                // Invariant of the lazy map (after this update): it holds every
                // blockable, non-purged node with id <= max(max_valid,
                // testing id) whose label contains the initialization concept.
                // Konclude leaves the testing node out when it is the first
                // node above the valid range (`!=`) and still raises the valid
                // range over it; the node then enters the map only if its
                // label changes again. A node whose label is complete at its
                // first test (label replay from the saturation cache) never
                // does, and no later node can find it as blocker.
                super::block_search_stat(5, 1);
                if max_valid_indi_id != testing_indi_id
                    || super::block_search_fix(super::BLOCK_FIX_INSERT_TESTING)
                {
                    // insert testing node
                    // W6-DEFER[macro]: STATINC(ANYWHEREBLOCKINGCANDIDATEHASHUDATEADDCOUNT)
                    calc_alg_context
                        .process_context_mut()
                        .blocking_indi_node_cand_data_insert_blocking_candidate_individual_node(
                            blocking_cand_data,
                            blocking_test_indi,
                        );
                }
                let mut dest_indi_id = max_valid_indi_id.min(min_test_indi_node_id);
                dest_indi_id = dest_indi_id.max(0);
                if super::blocking_scan_trace_enabled() && testing_indi_id - dest_indi_id > 1000 {
                    static N: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
                    let n = N.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    if n < 200 || n.is_power_of_two() {
                        eprintln!(
                            "BLOCKING-SCAN n={n} testing={testing_indi_id} max_valid={max_valid_indi_id} min_test={min_test_indi_node_id} dest={dest_indi_id} switch_tag={node_switch_tag} init_tag={}",
                            calc_alg_context.ontology_arenas().concept(
                                calc_alg_context.process_context().con_desc(initialization_concept_des).get_concept()
                            ).get_concept_tag()
                        );
                    }
                }
                // The update stores the current modification tag for the WHOLE
                // map. When the testing node is older than the valid range
                // (re-test of an old node), the nodes between it and the top of
                // the range must be rescanned as well, or a label that gained
                // the initialization concept since the previous update is
                // marked as seen without having been looked at.
                if super::block_search_verify_enabled() && super::block_test_trace_enabled() {
                    let d = calc_alg_context.process_context().blocking_indi_node_cand_data(blocking_cand_data);
                    eprintln!(
                        "MAP-UPDATE testing={testing_indi_id} init={}{} max_valid+1={max_valid_indi_id} map_tag={con_label_set_mod_tag} switch_tag={node_switch_tag} min_test={min_test_indi_node_id} dest={dest_indi_id} base_hi={:?} shared={} keys={:?}",
                        if calc_alg_context.process_context().con_desc(initialization_concept_des).is_negated() { "-" } else { "" },
                        calc_alg_context.ontology_arenas().concept(
                            calc_alg_context.process_context().con_desc(initialization_concept_des).get_concept()
                        ).get_concept_tag(),
                        self.blocking_base_index.as_ref().map(|i| i.base_hi),
                        d.shared_candidates.as_ref().map_or(-1, |l| l.len() as i64),
                        d.candidate_indi_map.keys().collect::<Vec<_>>()
                    );
                }
                let mut indi_id = if super::block_search_fix(super::BLOCK_FIX_SCAN_TOP) {
                    (testing_indi_id - 1).max(max_valid_indi_id - 1)
                } else {
                    testing_indi_id - 1
                };
                super::block_search_stat(6, (indi_id + 1 - dest_indi_id).max(0) as u64);
                while indi_id >= dest_indi_id {
                    let mut indi = if indi_id == testing_indi_id {
                        Id::NONE
                    } else {
                        self.get_up_to_date_individual_by_id(indi_id, calc_alg_context)
                    };
                    if indi != Id::NONE
                        && calc_alg_context
                            .process_context()
                            .node(indi)
                            .is_blockable_individual()
                        && !calc_alg_context
                            .process_context()
                            .node(indi)
                            .has_purged_blocked_processing_restriction_flags()
                    {
                        if indi_id >= max_valid_indi_id
                            || self.is_individual_node_concept_label_set_modified(
                                &mut indi,
                                con_label_set_mod_tag,
                                calc_alg_context,
                            )
                        {
                            // `getReapplyConceptLabelSet(false)` is a read. Through
                            // `node_mut` it journaled a copy of every scanned node
                            // under the probe's branch epoch (and the epoch pop
                            // restored each one): the per-probe cost on large
                            // retained graphs. A shared borrow returns the same id.
                            let label_set: LabelSetId = calc_alg_context
                                .process_context()
                                .node(indi)
                                .use_reapply_con_label_set;
                            if label_set.is_some()
                                && calc_alg_context
                                    .process_context()
                                    .label_set(label_set)
                                    .contains_concept_descriptor_in_context(
                                        calc_alg_context.process_context(),
                                        calc_alg_context.ontology_arenas(),
                                        initialization_concept_des,
                                    )
                            {
                                // W6-DEFER[macro]: STATINC(ANYWHEREBLOCKINGCANDIDATEHASHUDATEADDCOUNT)
                                calc_alg_context
                                    .process_context_mut()
                                    .blocking_indi_node_cand_data_insert_blocking_candidate_individual_node(
                                        blocking_cand_data,
                                        indi,
                                    );
                            }
                        }
                    }
                    indi_id -= 1;
                }
                let (current_label_mod_tag, current_node_switch_tag) = {
                    let process_tagger = calc_alg_context.process_context().used_process_tagger();
                    (
                        process_tagger.get_current_concept_label_set_modification_tag(),
                        process_tagger.get_current_node_switch_tag(),
                    )
                };
                {
                    let blocking_cand_data_ref = calc_alg_context
                        .process_context_mut()
                        .blocking_indi_node_cand_data_mut(blocking_cand_data);
                    blocking_cand_data_ref
                        .update_concept_label_set_modification_tag(current_label_mod_tag);
                    blocking_cand_data_ref.update_node_switch_tag(current_node_switch_tag);
                    // `max_valid_indi_id` is the stored bound + 1. Konclude stores
                    // max(bound + 1, testing id): an update for a testing node
                    // below the bound raises the bound by one over a node that
                    // was never scanned. Store max(bound, testing id).
                    let new_bound = if super::block_search_fix(super::BLOCK_FIX_SCAN_TOP) {
                        (max_valid_indi_id - 1).max(testing_indi_id)
                    } else {
                        max_valid_indi_id.max(testing_indi_id)
                    };
                    blocking_cand_data_ref.set_max_valid_individual_id(new_bound);
                }
                max_valid_indi_id = max_valid_indi_id.max(testing_indi_id);
            }
        }

        BlockingIndividualNodeCandidateData::get_blocking_candidates_individual_node_iterator_for_node_in_context(
            calc_alg_context.process_context(),
            blocking_cand_data,
            blocking_test_indi,
        )
    }

    /// Port of `CCalculationTableauCompletionTaskHandleAlgorithm::propagateIndirectSuccessorBlocking`.
    pub fn propagate_indirect_successor_blocking(
        &mut self,
        indi: NodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        self.propagate_adding_blocked_processing_restriction_to_successors(
            indi,
            IndividualProcessNode::PRF_INDIRECTBLOCKED,
            true,
            IndividualProcessNode::PRF_INDIRECTBLOCKED,
            calc_alg_context,
        );
        self.propagate_clearing_processing_restriction_to_successors(
            indi,
            IndividualProcessNode::PRF_BLOCKINGRETESTDUEINDIRECTBLOCKERLOSS,
            true,
            IndividualProcessNode::PRF_INDIRECTBLOCKED,
            calc_alg_context,
        );
    }

    /// Port of `CCalculationTableauCompletionTaskHandleAlgorithm::propagateAddingBlockedProcessingRestrictionToSuccessors`.
    pub fn propagate_adding_blocked_processing_restriction_to_successors(
        &mut self,
        mut indi: NodeId,
        add_restriction_flags: Cint64,
        recursive: bool,
        while_not_contains_flags: Cint64,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        let mut succ_it = calc_alg_context
            .process_context()
            .node_successor_iterator(indi);
        let anc_depth = calc_alg_context
            .process_context()
            .node(indi)
            .individual_ancestor_depth();
        while succ_it.has_next() {
            let succ_link = succ_it.next_link(true);
            let mut source_indi = indi;
            let succ_indi =
                self.get_successor_individual(&mut source_indi, succ_link, calc_alg_context);
            if succ_indi.is_none() {
                continue;
            }
            let succ_anc_depth = calc_alg_context
                .process_context()
                .node(succ_indi)
                .individual_ancestor_depth();
            if succ_anc_depth > anc_depth {
                let skip_succ = {
                    let s = calc_alg_context.process_context().node(succ_indi);
                    let adds_anc_cache = (add_restriction_flags
                        & (IndividualProcessNode::PRF_ANCESTORSATISFIABLECACHED
                            | IndividualProcessNode::PRF_ANCESTORSATURATIONBLOCKINGCACHED
                            | IndividualProcessNode::PRF_ANCESTORSIGNATUREBLOCKINGCACHED
                            | IndividualProcessNode::PRF_ANCESTORREUSINGINDIVIDUALBLOCKED))
                        != 0;
                    let adds_any_block = adds_anc_cache
                        || (add_restriction_flags & IndividualProcessNode::PRF_INDIRECTBLOCKED)
                            != 0;
                    (adds_any_block
                        && (s.is_nominal_individual_node()
                            || s.has_partial_processing_restriction_flags(
                                IndividualProcessNode::PRF_INVALIDBLOCKINGORCACHING,
                            )))
                        || (adds_anc_cache && s.no_sat_cache_blocking)
                        || (((add_restriction_flags
                            & IndividualProcessNode::PRF_ANCESTORSATISFIABLECACHED)
                            != 0
                            || (!self.conf_saturation_caching_with_nominals
                                && (add_restriction_flags
                                    & IndividualProcessNode::PRF_ANCESTORSATURATIONBLOCKINGCACHED)
                                    != 0))
                            && s.has_partial_processing_restriction_flags(
                                IndividualProcessNode::PRF_SUCCESSORNOMINALCONNECTION,
                            ))
                };
                if skip_succ {
                    continue;
                }
                if !calc_alg_context
                    .process_context()
                    .node(succ_indi)
                    .has_partial_processing_restriction_flags(while_not_contains_flags)
                {
                    let loc_succ_indi =
                        self.get_localized_individual(succ_indi, false, calc_alg_context);
                    calc_alg_context
                        .process_context_mut()
                        .node_mut(loc_succ_indi)
                        .add_processing_restriction_flags(add_restriction_flags);
                    if recursive {
                        self.propagate_adding_blocked_processing_restriction_to_successors(
                            loc_succ_indi,
                            add_restriction_flags,
                            recursive,
                            while_not_contains_flags,
                            calc_alg_context,
                        );
                    }
                    self.eliminiate_blocked_individuals(loc_succ_indi, calc_alg_context);
                }
            }
        }
    }

    /// Port of `CCalculationTableauCompletionTaskHandleAlgorithm::reactivateIndirectBlockedSuccessors`.
    pub fn reactivate_indirect_blocked_successors(
        &mut self,
        mut indi: NodeId,
        recursive: bool,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        let _ = recursive;
        let mut succ_it = calc_alg_context
            .process_context()
            .node_successor_iterator(indi);
        let anc_depth = calc_alg_context
            .process_context()
            .node(indi)
            .individual_ancestor_depth();
        while succ_it.has_next() {
            let succ_link = succ_it.next_link(true);
            let mut source_indi = indi;
            let succ_indi =
                self.get_successor_individual(&mut source_indi, succ_link, calc_alg_context);
            if succ_indi.is_none() {
                continue;
            }
            let succ_anc_depth = calc_alg_context
                .process_context()
                .node(succ_indi)
                .individual_ancestor_depth();
            if succ_anc_depth > anc_depth {
                if calc_alg_context
                    .process_context()
                    .node(succ_indi)
                    .has_partial_processing_restriction_flags(
                        IndividualProcessNode::PRF_INDIRECTBLOCKED,
                    )
                {
                    if !calc_alg_context
                        .process_context()
                        .node(succ_indi)
                        .has_partial_processing_restriction_flags(
                            IndividualProcessNode::PRF_BLOCKINGRETESTDUEINDIRECTBLOCKERLOSS,
                        )
                    {
                        let loc_blocked_indi_node =
                            self.get_localized_individual(succ_indi, true, calc_alg_context);
                        calc_alg_context
                            .process_context_mut()
                            .node_mut(loc_blocked_indi_node)
                            .add_processing_restriction_flags(
                                IndividualProcessNode::PRF_BLOCKINGRETESTDUEINDIRECTBLOCKERLOSS,
                            );
                        self.add_individual_to_processing_queue(
                            loc_blocked_indi_node,
                            calc_alg_context,
                        );
                    }
                }
            }
        }
    }

    /// Port of `CCalculationTableauCompletionTaskHandleAlgorithm::reactivateBlockedIndividuals`.
    pub fn reactivate_blocked_individuals(
        &mut self,
        indi: NodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        // KONCLUDE-PORT-NOTE[ownership]: `CXLinker<CIndividualProcessNode*>*` blocked
        //   linker → `&[NodeId]`; cloned to a `Vec` so the node arena can be mutated
        //   inside the loop without aliasing the borrow.
        let blocked_indi_nodes: Vec<NodeId> = calc_alg_context
            .process_context()
            .node(indi)
            .get_blocked_individuals_linker()
            .to_vec();
        for blocked_indi_node in blocked_indi_nodes {
            let up_to_date = self.get_up_to_date_individual(blocked_indi_node, calc_alg_context);
            if up_to_date.is_none() {
                continue;
            }
            if !calc_alg_context
                .process_context()
                .node(up_to_date)
                .has_partial_processing_restriction_flags(
                    IndividualProcessNode::PRF_BLOCKINGRETESTDUEBLOCKERMODIFIED,
                )
            {
                let loc_blocked_indi_node =
                    self.get_localized_individual(up_to_date, false, calc_alg_context);
                calc_alg_context
                    .process_context_mut()
                    .node_mut(loc_blocked_indi_node)
                    .add_processing_restriction_flags(
                        IndividualProcessNode::PRF_BLOCKINGRETESTDUEBLOCKERMODIFIED,
                    );
                self.add_individual_to_processing_queue(loc_blocked_indi_node, calc_alg_context);
            }
        }
        calc_alg_context
            .process_context_mut()
            .node_mut(indi)
            .clear_blocked_individuals_linker();
        true
    }

    /// Port of `CCalculationTableauCompletionTaskHandleAlgorithm::isIndividualNodeProcessingBlocked`.
    pub fn is_individual_node_processing_blocked(
        &mut self,
        blocking_test_indi: NodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        // W6-DEFER[macro]: STATINC(INDINODEPROCESSINGBLOCKINGTESTCOUNT)
        if calc_alg_context
            .process_context()
            .node(blocking_test_indi)
            .has_partial_processing_restriction_flags(
                IndividualProcessNode::PRF_SYNCHRONIZEDBACKENPROCESSINGDELAYING,
            )
        {
            return true;
        }
        if calc_alg_context
            .process_context()
            .node(blocking_test_indi)
            .has_purged_blocked_processing_restriction_flags()
        {
            return true;
        }
        if self.is_saturation_cached_processing_blocked(blocking_test_indi, calc_alg_context) {
            return true;
        }
        if self.is_individual_node_completion_graph_cached(blocking_test_indi, calc_alg_context) {
            return true;
        }
        if self.is_satisfiable_cached_processing_blocked(blocking_test_indi, calc_alg_context) {
            return true;
        }
        if self.is_signature_blocked_processing_blocked(blocking_test_indi, calc_alg_context) {
            return true;
        }
        let blocking_ineligible = {
            let n = calc_alg_context.process_context().node(blocking_test_indi);
            !n.is_blockable_individual()
                || n.has_partial_processing_restriction_flags(
                    IndividualProcessNode::PRF_INVALIDBLOCKINGORCACHING
                        | IndividualProcessNode::PRF_CONCRETEDATAINDINODE
                        | IndividualProcessNode::PRF_VALUESINGLETONINDINODE,
                )
        };
        if blocking_ineligible {
            if calc_alg_context
                .process_context()
                .node(blocking_test_indi)
                .has_partial_processing_restriction_flags(
                    IndividualProcessNode::PRF_PROCESSINGBLOCKED
                        | IndividualProcessNode::PRF_INDIRECTBLOCKED
                        | IndividualProcessNode::PRF_DIRECTBLOCKED,
                )
            {
                return self
                    .detect_individual_node_blocked_status(blocking_test_indi, calc_alg_context);
            }
            return false;
        }
        if calc_alg_context
            .process_context()
            .node(blocking_test_indi)
            .has_partial_processing_restriction_flags(IndividualProcessNode::PRF_PROCESSINGBLOCKED)
        {
            if self.opt_det_exp_preporcessing
                && !calc_alg_context
                    .process_context()
                    .node(blocking_test_indi)
                    .has_partial_processing_restriction_flags(
                        IndividualProcessNode::PRF_BLOCKINGRETESTDUEPROCESSINGCOMPLETED,
                    )
            {
                return true;
            } else {
                return self
                    .detect_individual_node_blocked_status(blocking_test_indi, calc_alg_context);
            }
        }
        if calc_alg_context
            .process_context()
            .node(blocking_test_indi)
            .has_partial_processing_restriction_flags(IndividualProcessNode::PRF_INDIRECTBLOCKED)
        {
            if calc_alg_context
                .process_context()
                .node(blocking_test_indi)
                .has_partial_processing_restriction_flags(
                    IndividualProcessNode::PRF_BLOCKINGRETESTDUEINDIRECTBLOCKERLOSS,
                )
            {
                return self
                    .detect_individual_node_blocked_status(blocking_test_indi, calc_alg_context);
            } else {
                return true;
            }
        }
        if calc_alg_context
            .process_context()
            .node(blocking_test_indi)
            .has_partial_processing_restriction_flags(IndividualProcessNode::PRF_DIRECTBLOCKED)
        {
            if calc_alg_context
                .process_context()
                .node(blocking_test_indi)
                .has_partial_processing_restriction_flags(
                    IndividualProcessNode::PRF_BLOCKINGRETESTDUEDIRECTMODIFIED
                        | IndividualProcessNode::PRF_BLOCKINGRETESTDUEBLOCKERMODIFIED,
                )
            {
                return self
                    .detect_individual_node_blocked_status(blocking_test_indi, calc_alg_context);
            } else {
                return true;
            }
        }
        false
    }

    /// Port of `CCalculationTableauCompletionTaskHandleAlgorithm::isIndividualNodeExpansionBlocked`.
    pub fn is_individual_node_expansion_blocked(
        &mut self,
        blocking_test_indi: NodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        // W6-DEFER[macro]: STATINC(INDINODEEXPANSIONBLOCKINGTESTCOUNT)
        self.detect_individual_node_blocked_status(blocking_test_indi, calc_alg_context)
    }

    /// Port of `CCalculationTableauCompletionTaskHandleAlgorithm::needsIndividualNodeExpansionBlockingTest`.
    pub fn needs_individual_node_expansion_blocking_test(
        &mut self,
        con_pro_des: ConProcDescId,
        blocking_test_indi: NodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        let _ = blocking_test_indi;
        let con_des: ConDescId = calc_alg_context
            .process_context()
            .con_proc_desc(con_pro_des)
            .get_concept_descriptor();
        let concept: ConceptId = calc_alg_context
            .process_context()
            .con_desc(con_des)
            .get_concept();
        let con_priority: f64 = calc_alg_context
            .process_context()
            .con_proc_desc(con_pro_des)
            .get_process_priority()
            .get_priority();
        let _ = con_priority;
        let con_neg: bool = calc_alg_context
            .process_context()
            .con_desc(con_des)
            .is_negated();
        let op_code: Cint64 = calc_alg_context
            .ontology_arenas()
            .concept(concept)
            .get_operator_code();
        let op_count: Cint64 = calc_alg_context
            .ontology_arenas()
            .concept(concept)
            .get_operand_count();
        let parameter: Cint64 = calc_alg_context
            .ontology_arenas()
            .concept(concept)
            .get_parameter();
        let mut needs_blocking_test = false;
        if !con_neg {
            if op_code == CCSOME || op_code == CCATLEAST || op_code == CCAQSOME {
                needs_blocking_test = true;
            } else if op_code == CCOR {
                if self.opt_non_strict_indi_node_processing {
                    if op_count >= 1 {
                        needs_blocking_test = true;
                    }
                }
            } else if op_code == CCATMOST {
                if self.opt_non_strict_indi_node_processing {
                    if parameter > 1 {
                        needs_blocking_test = true;
                    }
                }
            }
        } else {
            if op_code == CCALL || op_code == CCATMOST {
                needs_blocking_test = true;
            } else if op_code == CCAND || op_code == CCEQ {
                if self.opt_non_strict_indi_node_processing {
                    if op_count >= 1 {
                        needs_blocking_test = true;
                    }
                }
            } else if op_code == CCATLEAST {
                if self.opt_non_strict_indi_node_processing {
                    if parameter > 2 {
                        needs_blocking_test = true;
                    }
                }
            }
        }
        needs_blocking_test
    }

    /// Port of `CCalculationTableauCompletionTaskHandleAlgorithm::propagateIndirectSuccessorSaturationBlocked`.
    pub fn propagate_indirect_successor_saturation_blocked(
        &mut self,
        indi: NodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        self.propagate_adding_blocked_processing_restriction_to_successors(
            indi,
            IndividualProcessNode::PRF_ANCESTORSATURATIONBLOCKINGCACHED,
            true,
            IndividualProcessNode::PRF_ANCESTORSATURATIONBLOCKINGCACHED,
            calc_alg_context,
        );
    }

    /// Port of `CCalculationTableauCompletionTaskHandleAlgorithm::tryEstablishExpansionBlockingWithBackendCacheSynchronisation`.
    ///
    /// KONCLUDE-PORT-NOTE[api]: the backend-sync object is live, so the `assocData`
    /// null gate now reads `backendSyncData->getAssocitaionData()`. The downstream
    /// association-data completeness / label-cache tests still depend on backend
    /// cache handler semantics and remain deferred.
    pub fn try_establish_expansion_blocking_with_backend_cache_synchronisation(
        &mut self,
        indi_node: NodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        let mut expansion_blocked = false;
        let backend_sync_data: BackendSyncDataId = calc_alg_context
            .process_context()
            .node(indi_node)
            .individual_backend_cache_synchronisation_data(false);
        if backend_sync_data != Id::NONE {
            let assoc_data = calc_alg_context
                .process_context()
                .backend_sync_data(backend_sync_data)
                .get_associtaion_data();
            if assoc_data.is_some() {
                // W6-DEFER[api]: backendExpBlocking = assocData->isCompletelyHandled()
                //   && !assocData->hasRepresentativeSameIndividualMerging();
                let mut backend_exp_blocking = false;
                // W6-DEFER[api]: if (backendExpBlocking && assocData->getDeterministicMergedSameConsideredLabelCacheEntry()
                //     != assocData->getLabelCacheEntry(DETERMINISTIC_SAME_INDIVIDUAL_SET_LABEL))
                //   backendExpBlocking = false;
                if backend_exp_blocking
                    && self.test_individual_node_backend_cache_concepts_synchronization(
                        indi_node,
                        calc_alg_context,
                    )
                {
                    if !calc_alg_context
                        .process_context()
                        .node(indi_node)
                        .has_processing_restriction_flags(
                            IndividualProcessNode::PRF_INVALIDBLOCKINGORCACHING,
                        )
                        && self.conf_allow_backend_successor_expansion_blocking
                    {
                        calc_alg_context
                            .process_context_mut()
                            .node_mut(indi_node)
                            .add_processing_restriction_flags(
                                IndividualProcessNode::PRF_SYNCHRONIZEDBACKEND
                                    | IndividualProcessNode::PRF_SYNCHRONIZEDBACKENDSUCCESSOREXPANSIONBLOCKED
                                    | IndividualProcessNode::PRF_SYNCHRONIZEDBACKENDINDIRECTNOMINALEXPANSIONBLOCKED,
                            );
                    }
                    expansion_blocked = true;
                }
                if self.conf_allow_backend_neighbour_expansion_blocking {
                    calc_alg_context
                        .process_context_mut()
                        .node_mut(indi_node)
                        .add_processing_restriction_flags(
                            IndividualProcessNode::PRF_SYNCHRONIZEDBACKENDNEIGHBOUREXPANSIONBLOCKED
                                | IndividualProcessNode::PRF_RETESTBACKENDSYNCHRONIZATIONDUEDIRECTMODIFIED,
                        );
                }
            }
        }

        expansion_blocked
    }

    /// Port of `CCalculationTableauCompletionTaskHandleAlgorithm::testIndividualNodeBackendCacheExpansionBlockingCriticalCardinality`.
    ///
    /// KONCLUDE-PORT-NOTE[api]: the backend-sync data object is live and this method
    /// reads/writes the sync-owned criticality flags and cursors exactly at the
    /// Konclude call sites. The per-role cardinality loop is LIVE against the typed
    /// native-ABox association's cardinality extension (`cached_at_most_cardinalities`
    /// / `cached_existential_max_cardinalities`); the generic
    /// `CBackendRepresentativeMemoryLabelCacheItemCardinalityExtensionData` lookup
    /// stays deferred to the cache-handler wave.
    ///
    /// The newly-merged test runs through the live u15 visitor. Note that — unlike
    /// `testIndividualNodeBackendCacheNeighbourExpansionBlockingCritical` — this
    /// predicate has NO unconditional `getMergedIndividualNodeLinker()` test after
    /// it: a merged node only makes the cardinality critical when it is itself a
    /// backend-cache representative (it carries synchronisation data).
    pub fn test_individual_node_backend_cache_expansion_blocking_critical_cardinality(
        &mut self,
        indi_node: NodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        let mut expansion_blocking_critical = false;
        // The typed native-ABox association is held in the bridge replay journal
        // instead of the generic representative-memory cache. Ensure the localized
        // backend-sync data that carries this predicate's gate + cursors exists, so
        // the C++ control flow below runs unchanged against either association.
        let native_assoc_tag = self.native_association_tag(indi_node, calc_alg_context);
        if native_assoc_tag.is_some()
            && calc_alg_context
                .process_context()
                .node(indi_node)
                .individual_backend_cache_synchronisation_data(false)
                == Id::NONE
        {
            self.get_localized_individual_backend_cache_snychronisation_data(
                indi_node,
                calc_alg_context,
            );
        }
        let backend_sync_data: BackendSyncDataId = calc_alg_context
            .process_context()
            .node(indi_node)
            .individual_backend_cache_synchronisation_data(false);
        let mut loc_backend_sync_data: BackendSyncDataId = calc_alg_context
            .process_context()
            .node(indi_node)
            .individual_backend_cache_synchronisation_data(true);

        if backend_sync_data != Id::NONE {
            let assoc_data = calc_alg_context
                .process_context()
                .backend_sync_data(backend_sync_data)
                .get_associtaion_data();
            let is_critical_cardinality_expansion_blocking = calc_alg_context
                .process_context()
                .backend_sync_data(backend_sync_data)
                .is_critical_cardinality_expansion_blocking();
            if !is_critical_cardinality_expansion_blocking
                && (assoc_data.is_some() || native_assoc_tag.is_some())
            {
                self.test_individual_node_backend_cache_new_mergings(indi_node, calc_alg_context);
                // backendSyncData = indiNode->getIndividualBackendCacheSynchronisationData(false);
                let backend_sync_data: BackendSyncDataId = calc_alg_context
                    .process_context()
                    .node(indi_node)
                    .individual_backend_cache_synchronisation_data(false);

                let (merged_linker_changed, merged_linker_snapshot, last_tested_linker_snapshot) = {
                    let sync = calc_alg_context
                        .process_context()
                        .backend_sync_data(backend_sync_data);
                    (
                        sync.get_merged_individual_node_linker()
                            != sync.get_last_critical_neighbours_tested_merged_node_linker(),
                        sync.get_merged_individual_node_linker().to_vec(),
                        sync.get_last_critical_neighbours_tested_merged_node_linker()
                            .to_vec(),
                    )
                };
                if merged_linker_changed {
                    // visitNewlyMergedOnlyDeterministicRepresentativeIndividualsBackendSynchronisationData(
                    //   indiNode, mergedLinker, lastTested, false,
                    //   [&](…) { expansionBlockingCritical = true; return false; }, ctx);
                    //
                    // The visitor stops on its FIRST visited node, but it only visits a
                    // newly merged node that ITSELF carries backend-cache
                    // synchronisation data (u15). A changed-but-non-representative
                    // merged linker is therefore NOT critical here — unlike the
                    // neighbour variant, this predicate has no unconditional
                    // `getMergedIndividualNodeLinker()` test after the visit.
                    let mut newly_merged_representative = false;
                    self.visit_newly_merged_only_deterministic_representative_individuals_backend_synchronisation_data(
                        indi_node,
                        &merged_linker_snapshot,
                        &last_tested_linker_snapshot,
                        false,
                        &mut |_base_indi_node, _loc_indi_node, _back_sync_dep_track_point| {
                            newly_merged_representative = true;
                            false
                        },
                        calc_alg_context,
                    );
                    if newly_merged_representative {
                        expansion_blocking_critical = true;
                    }
                    loc_backend_sync_data = self
                        .get_localized_individual_backend_cache_snychronisation_data(
                            indi_node,
                            calc_alg_context,
                        );
                    calc_alg_context
                        .process_context_mut()
                        .backend_sync_data_mut(loc_backend_sync_data)
                        .set_last_critical_neighbours_tested_merged_node_linker(
                            merged_linker_snapshot,
                        );
                }

                // fullConSetLabelCacheItem = assocData->getLabelCacheEntry(FULL_CONCEPT_SET_LABEL);
                // cardExtensionData = fullConSetLabelCacheItem->getExtensionData(CARDINALITY_HASH);
                // On the typed route the cardinality extension is the replay
                // record's at-most / existential-max cardinality pairs.
                if let Some(assoc_tag) = native_assoc_tag {
                    if !expansion_blocking_critical {
                        let replay = self.native_nominal_backend_replay.get(&assoc_tag).cloned();
                        let has_cardinality_extension = replay
                            .as_ref()
                            .is_some_and(|replay| !replay.cached_at_most_cardinalities.is_empty());
                        let role_succ_hash = calc_alg_context
                            .process_context()
                            .node(indi_node)
                            .use_reapply_role_succ_hash;
                        if role_succ_hash != Id::NONE && has_cardinality_extension {
                            let replay = replay.expect("cardinality extension implies a replay");
                            let last_added_link_edge: EdgeId = calc_alg_context
                                .process_context()
                                .node(indi_node)
                                .get_last_added_role_link();
                            let last_tested_link_edge = calc_alg_context
                                .process_context()
                                .backend_sync_data(backend_sync_data)
                                .get_last_critical_cardinality_link_edge();
                            let critical_cardinality_initially_checked = calc_alg_context
                                .process_context()
                                .backend_sync_data(backend_sync_data)
                                .has_critical_cardinality_initially_checked();
                            // if (lastTestedLinkEdge != lastAddedLinkEdge
                            //     || !assocData->isCompletelyHandled()
                            //        && !backendSyncData->hasCriticalCardinalityInitiallyChecked())
                            //
                            // `expansion_blocking_candidate` is the typed record's
                            // `isCompletelyHandled() && …` conjunction, so its negation
                            // is the exact "not completely handled" disjunct here.
                            if last_tested_link_edge != last_added_link_edge
                                || !replay.expansion_blocking_candidate
                                    && !critical_cardinality_initially_checked
                            {
                                // The per-role loop (linkCount = roleSuccHash count
                                // + existentialMaxUsedCardinality when the successor
                                // expansion is blocked + the cached representative
                                // neighbour count; critical iff > minimumRestrictingCardinality).
                                expansion_blocking_critical = !self
                                    .native_cardinality_critical_roles(
                                        indi_node,
                                        &replay,
                                        calc_alg_context,
                                    )
                                    .is_empty();
                                loc_backend_sync_data = self
                                    .get_localized_individual_backend_cache_snychronisation_data(
                                        indi_node,
                                        calc_alg_context,
                                    );
                                calc_alg_context
                                    .process_context_mut()
                                    .backend_sync_data_mut(loc_backend_sync_data)
                                    .set_last_critical_cardinality_link_edge(last_added_link_edge)
                                    .set_critical_cardinality_initially_checked(true);
                            }
                        }
                    }
                }

                // W6-DEFER[api]: fullConSetLabelCacheItem =
                //   assocData->getLabelCacheEntry(FULL_CONCEPT_SET_LABEL);
                let full_con_set_label_cache_item: Cint64 = INVALID;
                if full_con_set_label_cache_item != INVALID && !expansion_blocking_critical {
                    // W6-DEFER[api]: cardExtensionData =
                    //   fullConSetLabelCacheItem->getExtensionData(CARDINALITY_HASH);
                    let card_extension_data: Cint64 = INVALID;
                    // roleSuccHash = indiNode->getReapplyRoleSuccessorHash(false);
                    let role_succ_hash = calc_alg_context
                        .process_context()
                        .node(indi_node)
                        .use_reapply_role_succ_hash;
                    if role_succ_hash != Id::NONE && card_extension_data != INVALID {
                        let last_added_link_edge: EdgeId = calc_alg_context
                            .process_context()
                            .node(indi_node)
                            .get_last_added_role_link();
                        let last_tested_link_edge = calc_alg_context
                            .process_context()
                            .backend_sync_data(backend_sync_data)
                            .get_last_critical_cardinality_link_edge();
                        let _assoc_data = calc_alg_context
                            .process_context()
                            .backend_sync_data(backend_sync_data)
                            .get_associtaion_data();
                        let critical_cardinality_initially_checked = calc_alg_context
                            .process_context()
                            .backend_sync_data(backend_sync_data)
                            .has_critical_cardinality_initially_checked();
                        let _ = (
                            last_tested_link_edge,
                            last_added_link_edge,
                            critical_cardinality_initially_checked,
                        );

                        // W6-DEFER[api]: if (lastTestedLinkEdge != lastAddedLinkEdge
                        //     || !assocData->isCompletelyHandled() && !backendSyncData->hasCriticalCardinalityInitiallyChecked()) {
                        //   roleVector = calcAlgContext->getProcessingDataBox()->getOntology()->getRBox()->getRoleVector();
                        //   for each (roleId -> cardData) in cardExtensionData->getRoleCardinalityDataHash() while !critical:
                        //     role = roleVector->getData(roleId);
                        //     linkCount = roleSuccHash->getRoleSuccessorCount(role);
                        //     if (indiNode->hasPartialProcessingRestrictionFlags(PRFSYNCHRONIZEDBACKENDSUCCESSOREXPANSIONBLOCKED))
                        //       linkCount += cardData->getExistentialMaxUsedCardinality();
                        //     if (!backendSyncData->hasAllNeighbourForcedExpansion())
                        //       linkCount += getBackendCacheRoleRepresentativeNeighbourCount(indiNode, backendSyncData, assocData, role, ...);
                        //     minCard = cardData->getMinimumRestrictingCardinality();
                        //     if (linkCount > minCard) expansionBlockingCritical = true;
                        //   locBackendSyncData = getLocalizedIndividualBackendCacheSnychronisationData(indiNode, ...);
                        //   locBackendSyncData->setLastCriticalCardinalityLinkEdge(lastAddedLinkEdge);
                        //   locBackendSyncData->setCriticalCardinalityInitiallyChecked(true);
                        // }
                        // The per-role cardinality loop is over the unported role-cardinality
                        // hash; reproduced as the (currently empty) faithful skeleton below.
                        let role_card_data: Vec<(RoleId, Cint64)> = Vec::new();
                        for (role, _card_data) in role_card_data {
                            if expansion_blocking_critical {
                                break;
                            }
                            let mut link_count: Cint64 = calc_alg_context
                                .process_context()
                                .node_role_successor_count(indi_node, role);
                            if calc_alg_context
                                .process_context()
                                .node(indi_node)
                                .has_partial_processing_restriction_flags(
                                    IndividualProcessNode::PRF_SYNCHRONIZEDBACKENDSUCCESSOREXPANSIONBLOCKED,
                                )
                            {
                                // W6-DEFER[api]: linkCount += cardData->getExistentialMaxUsedCardinality();
                            }
                            let _all_neighbour_forced_expansion = calc_alg_context
                                .process_context()
                                .backend_sync_data(backend_sync_data)
                                .has_all_neighbour_forced_expansion();
                            // W6-DEFER[api]: if (!backendSyncData->hasAllNeighbourForcedExpansion())
                            //   linkCount += getBackendCacheRoleRepresentativeNeighbourCount(...);
                            // W6-DEFER[api]: minCard = cardData->getMinimumRestrictingCardinality();
                            let min_card: Cint64 = 0;
                            if link_count > min_card {
                                expansion_blocking_critical = true;
                            }
                            let _ = &mut link_count;
                        }
                    }
                }

                if expansion_blocking_critical {
                    loc_backend_sync_data = self
                        .get_localized_individual_backend_cache_snychronisation_data(
                            indi_node,
                            calc_alg_context,
                        );
                    calc_alg_context
                        .process_context_mut()
                        .backend_sync_data_mut(loc_backend_sync_data)
                        .set_critical_cardinality_expansion_blocking(expansion_blocking_critical);
                }
            } else {
                expansion_blocking_critical = true;
            }
        }

        let _ = loc_backend_sync_data;
        expansion_blocking_critical
    }

    /// Port of `CCalculationTableauCompletionTaskHandleAlgorithm::testIndividualNodeBackendCacheNeighbourExpansionBlockingCritical`.
    ///
    /// KONCLUDE-PORT-NOTE[api]: LIVE. The backend-sync-owned gates/cursors, the
    /// concept-descriptor scan with BOTH incremental cut-offs
    /// (`lastCriticalNeighbourExpansionTestedConceptDescriptor` and, when the
    /// association is completely propagated, `lastSynchedConceptDescriptor`), the
    /// newly-merged-representative test and the per-concept sibling all run. The
    /// association is resolved as either the generic representative-memory id or the
    /// typed native-ABox handle (the nominal tag; see the `native_*` backend-cache
    /// accessors in u36). The commented-out festo.com debug block in the source is
    /// omitted (dead debug code).
    pub fn test_individual_node_backend_cache_neighbour_expansion_blocking_critical(
        &mut self,
        indi_node: NodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        let mut expansion_blocking_critical = false;

        // The typed native-ABox association is held in the bridge replay journal
        // instead of the generic representative-memory cache; ensure the localized
        // backend-sync data that owns this predicate's gate + cursors exists so the
        // C++ control flow below runs unchanged against either association.
        let native_assoc_tag = self.native_association_tag(indi_node, calc_alg_context);
        if native_assoc_tag.is_some()
            && calc_alg_context
                .process_context()
                .node(indi_node)
                .individual_backend_cache_synchronisation_data(false)
                == Id::NONE
        {
            self.get_localized_individual_backend_cache_snychronisation_data(
                indi_node,
                calc_alg_context,
            );
        }
        let backend_sync_data: BackendSyncDataId = calc_alg_context
            .process_context()
            .node(indi_node)
            .individual_backend_cache_synchronisation_data(false);
        let mut loc_backend_sync_data: BackendSyncDataId = calc_alg_context
            .process_context()
            .node(indi_node)
            .individual_backend_cache_synchronisation_data(true);

        if backend_sync_data != Id::NONE {
            let assoc_data = calc_alg_context
                .process_context()
                .backend_sync_data(backend_sync_data)
                .get_associtaion_data();
            // The opaque association handle passed to the per-concept sibling: the
            // nominal tag on the typed route, the generic association id otherwise.
            let assoc_handle: Cint64 = match native_assoc_tag {
                Some(tag) => tag,
                None => assoc_data.raw,
            };
            let is_critical_neighbour_expansion_blocking = calc_alg_context
                .process_context()
                .backend_sync_data(backend_sync_data)
                .is_critical_neighbour_expansion_blocking();
            if (assoc_data.is_some() || native_assoc_tag.is_some())
                && !is_critical_neighbour_expansion_blocking
            {
                self.test_individual_node_backend_cache_new_mergings(indi_node, calc_alg_context);
                let backend_sync_data: BackendSyncDataId = calc_alg_context
                    .process_context()
                    .node(indi_node)
                    .individual_backend_cache_synchronisation_data(false);

                let (
                    merged_linker_changed,
                    merged_linker_snapshot,
                    last_tested_linker_snapshot,
                    has_merged_individual_node_linker,
                ) = {
                    let sync = calc_alg_context
                        .process_context()
                        .backend_sync_data(backend_sync_data);
                    (
                        sync.get_merged_individual_node_linker()
                            != sync.get_last_critical_neighbours_tested_merged_node_linker(),
                        sync.get_merged_individual_node_linker().to_vec(),
                        sync.get_last_critical_neighbours_tested_merged_node_linker()
                            .to_vec(),
                        !sync.get_merged_individual_node_linker().is_empty(),
                    )
                };
                if merged_linker_changed {
                    // visitNewlyMergedOnlyDeterministicRepresentativeIndividualsBackendSynchronisationData(
                    //   indiNode, mergedLinker, lastCriticalNeighboursTestedLinker, false,
                    //   [&](…) { expansionBlockingCritical = true; return false; }, ctx);
                    // Visits only a newly merged node that itself carries backend-cache
                    // synchronisation data (u15). Subsumed by the unconditional
                    // `getMergedIndividualNodeLinker()` test right below, which the C++
                    // also performs here — kept for exactness.
                    let mut newly_merged_representative = false;
                    self.visit_newly_merged_only_deterministic_representative_individuals_backend_synchronisation_data(
                        indi_node,
                        &merged_linker_snapshot,
                        &last_tested_linker_snapshot,
                        false,
                        &mut |_base_indi_node, _loc_indi_node, _back_sync_dep_track_point| {
                            newly_merged_representative = true;
                            false
                        },
                        calc_alg_context,
                    );
                    if newly_merged_representative {
                        expansion_blocking_critical = true;
                    }
                    loc_backend_sync_data = self
                        .get_localized_individual_backend_cache_snychronisation_data(
                            indi_node,
                            calc_alg_context,
                        );
                    calc_alg_context
                        .process_context_mut()
                        .backend_sync_data_mut(loc_backend_sync_data)
                        .set_last_critical_neighbours_tested_merged_node_linker(
                            merged_linker_snapshot,
                        );
                }
                if has_merged_individual_node_linker {
                    expansion_blocking_critical = true;
                } else {
                    if !self.test_individual_node_backend_cache_concepts_synchronization(
                        indi_node,
                        calc_alg_context,
                    ) {
                        let last_tested_con_des: ConDescId = calc_alg_context
                            .process_context()
                            .backend_sync_data(backend_sync_data)
                            .get_last_critical_neighbour_expansion_tested_concept_descriptor();
                        let mut last_synched_con_des: ConDescId = calc_alg_context
                            .process_context()
                            .backend_sync_data(backend_sync_data)
                            .get_last_synched_concept_descriptor();
                        // if (!assocData->isCompletelyPropagated()) lastSynchedConDes = nullptr;
                        //
                        // Dropping the cursor makes the scan reach every descriptor;
                        // keeping it is the second incremental cut-off that bounds the
                        // scan to the descriptors added since the last synchronization.
                        if !native_assoc_tag
                            .is_some_and(|tag| self.native_association_completely_propagated(tag))
                        {
                            last_synched_con_des = Id::NONE;
                        }
                        // conSet = indiNode->getReapplyConceptLabelSet(false);
                        let con_set: LabelSetId = calc_alg_context
                            .process_context()
                            .node(indi_node)
                            .use_reapply_con_label_set;
                        if con_set != Id::NONE {
                            let con_des_linker = calc_alg_context
                                .process_context()
                                .label_set(con_set)
                                .get_adding_sorted_concept_description_linker();
                            let mut new_last_tested_con_des: ConDescId = con_des_linker;
                            if con_des_linker != last_tested_con_des {
                                let mut concept_expansion_blocking_critical = false;
                                let mut con_des_it = con_des_linker;
                                while con_des_it.is_some()
                                    && con_des_it != last_tested_con_des
                                    && con_des_it != last_synched_con_des
                                {
                                    if con_des_it == last_tested_con_des
                                        || con_des_it == last_synched_con_des
                                    {
                                        break;
                                    }
                                    let concept: ConceptId = calc_alg_context
                                        .process_context()
                                        .con_desc(con_des_it)
                                        .get_concept();
                                    let con_negation: bool = calc_alg_context
                                        .process_context()
                                        .con_desc(con_des_it)
                                        .is_negated();

                                    let dep_track_point = calc_alg_context
                                        .process_context()
                                        .con_desc(con_des_it)
                                        .get_dependency_track_point();
                                    let nondeterministic = self.has_nondeterministic_dependency(
                                        dep_track_point,
                                        calc_alg_context,
                                    );

                                    if assoc_handle >= 0
                                        && self
                                            .test_individual_node_concept_backend_cache_neighbour_expansion_blocking_critical(
                                                concept,
                                                con_negation,
                                                nondeterministic,
                                                assoc_handle,
                                                calc_alg_context,
                                            )
                                    {
                                        concept_expansion_blocking_critical = true;
                                        new_last_tested_con_des = con_des_it;
                                    }
                                    con_des_it = calc_alg_context
                                        .process_context()
                                        .con_desc(con_des_it)
                                        .get_next_concept_descriptor();
                                }
                                loc_backend_sync_data = self
                                    .get_localized_individual_backend_cache_snychronisation_data(
                                        indi_node,
                                        calc_alg_context,
                                    );
                                if concept_expansion_blocking_critical
                                    && new_last_tested_con_des != Id::NONE
                                {
                                    new_last_tested_con_des = calc_alg_context
                                        .process_context()
                                        .con_desc(new_last_tested_con_des)
                                        .get_next_concept_descriptor();
                                }
                                calc_alg_context
                                    .process_context_mut()
                                    .backend_sync_data_mut(loc_backend_sync_data)
                                    .set_last_critical_neighbour_expansion_tested_concept_descriptor(
                                        new_last_tested_con_des,
                                    );
                                if concept_expansion_blocking_critical {
                                    expansion_blocking_critical = true;
                                }
                            }
                        }
                    }
                }

                if expansion_blocking_critical {
                    loc_backend_sync_data = self
                        .get_localized_individual_backend_cache_snychronisation_data(
                            indi_node,
                            calc_alg_context,
                        );
                    calc_alg_context
                        .process_context_mut()
                        .backend_sync_data_mut(loc_backend_sync_data)
                        .set_critical_neighbour_expansion_blocking(expansion_blocking_critical);
                }
            } else {
                expansion_blocking_critical = true;
            }
        }

        let _ = loc_backend_sync_data;
        expansion_blocking_critical
    }

    /// Port of `CCalculationTableauCompletionTaskHandleAlgorithm::testIndividualNodeConceptBackendCacheNeighbourExpansionBlockingCritical`.
    ///
    /// KONCLUDE-PORT-NOTE[api]: LIVE. The concept-operator dispatch and the recursive
    /// AQ-AND descent are reproduced in FULL over the concept arena; the terminal
    /// label-cache queries (`hasConceptInAssociatedFullConceptSetLabel` /
    /// `hasRoleInAssociatedCompinationRoleSetLabel`) and
    /// `assocData->isCompletelyPropagated()` run against the typed native-ABox
    /// association (`assoc_data` is its opaque handle — the nominal individual tag).
    /// An unresolvable handle reproduces the C++ `!mBackendCacheHandler || ...`
    /// disjunction, so a matching `∀/⩽` / `∃/⩾/value` concept is then flagged
    /// critical, which never skips work.
    pub fn test_individual_node_concept_backend_cache_neighbour_expansion_blocking_critical(
        &mut self,
        concept: ConceptId,
        con_negation: bool,
        nondeterministic: bool,
        assoc_data: Cint64,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        let mut expansion_blocking_critical = false;
        let con_operator = calc_alg_context
            .ontology_arenas()
            .concept(concept)
            .get_concept_operator();
        let op_code: Cint64 = calc_alg_context
            .ontology_arenas()
            .concept(concept)
            .get_operator_code();
        let op_concepts: Vec<NegLink<ConceptId>> = calc_alg_context
            .ontology_arenas()
            .concept(concept)
            .get_operand_list()
            .to_vec();
        if self.conf_specialized_automate_rules
            && (op_code == CCAQAND || op_code == CCIMPLAQAND || op_code == CCBRANCHAQAND)
        {
            for op in op_concepts {
                if expansion_blocking_critical {
                    break;
                }
                let op_con: ConceptId = op.target;
                let op_con_neg: bool = op.negated;
                expansion_blocking_critical |= self
                    .test_individual_node_concept_backend_cache_neighbour_expansion_blocking_critical(
                        op_con,
                        op_con_neg,
                        nondeterministic,
                        assoc_data,
                        calc_alg_context,
                    );
            }
        } else if !con_negation
            && con_operator.has_partial_operator_code_flag(CCFS_ALL_AQALL_TYPE | CCF_ATMOST)
            || con_negation
                && con_operator.has_partial_operator_code_flag(
                    CCFS_SOME_TYPE | CCF_ATLEAST | CCF_VALUE | CCF_SELF,
                )
        {
            let role: RoleId = calc_alg_context
                .ontology_arenas()
                .concept(concept)
                .get_role();
            // `assocData` arrives as the opaque association handle: the nominal tag
            // of the typed native-ABox association, or the generic association id.
            // A handle with no typed association behind it reproduces the C++
            // `!mBackendCacheHandler ||` disjunct — every matching operator is then
            // critical, which never skips work.
            if assoc_data < 0
                || self.native_association_handle_for_individual(assoc_data) != assoc_data
            {
                expansion_blocking_critical = true;
            } else if self.native_association_completely_propagated(assoc_data) {
                // cpp 26314:
                // if (!mBackendCacheHandler
                //     || !mBackendCacheHandler->hasConceptInAssociatedFullConceptSetLabel(
                //          assocData, FULL_CONCEPT_SET_LABEL, concept, conNegation,
                //          !nondeterministic, calcAlgContext))
                //   expansionBlockingCritical = true;
                //
                // `!nondeterministic` selects the label partition the concept is
                // looked up in. The port also required `!nondeterministic` as a
                // conjunct, so a non-deterministically derived `∀` or automaton
                // state never released the neighbour-expansion block and its
                // operand never crossed a cached edge (m413; docs/HYBRID-CB-HT.md
                // section 18.1).
                if !self.native_has_concept_in_full_concept_set_label(
                    assoc_data,
                    concept,
                    con_negation,
                    !nondeterministic,
                ) {
                    expansion_blocking_critical = true;
                }
            } else {
                // if (!mBackendCacheHandler
                //     || mBackendCacheHandler->hasRoleInAssociatedCompinationRoleSetLabel(
                //          assocData, DETERMINISTIC_COMBINED_NEIGHBOUR_INSTANTIATED_ROLE_SET_LABEL, role, false)
                //     || mBackendCacheHandler->hasRoleInAssociatedCompinationRoleSetLabel(
                //          assocData, NONDETERMINISTIC_COMBINED_NEIGHBOUR_INSTANTIATED_ROLE_SET_LABEL, role, false))
                //   expansionBlockingCritical = true;
                if self.native_has_role_in_combined_neighbour_role_set_label(
                    assoc_data, role, true, false,
                ) || self.native_has_role_in_combined_neighbour_role_set_label(
                    assoc_data, role, false, false,
                ) {
                    expansion_blocking_critical = true;
                }
            }
        }
        expansion_blocking_critical
    }

    /// Port of `CCalculationTableauCompletionTaskHandleAlgorithm::addBlockingCoreConcept`.
    ///
    /// KONCLUDE-PORT-NOTE[api]: `CConceptProcessData::isCoreBlockingConcept` and
    /// `CReapplyConceptLabelSet::addCoreConceptDescriptor` are live. The
    /// `CCoreConceptDescriptor` wrapper is folded to the original `CConceptDescriptor`
    /// id, as in the rest of this port's core-concept linker substrate. The
    /// `CBlockingIndividualNodeLinkedCandidateHash` candidate insertion is live.
    pub fn add_blocking_core_concept(
        &mut self,
        concept_descriptor: ConDescId,
        process_indi: NodeId,
        con_label_set: LabelSetId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        if self.conf_save_core_blocking_concepts_candidates {
            let concept: ConceptId = calc_alg_context
                .process_context()
                .con_desc(concept_descriptor)
                .get_concept();
            let con_data: Cint64 = calc_alg_context
                .ontology_arenas()
                .concept(concept)
                .get_concept_data();
            if con_data != INVALID {
                let is_negated: bool = calc_alg_context
                    .process_context()
                    .con_desc(concept_descriptor)
                    .is_negated();
                let con_pro_data = ConceptProcessDataId::new(con_data);
                let is_core_blocking_concept = calc_alg_context
                    .ontology_arenas()
                    .concept_process_data(con_pro_data)
                    .is_core_blocking_concept(is_negated);
                if is_core_blocking_concept {
                    if !calc_alg_context
                        .process_context()
                        .node(process_indi)
                        .is_nominal_individual_node()
                    {
                        // W6-DEFER[macro]: STATINC(CORECONCEPTSADDEDINDINODELABELSETCOUNT)
                        // W3-DEFER[memory-pool]: taskMemMan = calcAlgContext->getUsedProcessTaskMemoryAllocationManager();
                        calc_alg_context
                            .process_context_mut()
                            .label_set_add_core_concept_descriptor(
                                con_label_set,
                                concept_descriptor,
                            );

                        let blocking_cand_hash =
                            calc_alg_context.blocking_individual_node_linked_candidate_hash(true);
                        let blocking_cand_data =
                            BlockingIndividualNodeLinkedCandidateHash::get_blocking_individual_candidate_data_for_concept_descriptor(
                                calc_alg_context.process_context_mut(),
                                blocking_cand_hash,
                                concept_descriptor,
                                true,
                            );
                        calc_alg_context
                            .process_context_mut()
                            .blocking_indi_node_linked_cand_data_add_blocking_candidate_individual_node(
                                blocking_cand_data,
                                process_indi,
                            );
                    }

                    return true;
                }
            }
        }
        false
    }

    /// Port of `CCalculationTableauCompletionTaskHandleAlgorithm::addIndividualToBlockingUpdateReviewProcessingQueue`.
    pub fn add_individual_to_blocking_update_review_processing_queue(
        &mut self,
        individual: NodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        let sig_block_upd_pro_queue =
            calc_alg_context.get_blocking_update_review_processing_queue(true);
        calc_alg_context
            .process_context_mut()
            .indi_depth_queue_insert(sig_block_upd_pro_queue, individual);
        // W6-DEFER[macro]: STATINC(INDINODESADDEDPROCESSINGQUEUECOUNT)
        true
    }

    /// Port of `CCalculationTableauCompletionTaskHandleAlgorithm::getAppliedANDRuleCount`.
    pub fn get_applied_and_rule_count(&self) -> Cint64 {
        self.applied_and_rule_count
    }

    /// Port of `CCalculationTableauCompletionTaskHandleAlgorithm::getAppliedORRuleCount`.
    pub fn get_applied_or_rule_count(&self) -> Cint64 {
        self.applied_or_rule_count
    }

    /// Port of `CCalculationTableauCompletionTaskHandleAlgorithm::getAppliedSOMERuleCount`.
    pub fn get_applied_some_rule_count(&self) -> Cint64 {
        self.applied_some_rule_count
    }

    /// Port of `CCalculationTableauCompletionTaskHandleAlgorithm::getAppliedATLEASTRuleCount`.
    pub fn get_applied_atleast_rule_count(&self) -> Cint64 {
        self.applied_atleast_rule_count
    }

    /// Port of `CCalculationTableauCompletionTaskHandleAlgorithm::getAppliedALLRuleCount`.
    pub fn get_applied_all_rule_count(&self) -> Cint64 {
        self.applied_all_rule_count
    }

    /// Port of `CCalculationTableauCompletionTaskHandleAlgorithm::getAppliedATMOSTRuleCount`.
    pub fn get_applied_atmost_rule_count(&self) -> Cint64 {
        self.applied_atmost_rule_count
    }

    /// Port of `CCalculationTableauCompletionTaskHandleAlgorithm::getAppliedTotalRuleCount`.
    pub fn get_applied_total_rule_count(&self) -> Cint64 {
        self.applied_total_rule_count
    }
}


/// The blocking candidates of a retained consistency base, by concept: for
/// every `(concept tag, negation)` in the label of a blockable, unpurged base
/// node, the base's blockable, unpurged nodes whose label holds it, with the
/// label-modification and node-switch tags current at the base.
///
/// A class job on the retained base asks the anywhere-blocking hash for the
/// candidates of each initialization concept it meets. The base's hash has no
/// entry for most of them, so the lazy update (`max_valid == 0`) walked every
/// base node id and read its label, once per (job, concept): on ore_ont_7557
/// (119,132 base node ids, 33,520 subjects) this was nearly all of the probe
/// time. Seeding the job's fresh entry from this index (a shared list, no
/// copy) puts it in the state the same lazy update would have left had it run
/// at the base; the update then rechecks the base nodes switched or relabelled
/// since (`max_valid`, the label-modification tag and the node-switch
/// history), as it does for an entry the base itself had built. A key no base
/// label holds has no base candidate.
///
/// The candidate set only orders the blocker search: every candidate is
/// tested by `is_individual_node_blocking` on the current graph, and a node
/// without a blocker is expanded. A different candidate set can change which
/// blocker is found, never a verdict.
#[derive(Default)]
pub struct BlockingBaseIndex {
    /// Largest positive node id of the base.
    pub base_hi: Cint64,
    pub base_node_count: usize,
    pub base_label_set_count: usize,
    pub base_epoch_depth: usize,
    pub label_mod_tag: Cint64,
    pub node_switch_tag: Cint64,
    /// Per `(concept tag, negation)`, the candidate entries `(-id, node)` in
    /// ascending key order (the order of the candidate map), shared by every
    /// class job.
    pub by_key: crate::fxhash::FxHashMap<(Cint64, bool), std::sync::Arc<Vec<(Cint64, NodeId)>>>,
    /// Set once the first class job has swept the base ids for satisfiable
    /// cache writes (`cache_satisfiable_individual_nodes`, u21).
    pub base_cache_swept: std::sync::atomic::AtomicBool,
    /// Smallest node id of the base.
    pub base_lo: Cint64,
    /// By node id minus `base_lo`: the direct block of this base node, once a
    /// job has tested it on data that are those of the base
    /// (`ht_refuse_invalid_blocks`, u19).
    pub valid_blocks: Vec<std::sync::OnceLock<ValidBaseBlock>>,
    /// The base nodes that each node id blocks directly.
    pub blocked_by: crate::fxhash::FxHashMap<Cint64, Vec<NodeId>>,
    pub owners: super::super::process::context::BaseSatelliteOwners,
}

/// A direct block of the retained base that holds in it.
#[derive(Clone, Copy)]
pub struct ValidBaseBlock {
    pub node: NodeId,
    pub blocker_id: Cint64,
    pub parent_id: Cint64,
}

impl BlockingBaseIndex {
    pub fn valid_block_slot(&self, id: Cint64) -> Option<&std::sync::OnceLock<ValidBaseBlock>> {
        usize::try_from(id - self.base_lo).ok().and_then(|ix| self.valid_blocks.get(ix))
    }
}

impl super::algorithm::CompletionTaskHandleAlgorithm {
    /// Build [`BlockingBaseIndex`] from the current graph (called at the
    /// retained consistency base, before the first class job).
    pub fn build_blocking_base_index(
        &self,
        calc_alg_context: &CalculationAlgorithmContextBase,
    ) -> BlockingBaseIndex {
        let pc = calc_alg_context.process_context();
        let onto = calc_alg_context.ontology_arenas();
        let vector = calc_alg_context.processing_data_box().individual_process_node_vector();
        let hi = vector.get_item_max_index();
        let mut lists: crate::fxhash::FxHashMap<(Cint64, bool), Vec<(Cint64, NodeId)>> =
            Default::default();
        // Descending ids: ascending keys `-id`, the order of the candidate map.
        let mut id = hi;
        while id >= 1 {
            let node = vector.get_data(id);
            id -= 1;
            if node.is_none() || node.index() >= pc.node_count() {
                continue;
            }
            let n = pc.node(node);
            if !n.is_blockable_individual() || n.has_purged_blocked_processing_restriction_flags() {
                continue;
            }
            let ls = n.use_reapply_con_label_set;
            if ls.is_none() {
                continue;
            }
            let node_id = n.individual_node_id();
            let label = pc.label_set(ls);
            let mut it = label.get_concept_label_set_iterator_in_context(pc, true, false, false);
            while it.has_next() {
                let cd: ConDescId = it.next(true, pc);
                if cd.is_none() {
                    break;
                }
                let concept = pc.con_desc(cd).get_concept();
                let negated = pc.con_desc(cd).is_negated();
                // `has_concept_in_context` is the containment the scan uses.
                if !label.has_concept_in_context(pc, onto, concept, negated) {
                    continue;
                }
                let list = lists.entry((onto.concept(concept).get_concept_tag(), negated)).or_default();
                if list.last().map(|&(key, _)| key) != Some(-node_id) {
                    list.push((-node_id, node));
                }
            }
        }
        let lo = vector.get_item_min_index();
        let mut blocked_by: crate::fxhash::FxHashMap<Cint64, Vec<NodeId>> = Default::default();
        for id in lo..=hi {
            let node = vector.get_data(id);
            if node.is_none() || node.index() >= pc.node_count() {
                continue;
            }
            let n = pc.node(node);
            let blocker = n.blocker_individual_node();
            if n.has_partial_processing_restriction_flags(IndividualProcessNode::PRF_DIRECTBLOCKED)
                && blocker.is_some()
            {
                blocked_by.entry(pc.node(blocker).individual_node_id()).or_default().push(node);
            }
        }
        BlockingBaseIndex {
            base_lo: lo,
            valid_blocks: std::iter::repeat_with(Default::default)
                .take(usize::try_from(hi - lo + 1).unwrap_or(0))
                .collect(),
            blocked_by,
            owners: pc.satellite_owners(),
            base_hi: hi.max(0),
            base_node_count: pc.node_count(),
            base_label_set_count: pc.label_set_count(),
            base_epoch_depth: pc.branch_epoch_depth(),
            label_mod_tag: pc.used_process_tagger().get_current_concept_label_set_modification_tag(),
            node_switch_tag: pc.used_process_tagger().get_current_node_switch_tag(),
            by_key: lists.into_iter().map(|(k, v)| (k, std::sync::Arc::new(v))).collect(),
            base_cache_swept: std::sync::atomic::AtomicBool::new(false),
        }
    }

    /// Seed a fresh candidate entry of a class job from the base index (see
    /// [`BlockingBaseIndex`]). No-op without an index, for a non-fresh entry,
    /// or for a node of the base itself; a key no base label holds seeds an
    /// empty base list.
    fn seed_blocking_candidates_from_base_index(
        &mut self,
        data: super::super::process::blocking_hash::BlockingIndividualNodeCandidateDataId,
        initialization_concept_des: ConDescId,
        testing_indi_id: Cint64,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        let Some(index) = self.blocking_base_index.clone() else {
            return;
        };
        if testing_indi_id <= index.base_hi {
            return;
        }
        {
            let d = calc_alg_context.process_context().blocking_indi_node_cand_data(data);
            if d.get_max_valid_individual_id() != 0
                || d.get_node_switch_tag() != 0
                || !d.candidate_indi_map.is_empty()
                || d.shared_candidates.is_some()
            {
                return;
            }
        }
        let key = {
            let d = calc_alg_context.process_context().con_desc(initialization_concept_des);
            (
                calc_alg_context.ontology_arenas().concept(d.get_concept()).get_concept_tag(),
                d.is_negated(),
            )
        };
        static EMPTY: std::sync::OnceLock<std::sync::Arc<Vec<(Cint64, NodeId)>>> =
            std::sync::OnceLock::new();
        let list = index
            .by_key
            .get(&key)
            .unwrap_or_else(|| EMPTY.get_or_init(|| std::sync::Arc::new(Vec::new())));
        // The base's node ids name the same elements in every job (a job
        // allocates above the base); the iteration resolves each candidate to
        // its up-to-date node and drops purged or unblockable ones, as for
        // any candidate the lazy update inserted earlier.
        let d = calc_alg_context.process_context_mut().blocking_indi_node_cand_data_mut(data);
        d.shared_candidates = Some(std::sync::Arc::clone(list));
        d.shared_removed.clear();
        d.set_max_valid_individual_id(index.base_hi);
        d.update_concept_label_set_modification_tag(index.label_mod_tag);
        d.update_node_switch_tag(index.node_switch_tag);
    }
}
