//! `saturation::s06` — Successor ALL / FUNCTIONAL extension propagation
//! (saturation port unit #6 of 12; manifest `03-saturation-calc.md`, "PU-SAT-6").
//!
//! Faithful port of Konclude
//! `Source/Reasoner/Kernel/Algorithm/CCalculationTableauApproximationSaturationTaskHandleAlgorithm.cpp`,
//! the **group F part 1** methods: the `update*ALL/FUNCTIONAL*` successor- and
//! predecessor-extension propagation routines plus the backward-propagation-link
//! installer. (The group-G cardinality-merging methods that physically interleave
//! in the same cpp span — `getInverseRole` 1175, `createAncestorSuccessorMergingExtension`
//! 1202, the `isLinkedIndividualSuccessorNodeMergingSubset` / `isSuccessorCreationRoleMergingSubset`
//! / `isIndividualNodeLabelMergingSubset` / `deactivateSubsetMergeableSuccessorLinks`
//! predicates 1335–1473 — belong to PU-SAT-8 and are NOT ported here.)
//!
//! Methods (cpp order, with the `CIndividualSaturationProcessNode*&` self-node and
//! the trailing `CCalculationAlgorithmContextBase*` elided):
//!   * `getSucessorExtensionData`                              [908–915]
//!   * `initializeSuccessorALLConceptsExtensions`             [919–941]
//!   * `updateSuccessorRoleALLConceptsExtensions(succData)`   [943–1014]
//!   * `installSuccessorPredecessorRoleFunctionalityConceptsExtension` [1018–1044]
//!   * `updateSuccessorRoleFUNCTIONALConceptsExtensions(role)`         [1047–1061]
//!   * `updateSuccessorRoleQualifiedFUNCTIONALConceptsExtensions(qual)` [1064–1075]
//!   * `updatePredecessorRoleFUNCTIONALConceptsExtensions(role)`        [1079–1103]
//!   * `updatePredecessorRoleFUNCTIONALConceptsExtensions(succData,link)` [1113–1143]
//!   * `updateSuccessorRoleFUNCTIONALConceptsExtensions(succData)`      [1514–1683]
//!   * `updateSuccessorRoleQualifiedFUNCTIONALConceptsExtensions(qual,succData)` [1690–1825]
//!   * `updateSuccessorRoleALLConceptsExtensions(role)`       [1831–1850]
//!   * `updateSuccessorALLConceptsExtensions`                 [1852–1966]
//!   * `installBackwardPropagationLink`                       [1974–2016]
//!
//! KONCLUDE-PORT-NOTE[ownership]: each is a member of
//! `CCalculationTableauApproximationSaturationTaskHandleAlgorithm`, so it becomes
//! `&mut self` plus the threaded per-thread context. The saturation algorithm's
//! methods take the SHARED `CCalculationAlgorithmContextBase*` (header lines
//! 235–307), so the port threads `calc_alg_context: &mut CalculationAlgorithmContextBase`
//! — the same context type the completion layer uses. A `CIndividualSaturationProcessNode*&`
//! out/in-out reference becomes `&mut SatNodeId`; a plain `CIndividualSaturationProcessNode*`
//! value becomes `SatNodeId`; `CRole*` becomes `RoleId`.
//!
//! KONCLUDE-PORT-NOTE[overload]: C++ overloads (Rust cannot) are disambiguated by
//! a `_for_succ_data` suffix on the worker overload that takes the resolved
//! `CLinkedRoleSaturationSuccessorData*` (the short, role-keyed dispatcher keeps
//! the plain name and calls the worker). This mirrors the completion-layer
//! `_by_id` overload-split convention (PORT.md, W3 reconcile notes).
//!
//! Deferral landscape. This whole unit sits on top of the **successor-extension
//! satellite tower**, a Process-layer subsystem that is NOT yet ported (it has no
//! Rust struct anywhere in the tree — only marker references in `process::stubs`
//! and the manifests). Concretely, every body immediately dereferences one or more
//! of:
//!   * `CSaturationIndividualNodeSuccessorExtensionData` (`sat_node->getSuccessorExtensionData`)
//!     and its `...ALLConceptsExtensionData` / `...FUNCTIONALConceptsExtensionData` faces;
//!   * `CLinkedRoleSaturationSuccessorHash` / `CLinkedRoleSaturationSuccessorData` /
//!     `CSaturationSuccessorData` (the per-role linked-successor chains + node-data maps);
//!   * `CSaturationSuccessorExtensionData` / `CSaturationSuccessorALLConceptExtensionData` /
//!     `CSaturationSuccessorFUNCTIONALConceptExtensionData` / `CSaturationPredecessorFUNCTIONALConceptExtensionData`;
//!   * `CRoleBackwardSaturationPropagationHash` / `CRoleBackwardSaturationPropagationHashData` /
//!     `CBackwardSaturationPropagationLink` / `CBackwardSaturationPropagationReapplyDescriptor`;
//!   * `CSaturationIndividualNodeExtensionResolveData` / `CIndividualSaturationSuccessorLinkDataLinker` /
//!     `CSaturationSuccessorConceptExtensionMap`;
//!   * `CConceptSaturationDescriptor` / `CReapplyConceptSaturationLabelSet` / `CRoleSaturationProcessLinker`;
//! and on sibling methods owned by OTHER saturation units (PU-SAT-7/8/10/11):
//! `createAncestorSuccessorMergingExtension`, `deactivateSubsetMergeableSuccessorLinks`,
//! `collectResolveIndividualExtendableConceptMap`, `getResolvedIndividualNodeExtension`,
//! `getResolvedIndividualNodeExtensionSuccessor`, `addNewLinkedExtensionProcessingRole`,
//! `addConceptFilteredToIndividual`, `applyBackwardPropagationConcepts`,
//! `addSuccessorExtensionToProcessingQueue`, the `create*/release*` pool helpers,
//! and the status-flag/nominal/cardinality propagators (`updateIndirectAddingIndividualStatusFlags`,
//! `updateAddingSuccessorConnectedNominal`, `updateMaxCardinalityCandidates`).
//!
//! Following the porting convention (PORT.md W3 keystone precedent, mirrored by
//! `completion::u17`): each method below carries the faithful name + signature +
//! context threading, and a `// W6-DEFER[api]` body that transcribes the C++
//! control flow structurally so a later wave fills it without re-reading the
//! source. The unported satellite/sibling types appear as opaque `Cint64`
//! (`INVALID` == the C++ `nullptr`). Logic is documented, never silently dropped.
//! A few queue-flag helpers are substrate-portable now that the linked-role
//! successor and role-backward-propagation hashes have typed arenas; the deeper
//! successor-extension-data workers remain deferred.

#![allow(dead_code)]
#![allow(unused_variables)]

use super::super::completion::context::CalculationAlgorithmContextBase;
use super::super::model::substrate::Cint64;
use super::super::model::{ConceptId, RoleId};
use super::super::process::SatNodeId;
use super::satellites::{
    BackwardSaturationPropagationLink, BackwardSaturationPropagationLinkId,
    LinkedRoleSaturationSuccessorDataId, RoleBackwardSaturationPropagationHashData,
    RoleBackwardSaturationPropagationHashId, RoleSaturationProcessLinker,
    RoleSaturationProcessLinkerId, SaturationConceptExtensionMapId, SaturationSuccessorDataId,
    SaturationSuccessorExtensionDataId,
};

impl super::algorithm::SaturationTaskHandleAlgorithm {
    // =======================================================================
    // Successor-extension-data lazy getter (cpp 908–915).
    // =======================================================================

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::getSucessorExtensionData`.
    /// cpp 908–915. (C++ spelling `getSucessor...` with a single `c` preserved.)
    ///
    /// Lazily allocates and initialises the `CSaturationSuccessorExtensionData`
    /// hanging off a `CLinkedRoleSaturationSuccessorData` (when `create`), and
    /// returns it.
    ///
    /// Returns the extension-data handle (`INVALID` == `nullptr`).
    pub fn get_sucessor_extension_data(
        &mut self,
        succ_data: LinkedRoleSaturationSuccessorDataId,
        create: bool,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> SaturationSuccessorExtensionDataId {
        calc_alg_context
            .process_context_mut()
            .linked_role_successor_extension_data(succ_data, create)
    }

    // =======================================================================
    // Successor ALL-concepts extension propagation (cpp 919–1014, 1831–1966).
    // =======================================================================

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::initializeSuccessorALLConceptsExtensions`.
    /// cpp 919–941.
    ///
    /// Seeds the node's ALL-concepts successor-extension data: for every per-role
    /// linked-successor chain that has a backward-propagation reapply linker, clears
    /// its queued flag and runs `updateSuccessorRoleALLConceptsExtensions` over it.
    pub fn initialize_successor_all_concepts_extensions(
        &mut self,
        indi_proc_sat_node: &mut SatNodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        let succ_ext = calc_alg_context
            .process_context_mut()
            .sat_node_ext_successor_extension_data(*indi_proc_sat_node, true);
        calc_alg_context
            .process_context_mut()
            .sat_successor_extension_all_concepts_extension_data(succ_ext, true);

        let linked_succ_hash = calc_alg_context
            .process_context_mut()
            .sat_node_ext_linked_role_successor_hash(*indi_proc_sat_node, false);
        let backward_prop_hash = calc_alg_context
            .process_context_mut()
            .sat_node_role_backward_propagation_hash(*indi_proc_sat_node, false);
        if linked_succ_hash.is_some() && backward_prop_hash.is_some() {
            let mut role_succ_pairs: Vec<_> = calc_alg_context
                .process_context()
                .linked_role_sat_succ_hash(linked_succ_hash)
                .get_linked_role_successor_hash()
                .iter()
                .map(|(role, succ_data)| (*role, *succ_data))
                .collect();
            if !super::algorithm::preserve_native_successor_iteration() {
                role_succ_pairs.sort_by_key(|(role, _)| {
                    super::algorithm::successor_iteration_key(0x0601, role.index() as u64)
                });
            }
            for (role, succ_data) in role_succ_pairs {
                let back_prop_data = calc_alg_context
                    .process_context()
                    .role_backward_sat_prop_hash(backward_prop_hash)
                    .get_role_backward_propagation_data_hash()
                    .get(&role)
                    .cloned();
                if let Some(back_prop_data) = back_prop_data {
                    if back_prop_data.has_reapply() {
                        if let Some(data) = calc_alg_context
                            .process_context_mut()
                            .role_backward_sat_prop_hash_mut(backward_prop_hash)
                            .get_role_backward_propagation_data_hash_mut()
                            .get_mut(&role)
                        {
                            data.role_all_concepts_processing_queued = false;
                        }
                        self.update_successor_role_all_concepts_extensions_for_succ_data(
                            indi_proc_sat_node,
                            role,
                            succ_data,
                            back_prop_data,
                            calc_alg_context,
                        );
                    }
                }
            }
        }
    }

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::updateSuccessorRoleALLConceptsExtensions`
    /// (the `CLinkedRoleSaturationSuccessorData* succData` + `CRoleBackwardSaturationPropagationHashData&` worker overload).
    /// cpp 943–1014. [overload] `_for_succ_data` suffix.
    ///
    /// For one role's linked-successor chain, walks the (incrementally tracked)
    /// link linkers and the backward-propagation reapply descriptors, adding the
    /// required successor cardinality and the propagated ALL-concept operands into
    /// the per-(successor,creation-role) ALL-concept extension data, queuing
    /// extension processing for any that changed; finally advances the
    /// last-examined link / reapply-descriptor watermarks.
    pub fn update_successor_role_all_concepts_extensions_for_succ_data(
        &mut self,
        indi_proc_sat_node: &mut SatNodeId,
        role: RoleId,
        succ_data: LinkedRoleSaturationSuccessorDataId,
        backward_prop_data: RoleBackwardSaturationPropagationHashData,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        if succ_data.is_none() || !backward_prop_data.has_reapply() {
            return;
        }
        let succ_ext = calc_alg_context
            .process_context_mut()
            .sat_node_ext_successor_extension_data(*indi_proc_sat_node, true);
        let all_ext = calc_alg_context
            .process_context_mut()
            .sat_successor_extension_all_concepts_extension_data(succ_ext, true);

        let sat_succ_ext_data = self.get_sucessor_extension_data(succ_data, true, calc_alg_context);
        let last_examined_link_linker = calc_alg_context
            .process_context()
            .sat_succ_ext_data(sat_succ_ext_data)
            .get_last_examined_link_linker();
        let last_examined_all_con_rea_des = calc_alg_context
            .process_context()
            .sat_succ_ext_data(sat_succ_ext_data)
            .get_last_examined_all_concept_reapply_descriptor();
        let last_link = calc_alg_context
            .process_context()
            .linked_role_sat_succ_data(succ_data)
            .get_last_successor_link_data();
        // w6: the transitions in the shared set, all of them (for links not
        // examined before) and those added since the last examination.
        let last_examined_reapply_set = calc_alg_context
            .process_context()
            .sat_succ_ext_data(sat_succ_ext_data)
            .last_examined_reapply_set;
        let reapply_set = backward_prop_data.reapply_set;
        let reapply_set_updated = reapply_set != last_examined_reapply_set;
        let mut set_all_descriptors: Option<Vec<super::satellites::ConceptSaturationDescriptorId>> = None;
        let set_new_descriptors: Vec<super::satellites::ConceptSaturationDescriptorId> = if reapply_set_updated
            && calc_alg_context.process_context().sat_lane.mode < 3
        {
            calc_alg_context
                .process_context_mut()
                .sat_lane_new_descriptors(reapply_set, last_examined_reapply_set)
        } else {
            Vec::new()
        };

        let chain_updated = last_examined_all_con_rea_des != backward_prop_data.reapply_linker;
        let all_con_updated = chain_updated || reapply_set_updated;
        let mut continue_iterate_links = all_con_updated;
        let mut iterate_full_all_con_rea_des = false;
        if last_examined_link_linker != last_link {
            continue_iterate_links = true;
            iterate_full_all_con_rea_des = true;
        }

        let mut link_linker_it = last_link;
        while link_linker_it.is_some() && continue_iterate_links {
            let (
                value_nominal_connection,
                succ_indi_node,
                creation_role_counts,
                next_link,
            ) = {
                let link_ref = calc_alg_context
                    .process_context()
                    .sat_succ_data(link_linker_it);
                (
                    link_ref.value_nominal_connection,
                    link_ref.get_successor_individual_node(),
                    calc_alg_context
                        .process_context()
                        .creation_roles_with_counts(link_ref.creation_role_linker),
                    link_ref.get_next(),
                )
            };
            if !value_nominal_connection {
                // Keep walking deactivated links (matching Konclude's incremental
                // `last_examined_link_linker` invariant: an extension target may
                // already sit below `last_examined_link_linker`, so updating the
                // base `(succ_indi_node, creation_role)` extension accumulator
                // propagates new `∀` fillers to `last_resolved_indi_node`), while
                // deduplicating each creation role and passing ONLY that creation
                // role's own cardinality so sibling/super-role counts never bleed.
                let mut distinct_role_counts: smallvec::SmallVec<[(RoleId, Cint64); 4]> =
                    smallvec::SmallVec::new();
                for (creation_role_linker_it, role_succ_count) in creation_role_counts {
                    let creation_role = creation_role_linker_it.target;
                    if let Some((_, existing_count)) = distinct_role_counts
                        .iter_mut()
                        .find(|(r, _)| *r == creation_role)
                    {
                        if role_succ_count > *existing_count {
                            *existing_count = role_succ_count;
                        }
                    } else {
                        distinct_role_counts.push((creation_role, role_succ_count));
                    }
                }
                for (creation_role, role_succ_count) in distinct_role_counts {
                    let linked_succ_indi_all_ext = calc_alg_context
                        .process_context_mut()
                        .sat_all_linked_successor_individual_concepts_extension_data(
                            all_ext,
                            succ_indi_node,
                            true,
                        );
                    let all_con_succ_ext_data = calc_alg_context
                        .process_context_mut()
                        .sat_role_successor_all_concept_extension_data(
                            linked_succ_indi_all_ext,
                            creation_role,
                            true,
                        );

                    // Use this creation role's own required cardinality rather
                    // than the super-role bucket's shared `succ_count`, so a
                    // super-role or sibling sub-role count never bleeds onto
                    // `creation_role`.
                    let mut concepts_for_succ_indi_node_modified = calc_alg_context
                        .process_context_mut()
                        .sat_successor_all_concept_ext_data_mut(all_con_succ_ext_data)
                        .add_required_successor_cardinality(role_succ_count);

                    // (an unchanged chain has nothing new for a link
                    // examined before)
                    let mut continue_iterate_all_reap_con_des =
                        iterate_full_all_con_rea_des || chain_updated;
                    let mut back_reapply_it = backward_prop_data.reapply_linker;
                    while back_reapply_it.is_some() && continue_iterate_all_reap_con_des {
                        let reapply_con_des = calc_alg_context
                            .process_context()
                            .backward_sat_prop_reapply_desc(back_reapply_it)
                            .get_reapply_concept_saturation_descriptor();
                        let (concept, concept_negation) = {
                            let con_des = calc_alg_context
                                .process_context()
                                .con_sat_desc(reapply_con_des);
                            (con_des.get_concept(), con_des.get_negation())
                        };
                        concepts_for_succ_indi_node_modified |= self
                            .add_successor_extensions_all_concept(
                                indi_proc_sat_node,
                                concept,
                                concept_negation,
                                all_con_succ_ext_data,
                                calc_alg_context,
                            );
                        if self.w4_bounce && role_succ_count >= 1 {
                            self.w4_collect_bounce(
                                concept,
                                concept_negation,
                                creation_role,
                                calc_alg_context,
                            );
                        }

                        back_reapply_it = calc_alg_context
                            .process_context()
                            .backward_sat_prop_reapply_desc(back_reapply_it)
                            .get_next();
                        if back_reapply_it == last_examined_all_con_rea_des
                            && !iterate_full_all_con_rea_des
                        {
                            continue_iterate_all_reap_con_des = false;
                        }
                    }
                    if reapply_set != 0
                        && calc_alg_context.process_context().sat_lane.mode >= 3
                    {
                        let part = if iterate_full_all_con_rea_des {
                            reapply_set
                        } else {
                            calc_alg_context
                                .process_context_mut()
                                .sat_lane
                                .sets
                                .difference(reapply_set, last_examined_reapply_set)
                        };
                        concepts_for_succ_indi_node_modified |=
                            self.lane_extend_successor(part, all_con_succ_ext_data, calc_alg_context);
                    } else if reapply_set != 0 {
                        let descriptors: &[super::satellites::ConceptSaturationDescriptorId] = if iterate_full_all_con_rea_des
                        {
                            &*set_all_descriptors.get_or_insert_with(|| {
                                calc_alg_context
                                    .process_context()
                                    .sat_lane_set_descriptors(reapply_set)
                            })
                        } else {
                            &set_new_descriptors
                        };
                        for &con_des in descriptors {
                            let concept = calc_alg_context
                                .process_context()
                                .con_sat_desc(con_des)
                                .get_concept();
                            concepts_for_succ_indi_node_modified |= self
                                .add_successor_extensions_all_concept(
                                    indi_proc_sat_node,
                                    concept,
                                    false,
                                    all_con_succ_ext_data,
                                    calc_alg_context,
                                );
                            if self.w4_bounce && role_succ_count >= 1 {
                                self.w4_collect_bounce(
                                    concept,
                                    false,
                                    creation_role,
                                    calc_alg_context,
                                );
                            }
                        }
                    }

                    if concepts_for_succ_indi_node_modified
                        && !calc_alg_context
                            .process_context()
                            .sat_successor_all_concept_ext_data(all_con_succ_ext_data)
                            .is_extension_processing_queued()
                    {
                        let old_head = calc_alg_context
                            .process_context()
                            .sat_indi_node_all_concept_ext_data(all_ext)
                            .get_extension_process_data_linker();
                        calc_alg_context
                            .process_context_mut()
                            .sat_successor_all_concept_ext_data_mut(all_con_succ_ext_data)
                            .next = old_head;
                        calc_alg_context
                            .process_context_mut()
                            .sat_successor_all_concept_ext_data_mut(all_con_succ_ext_data)
                            .set_extension_processing_queued(true);
                        calc_alg_context
                            .process_context_mut()
                            .sat_indi_node_all_concept_ext_data_mut(all_ext)
                            .add_extension_process_data(all_con_succ_ext_data);
                    }
                }
            }

            link_linker_it = next_link;
            if link_linker_it == last_examined_link_linker {
                if !all_con_updated {
                    continue_iterate_links = false;
                } else {
                    iterate_full_all_con_rea_des = false;
                }
            }
        }
        calc_alg_context
            .process_context_mut()
            .sat_succ_ext_data_mut(sat_succ_ext_data)
            .set_last_examined_link_linker(last_link)
            .set_last_examined_all_concept_reapply_descriptor(backward_prop_data.reapply_linker)
            .last_examined_reapply_set = reapply_set;
        let _ = role;
        if !self.w4_bounce_pending.is_empty() {
            let pending = std::mem::take(&mut self.w4_bounce_pending);
            for &(concept, negated) in &pending {
                self.w4_bounce_offered += 1;
                self.add_concept_filtered_to_individual_update_copy(
                    concept,
                    negated,
                    indi_proc_sat_node,
                    true,
                    calc_alg_context,
                );
            }
            let mut pending = pending;
            pending.clear();
            self.w4_bounce_pending = pending;
        }
    }

    /// w4 (`KM_SAT_W4_BOUNCE`). `concept` is a universal restriction of the
    /// processed node `x` over a super-role of `creation_role`, about to be
    /// pushed to a successor `y` that exists with cardinality >= 1. Whatever
    /// its operands contain as a universal restriction over a super-role of the
    /// inverse of `creation_role` holds for `x` itself, because `x` is such a
    /// neighbour of `y`. The engine derives exactly these concepts later: the
    /// operands are inserted into the copied successor with the same filtered
    /// unfolding (s11 `add_concept_filtered_to_individual_label_set`), the ALL
    /// rule there (s04 `apply_all_rule`) sends the operands of each such
    /// restriction along the backward link that s06 installs for every negated
    /// super-role of the creation role. Adding them here, before the successor
    /// is resolved, only changes when they arrive.
    fn w4_collect_bounce(
        &mut self,
        concept: ConceptId,
        concept_negation: bool,
        creation_role: RoleId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        use super::super::model::op::{
            CCALL, CCAND, CCAQALL, CCAQAND, CCBRANCHALL, CCBRANCHAQALL, CCBRANCHAQAND, CCIMPLALL,
            CCIMPLAQALL, CCIMPLAQAND,
        };
        if concept_negation {
            return;
        }
        let onto = calc_alg_context.ontology_arenas();
        let code = onto.concept(concept).get_operator_code();
        if !matches!(
            code,
            CCALL | CCAQALL | CCIMPLALL | CCBRANCHALL | CCBRANCHAQALL | CCIMPLAQALL
        ) {
            return;
        }
        let operands: smallvec::SmallVec<[super::super::model::substrate::NegLink<ConceptId>; 4]> =
            onto.concept(concept).get_operand_list().iter().copied().collect();
        for operand in operands {
            let key = (operand.target.raw, operand.negated, creation_role.raw);
            let targets = if let Some(found) = self.w4_bounce_memo.get(&key) {
                std::sync::Arc::clone(found)
            } else {
                let inverse_supers: smallvec::SmallVec<[RoleId; 8]> =
                    Self::saturation_indirect_super_roles(creation_role, calc_alg_context)
                        .into_iter()
                        .filter(|link| link.negated)
                        .map(|link| link.target)
                        .collect();
                let onto = calc_alg_context.ontology_arenas();
                let mut out: Vec<(ConceptId, bool)> = Vec::new();
                let mut seen: crate::fxhash::FxHashSet<(Cint64, bool)> = Default::default();
                let mut stack: Vec<(ConceptId, bool)> = vec![(operand.target, operand.negated)];
                while let Some((current, negated)) = stack.pop() {
                    if current.is_none()
                        || current.index() >= onto.concept_count() as usize
                        || !seen.insert((current.raw, negated))
                    {
                        continue;
                    }
                    if negated {
                        continue;
                    }
                    let current_code = onto.concept(current).get_operator_code();
                    if matches!(current_code, CCAND | CCAQAND | CCIMPLAQAND | CCBRANCHAQAND) {
                        for link in onto.concept(current).get_operand_list() {
                            stack.push((link.target, link.negated));
                        }
                    } else if matches!(
                        current_code,
                        CCALL | CCAQALL | CCIMPLALL | CCBRANCHALL | CCBRANCHAQALL | CCIMPLAQALL
                    ) && inverse_supers.contains(&onto.concept(current).get_role())
                    {
                        for link in onto.concept(current).get_operand_list() {
                            if !out.contains(&(link.target, link.negated)) {
                                out.push((link.target, link.negated));
                            }
                        }
                    }
                }
                let targets: std::sync::Arc<[(ConceptId, bool)]> = out.into();
                self.w4_bounce_memo.insert(key, std::sync::Arc::clone(&targets));
                targets
            };
            for &target in targets.iter() {
                self.w4_bounce_pending.push(target);
            }
        }
    }

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::updateSuccessorRoleALLConceptsExtensions`
    /// (the role-keyed dispatcher overload). cpp 1831–1850.
    ///
    /// Looks up the role's linked-successor data and its backward-propagation
    /// reapply linker; if present, clears the queued flags and delegates to the
    /// `_for_succ_data` worker.
    pub fn update_successor_role_all_concepts_extensions(
        &mut self,
        indi_proc_sat_node: &mut SatNodeId,
        role: RoleId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        let linked_succ_hash = calc_alg_context
            .process_context_mut()
            .sat_node_ext_linked_role_successor_hash(*indi_proc_sat_node, false);
        if linked_succ_hash.is_some() {
            let succ_data = calc_alg_context
                .process_context()
                .linked_role_sat_succ_hash(linked_succ_hash)
                .get_linked_role_successor_data(role);
            if succ_data.is_some() {
                calc_alg_context
                    .process_context_mut()
                    .linked_role_sat_succ_data_mut(succ_data)
                    .role_all_concepts_processing_queued = false;
                let backward_prop_hash = calc_alg_context
                    .process_context_mut()
                    .sat_node_role_backward_propagation_hash(*indi_proc_sat_node, false);
                if backward_prop_hash.is_some() {
                    let back_prop_data = calc_alg_context
                        .process_context()
                        .role_backward_sat_prop_hash(backward_prop_hash)
                        .get_role_backward_propagation_data_hash()
                        .get(&role)
                        .cloned();
                    if let Some(back_prop_data) = back_prop_data {
                        if back_prop_data.has_reapply() {
                            if let Some(data) = calc_alg_context
                                .process_context_mut()
                                .role_backward_sat_prop_hash_mut(backward_prop_hash)
                                .get_role_backward_propagation_data_hash_mut()
                                .get_mut(&role)
                            {
                                data.role_all_concepts_processing_queued = false;
                            }
                            self.update_successor_role_all_concepts_extensions_for_succ_data(
                                indi_proc_sat_node,
                                role,
                                succ_data,
                                back_prop_data,
                                calc_alg_context,
                            );
                        }
                    }
                }
            }
        }
    }

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::updateSuccessorALLConceptsExtensions`.
    /// cpp 1852–1966.
    ///
    /// Drains the node's queued ALL-concept successor-extension worklist: for each
    /// queued `CSaturationSuccessorALLConceptExtensionData`, resolves the (possibly
    /// merged/extended) successor node for its concept-extension map, and when the
    /// resolved node or the required successor cardinality changed, rewires the
    /// per-(super-role) linked-successor connections (deactivating the old, adding
    /// the new, installing a backward-propagation link on negated super-roles),
    /// propagates status flags / connected nominals / cardinality candidates, and
    /// advances the per-extension watermarks. Returns whether anything updated.
    pub fn update_successor_all_concepts_extensions(
        &mut self,
        indi_proc_sat_node: &mut SatNodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        let mut updated = false;
        let linked_succ_hash = calc_alg_context
            .process_context_mut()
            .sat_node_ext_linked_role_successor_hash(*indi_proc_sat_node, false);
        if linked_succ_hash.is_none() {
            return false;
        }
        let succ_ext = calc_alg_context
            .process_context_mut()
            .sat_node_ext_successor_extension_data(*indi_proc_sat_node, false);
        if succ_ext.is_none() {
            return false;
        }
        let all_ext = calc_alg_context
            .process_context_mut()
            .sat_successor_extension_all_concepts_extension_data(succ_ext, false);
        if all_ext.is_none() {
            return false;
        }

        while calc_alg_context
            .process_context()
            .sat_indi_node_all_concept_ext_data(all_ext)
            .has_extension_process_data()
        {
            let sat_suc_all_con_ext_data = calc_alg_context
                .process_context()
                .sat_indi_node_all_concept_ext_data(all_ext)
                .get_extension_process_data_linker();
            let next = calc_alg_context
                .process_context()
                .sat_successor_all_concept_ext_data(sat_suc_all_con_ext_data)
                .next;
            calc_alg_context
                .process_context_mut()
                .sat_indi_node_all_concept_ext_data_mut(all_ext)
                .extension_process_linker = next;
            calc_alg_context
                .process_context_mut()
                .sat_successor_all_concept_ext_data_mut(sat_suc_all_con_ext_data)
                .clear_next()
                .set_extension_processing_queued(false);

            let (
                sat_suc_con_ext_map,
                indi_node,
                role,
                mut last_resolved_indi_node,
                last_succ_card,
                required_succ_card,
                concepts_updated,
            ) = {
                let ext_ref = calc_alg_context
                    .process_context()
                    .sat_successor_all_concept_ext_data(sat_suc_all_con_ext_data);
                (
                    ext_ref.get_successor_concept_extension_map(),
                    ext_ref.get_individual_node(),
                    ext_ref.get_role(),
                    ext_ref.get_last_resolved_individual_node(),
                    ext_ref.get_last_connected_successor_cardinality(),
                    ext_ref.get_required_successor_cardinality(),
                    ext_ref.has_concepts_updated_flag(),
                )
            };
            if last_resolved_indi_node.is_none() {
                last_resolved_indi_node = indi_node;
            }

            let mut only_successor_cardinality_updated = true;
            let mut resolved_indi_node = last_resolved_indi_node;
            if concepts_updated {
                let w4_started = self.w4_census.then(std::time::Instant::now);
                resolved_indi_node = self.get_resolved_individual_node_extension_successor(
                    indi_node,
                    sat_suc_con_ext_map,
                    calc_alg_context,
                );
                if last_resolved_indi_node != resolved_indi_node {
                    only_successor_cardinality_updated = false;
                }
                if let Some(started) = w4_started {
                    self.w4_ns_resolve += started.elapsed().as_nanos() as u64;
                    self.w4_resolve_calls += 1;
                    self.w4_resolve_map_entries += calc_alg_context
                        .process_context()
                        .sat_successor_concept_extension_map(sat_suc_con_ext_map)
                        .concept_extension_map
                        .len() as u64;
                    if last_resolved_indi_node != resolved_indi_node {
                        self.w4_resolve_changed += 1;
                        if last_resolved_indi_node != indi_node {
                            self.w4_resolve_superseded += 1;
                        }
                    }
                    self.w4_ext_owner
                        .insert(sat_suc_all_con_ext_data.raw, *indi_proc_sat_node);
                }
            }

            if last_resolved_indi_node != resolved_indi_node || last_succ_card != required_succ_card
            {
                updated = true;
                let mut backward_link_connected = false;
                // KONCLUDE-PORT-NOTE[identity]: self-inclusive super-role list (see s02).
                let super_roles = Self::saturation_indirect_super_roles(role, calc_alg_context);

                if last_resolved_indi_node.is_some() {
                    for super_role_it in super_roles.iter().copied() {
                        if !super_role_it.negated {
                            calc_alg_context
                                .process_context_mut()
                                .linked_role_successor_hash_deactivate_linked_successor(
                                    linked_succ_hash,
                                    super_role_it.target,
                                    last_resolved_indi_node,
                                    role,
                                );
                            if indi_node.is_some()
                                && indi_node != last_resolved_indi_node
                                && indi_node != resolved_indi_node
                            {
                                calc_alg_context
                                    .process_context_mut()
                                    .linked_role_successor_hash_deactivate_linked_successor(
                                        linked_succ_hash,
                                        super_role_it.target,
                                        indi_node,
                                        role,
                                    );
                            }
                        }
                    }
                }

                for super_role_it in super_roles.iter().copied() {
                    let super_role = super_role_it.target;
                    if !super_role_it.negated {
                        calc_alg_context
                            .process_context_mut()
                            .linked_role_successor_hash_add_extension_successor(
                                linked_succ_hash,
                                super_role,
                                resolved_indi_node,
                                role,
                                required_succ_card,
                            );
                        self.add_new_linked_extension_processing_role(
                            super_role,
                            indi_proc_sat_node,
                            false,
                            true,
                            calc_alg_context,
                        );
                    } else if !only_successor_cardinality_updated {
                        backward_link_connected = true;
                        let mut back_prop_link = BackwardSaturationPropagationLink::new();
                        back_prop_link
                            .init_backward_propagation_link(*indi_proc_sat_node, super_role);
                        let back_prop_link = calc_alg_context
                            .process_context_mut()
                            .alloc_backward_sat_prop_link(back_prop_link);
                        self.install_backward_propagation_link(
                            *indi_proc_sat_node,
                            resolved_indi_node,
                            super_role,
                            back_prop_link,
                            true,
                            true,
                            calc_alg_context,
                        );
                    } else if required_succ_card > last_succ_card.max(1) {
                        // A successor link's cardinality rose above the initial
                        // existential baseline of 1 (e.g. 0/1 -> 2, 2 -> 3):
                        // re-queue predecessor functional merging on the
                        // already-installed backward link so the ancestor's
                        // inverse-creation extension links get the raised count.
                        // `last_succ_card == 0 && required_succ_card == 1` is the
                        // first observation of an already-installed existential
                        // link (whose ancestor link already carries count >= 1),
                        // so skipping it avoids spurious predecessor re-walks.
                        let dest_back_prop_hash = calc_alg_context
                            .process_context_mut()
                            .sat_node_role_backward_propagation_hash(resolved_indi_node, false);
                        if dest_back_prop_hash.is_some() {
                            self.queue_predecessor_merging_if_required(
                                resolved_indi_node,
                                dest_back_prop_hash,
                                super_role,
                                true,
                                Some(*indi_proc_sat_node),
                                calc_alg_context,
                            );
                        }
                    }
                }

                self.register_multiple_cardinality_successor_link(
                    *indi_proc_sat_node,
                    resolved_indi_node,
                    required_succ_card,
                    calc_alg_context,
                );

                let resolved_indirect_flags = calc_alg_context
                    .process_context()
                    .sat_node(resolved_indi_node)
                    .indirect_status_flags;
                self.update_indirect_adding_individual_status_flags(
                    *indi_proc_sat_node,
                    &resolved_indirect_flags,
                    calc_alg_context,
                );
                let resolved_succ_conn_nom_set = calc_alg_context
                    .process_context_mut()
                    .sat_node_successor_connected_nominal_set(resolved_indi_node, false);
                self.update_adding_successor_connected_nominal_set(
                    *indi_proc_sat_node,
                    resolved_succ_conn_nom_set,
                    calc_alg_context,
                );
                let (resolved_max_atleast_cardinality, resolved_max_atmost_cardinality) = {
                    let resolved_ref = calc_alg_context
                        .process_context()
                        .sat_node(resolved_indi_node);
                    (
                        resolved_ref.get_max_atleast_cardinality_candidate(),
                        resolved_ref.get_max_atmost_cardinality_candidate(),
                    )
                };
                self.update_max_cardinality_candidates(
                    *indi_proc_sat_node,
                    resolved_max_atleast_cardinality,
                    resolved_max_atmost_cardinality,
                    calc_alg_context,
                );
                if !only_successor_cardinality_updated && !backward_link_connected {
                    calc_alg_context
                        .process_context_mut()
                        .sat_node_mut(resolved_indi_node)
                        .add_non_inverse_connected_individual_node_linker(*indi_proc_sat_node);
                }
                calc_alg_context
                    .process_context_mut()
                    .sat_successor_all_concept_ext_data_mut(sat_suc_all_con_ext_data)
                    .set_last_resolved_individual_node(resolved_indi_node)
                    .set_last_connected_successor_cardinality(required_succ_card);
            }
        }
        updated
    }

    // =======================================================================
    // Successor / predecessor FUNCTIONAL-concepts extension propagation
    // (cpp 1018–1143, 1514–1825).
    // =======================================================================

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::installSuccessorPredecessorRoleFunctionalityConceptsExtension`.
    /// cpp 1018–1044.
    ///
    /// Marks a role for FUNCTIONAL successor-concepts queuing (on the linked-role
    /// successor data) and for predecessor-merging queuing (on the role-backward-
    /// propagation data). Returns whether either flag was newly set.
    pub fn install_successor_predecessor_role_functionality_concepts_extension(
        &mut self,
        indi_proc_sat_node: &mut SatNodeId,
        role: RoleId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        let mut installed = false;
        let linked_succ_hash = calc_alg_context
            .process_context_mut()
            .sat_node_ext_linked_role_successor_hash(*indi_proc_sat_node, false);
        if linked_succ_hash.is_some() {
            let succ_data = calc_alg_context
                .process_context_mut()
                .linked_role_successor_data(linked_succ_hash, role, true);
            if succ_data.is_some()
                && !calc_alg_context
                    .process_context()
                    .linked_role_sat_succ_data(succ_data)
                    .role_functional_concepts_queuing_required
            {
                calc_alg_context
                    .process_context_mut()
                    .linked_role_sat_succ_data_mut(succ_data)
                    .role_functional_concepts_queuing_required = true;
                installed = true;
            }
        }

        let backward_prop_hash = calc_alg_context
            .process_context_mut()
            .sat_node_role_backward_propagation_hash(*indi_proc_sat_node, true);
        if backward_prop_hash.is_some() {
            let back_prop_data = calc_alg_context
                .process_context_mut()
                .role_backward_sat_prop_hash_mut(backward_prop_hash)
                .get_role_backward_propagation_data_hash_mut()
                .entry(role)
                .or_default();
            if !back_prop_data.role_predecessor_merging_queuing_required {
                back_prop_data.role_predecessor_merging_queuing_required = true;
                installed = true;
            }
        }
        installed
    }

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::updateSuccessorRoleFUNCTIONALConceptsExtensions`
    /// (the role-keyed dispatcher overload). cpp 1047–1061.
    ///
    /// Looks up the role's linked-successor data; if FUNCTIONAL-concepts queuing is
    /// required and the successor count exceeds one, clears the queued flag and
    /// delegates to the `_for_succ_data` worker. Returns whether anything updated.
    pub fn update_successor_role_functional_concepts_extensions(
        &mut self,
        indi_proc_sat_node: &mut SatNodeId,
        role: RoleId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        let mut updated = false;
        let linked_succ_hash = calc_alg_context
            .process_context_mut()
            .sat_node_ext_linked_role_successor_hash(*indi_proc_sat_node, false);
        if linked_succ_hash.is_some() {
            let succ_data = calc_alg_context
                .process_context()
                .linked_role_sat_succ_hash(linked_succ_hash)
                .get_linked_role_successor_data(role);
            if succ_data.is_some() {
                let mut queuing_required = calc_alg_context
                    .process_context()
                    .linked_role_sat_succ_data(succ_data)
                    .role_functional_concepts_queuing_required;
                if !queuing_required {
                    let functional_ext = calc_alg_context
                        .process_context_mut()
                        .sat_node_functional_concepts_extension_data(*indi_proc_sat_node, false);
                    if functional_ext.is_some() {
                        let func_linker = calc_alg_context
                            .process_context()
                            .sat_indi_node_functional_concept_ext_data(functional_ext)
                            .functional_succ_queuing_role_process_linker;
                        if calc_alg_context
                            .process_context_mut()
                            .copying_initializing_role_linker_contains(func_linker, role)
                        {
                            queuing_required = true;
                            calc_alg_context
                                .process_context_mut()
                                .linked_role_sat_succ_data_mut(succ_data)
                                .role_functional_concepts_queuing_required = true;
                        }
                    }
                }
                if queuing_required {
                    let succ_count = {
                        let succ_data_ref = calc_alg_context
                            .process_context_mut()
                            .linked_role_sat_succ_data_mut(succ_data);
                        succ_data_ref.role_functional_concepts_processing_queued = false;
                        succ_data_ref.get_successor_count()
                    };
                    if succ_count > 1 {
                        updated |= self
                            .update_successor_role_functional_concepts_extensions_for_succ_data(
                                indi_proc_sat_node,
                                role,
                                succ_data,
                                calc_alg_context,
                            );
                    }
                }
            }
        }
        updated
    }

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::updateSuccessorRoleFUNCTIONALConceptsExtensions`
    /// (the `CLinkedRoleSaturationSuccessorData* succData` worker overload).
    /// cpp 1514–1683. [overload] `_for_succ_data` suffix.
    ///
    /// When a role has >1 active non-nominal successor each of cardinality ≤1
    /// (functional), merges them into one resolved node: builds the merge link-data
    /// list, picks the max-label successor as the copy base, collects the union
    /// concept-extension map, resolves the merged node, then rewires every super-
    /// role connection (deactivating originals, adding the resolved successor, or
    /// installing a backward-propagation link for negated creation-super-roles),
    /// and propagates the resolved node's status flags / connected nominals /
    /// cardinality candidates. Returns whether a merge happened.
    pub fn update_successor_role_functional_concepts_extensions_for_succ_data(
        &mut self,
        indi_proc_sat_node: &mut SatNodeId,
        role: RoleId,
        succ_data: LinkedRoleSaturationSuccessorDataId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        let mut updated = false;
        let linked_succ_hash = calc_alg_context
            .process_context_mut()
            .sat_node_ext_linked_role_successor_hash(*indi_proc_sat_node, false);
        if succ_data.is_some() && linked_succ_hash.is_some() {
            let functional_ext = calc_alg_context
                .process_context_mut()
                .sat_node_functional_concepts_extension_data(*indi_proc_sat_node, true);
            let role_func_con_ext_data = calc_alg_context
                .process_context_mut()
                .sat_functional_successor_concepts_extension_data(functional_ext, role, true);
            let last_examined_linked_succ = calc_alg_context
                .process_context()
                .sat_successor_functional_concept_ext_data(role_func_con_ext_data)
                .get_last_examined_linked_successor_data();
            let last_linked_succ = calc_alg_context
                .process_context()
                .linked_role_sat_succ_data(succ_data)
                .get_last_successor_link_data();
            if last_linked_succ != last_examined_linked_succ {
                // KONCLUDE-PORT-NOTE[api]: exact side-effect call still waits on the typed
                // `deactivateSubsetMergeableSuccessorLinks` linked-hash/map surface:
                //   succDataMap = succData->getSuccessorNodeDataMap(false);
                //   deactivateSubsetMergeableSuccessorLinks(indiProcSatNode,
                //       linkedSuccHash, succDataMap, role, ctx);
                let mut succ_count = 0;
                let mut max_succ_cardinality = Cint64::MIN;
                let mut has_ineligible_merge_node = false;
                let mut merged_sources: Vec<SatNodeId> = Vec::new();
                let mut last_linked_succ_it = last_linked_succ;
                while last_linked_succ_it.is_some() {
                    let (
                        active_count,
                        value_nominal_connection,
                        successor_count,
                        succ_indi_node,
                        next_link,
                    ) = {
                        let linked_succ_data = calc_alg_context
                            .process_context()
                            .sat_succ_data(last_linked_succ_it);
                        (
                            linked_succ_data.active_count,
                            linked_succ_data.value_nominal_connection,
                            linked_succ_data.succ_count,
                            linked_succ_data.get_successor_individual_node(),
                            linked_succ_data.get_next(),
                        )
                    };
                    if active_count >= 1 && !value_nominal_connection {
                        succ_count += 1;
                        max_succ_cardinality = max_succ_cardinality.max(successor_count);
                        if succ_indi_node.is_some() {
                            let sn = calc_alg_context.process_context().sat_node(succ_indi_node);
                            if sn.has_nominal_integrated()
                                || sn.has_data_value_applied()
                                || sn.is_abox_individual_representation_node()
                                || (!self.value_singletons.is_empty()
                                    && self.singleton_carriers.contains(&succ_indi_node))
                            {
                                has_ineligible_merge_node = true;
                            }
                            merged_sources.push(succ_indi_node);
                        }
                    }
                    last_linked_succ_it = next_link;
                }
                if succ_count > 1 && max_succ_cardinality <= 1 && !has_ineligible_merge_node {
                    let mut merging_succ_data_linker =
                        super::satellites::IndividualSaturationSuccessorLinkDataLinkerId::NONE;
                    let mut max_label_resolve_indi_linked_succ_data =
                        SaturationSuccessorDataId::NONE;
                    let mut max_label_resolve_indi_concept_count = 0;
                    let mut succ_data_map_entries: Vec<(Cint64, SaturationSuccessorDataId)> =
                        calc_alg_context
                            .process_context()
                            .linked_role_sat_succ_data(succ_data)
                            .get_successor_node_data_map()
                            .iter()
                            .map(|(succ_id, linked_succ_data)| (*succ_id, *linked_succ_data))
                            .collect();
                    if !super::algorithm::preserve_native_successor_iteration() {
                        succ_data_map_entries.sort_by_key(|(succ_id, _)| {
                            super::algorithm::successor_iteration_key(0x0602, *succ_id as u64)
                        });
                    }

                    for (_, linked_succ_data) in succ_data_map_entries.iter().copied() {
                        let (active_count, value_nominal_connection, succ_indi_node) = {
                            let linked_succ_data_ref = calc_alg_context
                                .process_context()
                                .sat_succ_data(linked_succ_data);
                            (
                                linked_succ_data_ref.active_count,
                                linked_succ_data_ref.value_nominal_connection,
                                linked_succ_data_ref.get_successor_individual_node(),
                            )
                        };
                        if active_count >= 1 && !value_nominal_connection {
                            let succ_label_con_count = {
                                let con_set = calc_alg_context
                                    .process_context_mut()
                                    .sat_node_reapply_concept_saturation_label_set(
                                        succ_indi_node,
                                        false,
                                    );
                                if con_set.is_some() {
                                    calc_alg_context
                                        .process_context()
                                        .reapply_con_sat_label_set(con_set)
                                        .get_concept_count()
                                } else {
                                    0
                                }
                            };
                            if max_label_resolve_indi_linked_succ_data.is_none()
                                && succ_label_con_count > max_label_resolve_indi_concept_count
                            {
                                max_label_resolve_indi_concept_count = succ_label_con_count;
                                max_label_resolve_indi_linked_succ_data = linked_succ_data;
                            }
                            let tmp_merging_succ_data_linker = self
                                .create_individual_saturation_successor_link_data_linker(
                                    calc_alg_context,
                                );
                            calc_alg_context
                                .process_context_mut()
                                .indi_sat_succ_link_data_linker_mut(tmp_merging_succ_data_linker)
                                .init_successor_link_data_linker(linked_succ_data)
                                .set_next(merging_succ_data_linker);
                            merging_succ_data_linker = tmp_merging_succ_data_linker;
                        }
                    }

                    let mut con_ext_map = SaturationConceptExtensionMapId::NONE;
                    let resolve_linked_succ_data = max_label_resolve_indi_linked_succ_data;
                    let mut copy_indi_proc_sat_node = if resolve_linked_succ_data.is_some() {
                        calc_alg_context
                            .process_context()
                            .sat_succ_data(resolve_linked_succ_data)
                            .get_successor_individual_node()
                    } else {
                        SatNodeId::NONE
                    };
                    let orig_copy_base = copy_indi_proc_sat_node;
                    let mut merge_walked_sources: Vec<SatNodeId> = Vec::new();
                    if orig_copy_base.is_some() {
                        merge_walked_sources.push(orig_copy_base);
                    }
                    let mut merging_succ_data_linker_it = merging_succ_data_linker;
                    while merging_succ_data_linker_it.is_some() {
                        let (linked_succ_data, next_linker) = {
                            let linker_ref = calc_alg_context
                                .process_context()
                                .indi_sat_succ_link_data_linker(merging_succ_data_linker_it);
                            (linker_ref.get_data(), linker_ref.get_next())
                        };
                        if linked_succ_data != resolve_linked_succ_data {
                            let succ_node = calc_alg_context
                                .process_context()
                                .sat_succ_data(linked_succ_data)
                                .get_successor_individual_node();
                            merge_walked_sources.push(succ_node);
                            self.collect_resolve_individual_extendable_concept_map(
                                copy_indi_proc_sat_node,
                                succ_node,
                                &mut con_ext_map,
                                calc_alg_context,
                            );
                        }
                        merging_succ_data_linker_it = next_linker;
                    }
                    self.release_individual_saturation_successor_link_data_linker(
                        merging_succ_data_linker,
                        calc_alg_context,
                    );
                    // The extension map holds one polarity per concept tag. Two
                    // merged successors with `C` and `¬C` (neither in the copy
                    // base) kept only one of them, so the resolved node lost the
                    // clash: for `A ⊑ ∃s.B ⊓ ∃s.C ⊓ ∃r.A`, `B ⊓ C ⊑ ⊥`,
                    // `s ⊑ r`, functional `r`, the base `A` was extended with
                    // `¬B, C` only and `A` came out satisfiable. The saturation
                    // cannot express this merge; the node is insufficient, so
                    // the completion graph decides it.
                    if con_ext_map.is_some()
                        && calc_alg_context
                            .process_context()
                            .sat_concept_extension_map(con_ext_map)
                            .polarity_conflict
                    {
                        self.update_direct_adding_individual_status_flags(
                            *indi_proc_sat_node,
                            super::super::process::sat_node::IndividualSaturationProcessNodeStatusFlags::INDSATFLAGINSUFFICIENT,
                            calc_alg_context,
                        );
                        self.set_insufficient_node_occured(calc_alg_context);
                        copy_indi_proc_sat_node = SatNodeId::NONE;
                    }
                    if copy_indi_proc_sat_node.is_some() {
                        let succ_ext = calc_alg_context
                            .process_context_mut()
                            .sat_node_ext_successor_extension_data(copy_indi_proc_sat_node, true);
                        let mut resolve_data = calc_alg_context
                            .process_context_mut()
                            .sat_successor_extension_base_extension_resolve_data(succ_ext, true);
                        let mut new_node_created = false;
                        resolve_data = self
                            .get_resolved_individual_node_extension_for_con_map_created(
                                resolve_data,
                                con_ext_map,
                                &mut copy_indi_proc_sat_node,
                                Some(&mut new_node_created),
                                calc_alg_context,
                            );
                        let resolved_indi_node = calc_alg_context
                            .process_context()
                            .sat_indi_node_ext_resolve_data(resolve_data)
                            .get_processing_individual_node();
                        // Exact O(1) / O(|con_ext_map|) monotonicity certificate:
                        // every walked source satisfies `L(src) <= L(resolved_indi_node)`
                        // right now if either `con_ext_map` is empty (so every descriptor of
                        // every source was already present in `orig_copy_base == resolved_indi_node`)
                        // or `resolved_indi_node` was copied verbatim from `orig_copy_base`
                        // while `orig_copy_base` did not grow since that copy AND every
                        // `(concept, negation)` in `con_ext_map` is present in `resolved_indi_node`
                        // with identical polarity.
                        let needs_cert_check = merged_sources.iter().any(|&src| {
                            src != resolved_indi_node
                                && merge_walked_sources.contains(&src)
                                && {
                                    let (_, src_cnt, _) = Self::sat_node_label_count_and_head(
                                        src,
                                        calc_alg_context,
                                    );
                                    self.predecessor_merged_extension_dep_verified_src_count
                                        .get(&(src, resolved_indi_node))
                                        .map_or(true, |&(ver_cnt, _)| ver_cnt < src_cnt)
                                }
                        });
                        let all_walked_sources_subset_of_resolved = if needs_cert_check {
                            let (resolved_con_set, resolved_clashed) = {
                                let sn = calc_alg_context
                                    .process_context()
                                    .sat_node(resolved_indi_node);
                                (
                                    sn.reapply_con_sat_label_set,
                                    sn.direct_status_flags.has_clashed_flag(),
                                )
                            };
                            if resolved_con_set.is_none() {
                                false
                            } else if con_ext_map.is_none() {
                                resolved_indi_node == orig_copy_base
                            } else {
                                let (_, orig_base_count, _) = Self::sat_node_label_count_and_head(
                                    orig_copy_base,
                                    calc_alg_context,
                                );
                                let base_in_resolved = self
                                    .resolved_copy_base_snapshot
                                    .get(&resolved_indi_node)
                                    .is_some_and(|&(snap_base, snap_count)| {
                                        snap_base == orig_copy_base && snap_count == orig_base_count
                                    });
                                if !base_in_resolved {
                                    false
                                } else if new_node_created
                                    && self.conf_force_all_concept_insertion
                                    && !resolved_clashed
                                {
                                    true
                                } else {
                                    calc_alg_context
                                        .process_context()
                                        .sat_concept_extension_map(con_ext_map)
                                        .iter()
                                        .all(|(_, pair)| {
                                            Self::sat_label_set_contains_concept_get_negation(
                                                resolved_con_set,
                                                pair.concept,
                                                calc_alg_context,
                                            ) == Some(pair.negation)
                                        })
                                }
                            }
                        } else {
                            false
                        };
                        // Defer predecessor-merge extension verification to the
                        // linear post-fixpoint pass (order-independent: catches
                        // links added either before or after this s06 merge).
                        for src in merged_sources {
                            if src != resolved_indi_node {
                                let entry = self
                                    .predecessor_merged_extension_dependents
                                    .entry(src)
                                    .or_default();
                                if entry.last() != Some(&resolved_indi_node) {
                                    entry.push(resolved_indi_node);
                                }
                                if all_walked_sources_subset_of_resolved
                                    && merge_walked_sources.contains(&src)
                                {
                                    self.record_predecessor_merged_extension_dep_verified(
                                        src,
                                        resolved_indi_node,
                                        calc_alg_context,
                                    );
                                }
                            }
                        }
                        calc_alg_context
                            .process_context_mut()
                            .sat_successor_functional_concept_ext_data_mut(role_func_con_ext_data)
                            .set_last_resolved_individual_node(resolved_indi_node);
                        let mut backward_link_connected = false;
                        let mut connection_already_exist = false;
                        let mut max_link_succ_count: Cint64 = 0;
                        for (_, linked_succ_data) in succ_data_map_entries.iter().copied() {
                            let (
                                active_count,
                                value_nominal_connection,
                                link_succ_count,
                                succ_node,
                                creation_roles,
                            ) = {
                                let linked_succ_data_ref = calc_alg_context
                                    .process_context()
                                    .sat_succ_data(linked_succ_data);
                                (
                                    linked_succ_data_ref.active_count,
                                    linked_succ_data_ref.value_nominal_connection,
                                    linked_succ_data_ref.succ_count,
                                    linked_succ_data_ref.get_successor_individual_node(),
                                    calc_alg_context.process_context().creation_roles(linked_succ_data_ref.creation_role_linker),
                                )
                            };
                            if active_count >= 1 && !value_nominal_connection {
                                let link_succ_count = link_succ_count.max(1);
                                max_link_succ_count = max_link_succ_count.max(link_succ_count);
                                for creation_role_linker_it in creation_roles {
                                    if !creation_role_linker_it.negated {
                                        let creation_role = creation_role_linker_it.target;
                                        let mut make_new_successor_connections = true;
                                        let mut remove_previous_successor_connections = true;
                                        if calc_alg_context
                                            .process_context()
                                            .linked_role_successor_hash_has_active_linked_successor(
                                                linked_succ_hash,
                                                creation_role,
                                                resolved_indi_node,
                                                None,
                                                link_succ_count,
                                            )
                                        {
                                            connection_already_exist = true;
                                            make_new_successor_connections = false;
                                            if succ_node == resolved_indi_node {
                                                remove_previous_successor_connections = false;
                                            }
                                        }
                                        // KONCLUDE-PORT-NOTE[identity]: self-inclusive super-role list (see s02).
                                        let creation_super_roles =
                                            Self::saturation_indirect_super_roles(
                                                creation_role,
                                                calc_alg_context,
                                            );
                                        for creation_super_role_it in creation_super_roles {
                                            let creation_super_role = creation_super_role_it.target;
                                            if !creation_super_role_it.negated {
                                                if remove_previous_successor_connections {
                                                    calc_alg_context
                                                        .process_context_mut()
                                                        .linked_role_successor_hash_deactivate_linked_successor(
                                                            linked_succ_hash,
                                                            creation_super_role,
                                                            succ_node,
                                                            creation_role,
                                                        );
                                                }
                                                if make_new_successor_connections {
                                                    calc_alg_context
                                                        .process_context_mut()
                                                        .linked_role_successor_hash_add_extension_successor(
                                                            linked_succ_hash,
                                                            creation_super_role,
                                                            resolved_indi_node,
                                                            creation_role,
                                                            link_succ_count,
                                                        );
                                                }
                                            } else if make_new_successor_connections {
                                                backward_link_connected = true;
                                                let mut back_prop_link =
                                                    BackwardSaturationPropagationLink::new();
                                                back_prop_link.init_backward_propagation_link(
                                                    *indi_proc_sat_node,
                                                    creation_super_role,
                                                );
                                                let back_prop_link = calc_alg_context
                                                    .process_context_mut()
                                                    .alloc_backward_sat_prop_link(back_prop_link);
                                                self.install_backward_propagation_link(
                                                    *indi_proc_sat_node,
                                                    resolved_indi_node,
                                                    creation_super_role,
                                                    back_prop_link,
                                                    true,
                                                    true,
                                                    calc_alg_context,
                                                );
                                            }
                                        }
                                    }
                                }
                            }
                        }

                        self.register_multiple_cardinality_successor_link(
                            *indi_proc_sat_node,
                            resolved_indi_node,
                            max_link_succ_count,
                            calc_alg_context,
                        );

                        let resolved_indirect_flags = calc_alg_context
                            .process_context()
                            .sat_node(resolved_indi_node)
                            .indirect_status_flags;
                        self.update_indirect_adding_individual_status_flags(
                            *indi_proc_sat_node,
                            &resolved_indirect_flags,
                            calc_alg_context,
                        );
                        let resolved_succ_conn_nom_set = calc_alg_context
                            .process_context_mut()
                            .sat_node_successor_connected_nominal_set(resolved_indi_node, false);
                        self.update_adding_successor_connected_nominal_set(
                            *indi_proc_sat_node,
                            resolved_succ_conn_nom_set,
                            calc_alg_context,
                        );
                        let (resolved_max_atleast_cardinality, resolved_max_atmost_cardinality) = {
                            let resolved_ref = calc_alg_context
                                .process_context()
                                .sat_node(resolved_indi_node);
                            (
                                resolved_ref.get_max_atleast_cardinality_candidate(),
                                resolved_ref.get_max_atmost_cardinality_candidate(),
                            )
                        };
                        self.update_max_cardinality_candidates(
                            *indi_proc_sat_node,
                            resolved_max_atleast_cardinality,
                            resolved_max_atmost_cardinality,
                            calc_alg_context,
                        );

                        if !connection_already_exist && !backward_link_connected {
                            calc_alg_context
                                .process_context_mut()
                                .sat_node_mut(resolved_indi_node)
                                .add_non_inverse_connected_individual_node_linker(
                                    *indi_proc_sat_node,
                                );
                        }
                        updated = true;
                    }
                }
            }
        }
        // Driven start-to-finish by the FUNCTIONAL-concept extension-data + linked-
        // successor + backward-propagation satellites and by PU-SAT-8/10/11 siblings,
        // none yet ported.
        let _ = (role, linked_succ_hash);
        updated
    }

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::updateSuccessorRoleQualifiedFUNCTIONALConceptsExtensions`
    /// (the qualifying-concept-linker dispatcher overload). cpp 1064–1075.
    ///
    /// Looks up the role's linked-successor data; if it has >1 successors, delegates
    /// to the `_for_succ_data` qualified worker. Returns whether anything updated.
    pub fn update_successor_role_qualified_functional_concepts_extensions(
        &mut self,
        indi_proc_sat_node: &mut SatNodeId,
        role: RoleId,
        // `CSortedNegLinker<CConcept*>* qualifiyConLinker` (C++ spelling preserved)
        qualifiy_con_linker: Cint64,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        let mut updated = false;
        let linked_succ_hash = calc_alg_context
            .process_context_mut()
            .sat_node_ext_linked_role_successor_hash(*indi_proc_sat_node, false);
        if linked_succ_hash.is_some() {
            let succ_data = calc_alg_context
                .process_context()
                .linked_role_sat_succ_hash(linked_succ_hash)
                .get_linked_role_successor_data(role);
            if succ_data.is_some()
                && calc_alg_context
                    .process_context()
                    .linked_role_sat_succ_data(succ_data)
                    .get_successor_count()
                    > 1
            {
                updated |= self
                    .update_successor_role_qualified_functional_concepts_extensions_for_succ_data(
                        indi_proc_sat_node,
                        role,
                        qualifiy_con_linker,
                        succ_data,
                        calc_alg_context,
                    );
            }
        }
        updated
    }

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::updateSuccessorRoleQualifiedFUNCTIONALConceptsExtensions`
    /// (the `CLinkedRoleSaturationSuccessorData* succData` worker overload).
    /// cpp 1690–1825. [overload] `_for_succ_data` suffix.
    ///
    /// The qualified analogue of `update_successor_role_functional_concepts_extensions_for_succ_data`:
    /// merging is restricted to the active non-nominal successors whose label
    /// actually contains one of the qualifying concepts; otherwise the merge-and-
    /// rewire flow (resolve a copy base, union the extendable concept maps, resolve
    /// the merged node, deactivate/add/backward-link the super-role connections, and
    /// propagate status/nominal/cardinality data) is the same. Returns whether a
    /// merge happened.
    pub fn update_successor_role_qualified_functional_concepts_extensions_for_succ_data(
        &mut self,
        indi_proc_sat_node: &mut SatNodeId,
        role: RoleId,
        // `CSortedNegLinker<CConcept*>* qualifiyConLinker`
        qualifiy_con_linker: Cint64,
        // `CLinkedRoleSaturationSuccessorData* succData`
        succ_data: LinkedRoleSaturationSuccessorDataId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        let mut updated = false;
        // W6-DEFER[api]: faithful C++ body —
        //   linkedSuccHash = indiProcSatNode->getLinkedRoleSuccessorHash(false);
        //   indiProcSatNodeFunctionalConSuccExt =
        //       indiProcSatNode->getSuccessorExtensionData()->getFUNCTIONALConceptsExtensionData(true);
        //   if (succData) {
        //       succDataMap = succData->getSuccessorNodeDataMap(false);
        //       succCount = 0; maxSuccCardinality = CINT64_MIN; mergingSuccDataLinker = nullptr;
        //       maxLabelResolveIndiLinkedSuccData = nullptr; maxLabelResolveIndiConceptCount = 0;
        //       for (it = succData->getLastSuccessorLinkData(); it; it = it->mNextLink)
        //           if (it->mActiveCount >= 1 && !it->mVALUENominalConnection) {
        //               succConSet = it->mSuccIndiNode->getReapplyConceptSaturationLabelSet(false);
        //               containsQualification = false;
        //               for (q in qualifiyConLinker) if (succConSet->containsConcept(q->getData(), q->isNegated())) { containsQualification = true; break; }
        //               if (containsQualification) {
        //                   succCount++; maxSuccCardinality = qMax(maxSuccCardinality, it->mSuccCount);
        //                   succLabelConCount = succConSet->getConceptCount();
        //                   if (!maxLabelResolveIndiLinkedSuccData && succLabelConCount > maxLabelResolveIndiConceptCount) {
        //                       maxLabelResolveIndiConceptCount = succLabelConCount; maxLabelResolveIndiLinkedSuccData = it; }
        //                   tmp = createIndividualSaturationSuccessorLinkDataLinker(ctx); tmp->initSuccessorLinkDataLinker(it);
        //                   mergingSuccDataLinker = tmp->append(mergingSuccDataLinker);
        //               }
        //           }
        //       if (succCount > 1 && maxSuccCardinality <= 1) {
        //           // identical merge-resolve-rewire flow as the unqualified worker (cpp 1736–1819):
        //           //   pick copy base = maxLabelResolveIndiLinkedSuccData->mSuccIndiNode;
        //           //   collectResolveIndividualExtendableConceptMap over the others;
        //           //   resolveData = getResolvedIndividualNodeExtension(base resolve data, conExtMap, copy, ctx);
        //           //   resolvedIndiNode = resolveData->getProcessingIndividualNode();
        //           //   for ((succID, linkedSuccData) in succDataMap) if (active && !nominal)
        //           //       for (creationRole in linkedSuccData->mCreationRoleLinker) if (!negated)
        //           //           { hasActiveLinkedSuccessor guard; for (creationSuperRole) deactivate / addExtension / installBackwardPropagationLink }
        //           //   updateIndirectAddingIndividualStatusFlags / updateAddingSuccessorConnectedNominal / updateMaxCardinalityCandidates;
        //           updated = true;
        //       }
        //       releaseIndividualSaturationSuccessorLinkDataLinker(mergingSuccDataLinker, ctx);
        //   }
        //   return updated;
        // Same not-yet-ported satellite tower + PU-SAT-10/11 siblings as the
        // unqualified worker; additionally needs `CReapplyConceptSaturationLabelSet::containsConcept`.
        let _ = (indi_proc_sat_node, role, qualifiy_con_linker, succ_data);
        updated
    }

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::updatePredecessorRoleFUNCTIONALConceptsExtensions`
    /// (the role-keyed dispatcher overload). cpp 1079–1103.
    ///
    /// If the role-backward-propagation data requires predecessor-merging queuing
    /// and carries a backward-propagation link chain, clears the queued flag, looks
    /// up the role's linked-successor data, and (when it has ≥1 successor) delegates
    /// to the `_for_succ_data` worker. Returns whether anything updated.
    pub fn update_predecessor_role_functional_concepts_extensions(
        &mut self,
        indi_proc_sat_node: &mut SatNodeId,
        role: RoleId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        let mut updated = false;
        let backward_prop_hash = calc_alg_context
            .process_context_mut()
            .sat_node_role_backward_propagation_hash(*indi_proc_sat_node, false);
        if backward_prop_hash.is_some() {
            let (mut queuing_required, back_prop_link_linker) = {
                if let Some(back_prop_data) = calc_alg_context
                    .process_context_mut()
                    .role_backward_sat_prop_hash_mut(backward_prop_hash)
                    .get_role_backward_propagation_data_hash_mut()
                    .get_mut(&role)
                {
                    let queuing_required = back_prop_data.role_predecessor_merging_queuing_required;
                    if queuing_required {
                        back_prop_data.role_predecessor_merging_processing_queued = false;
                    }
                    (queuing_required, back_prop_data.link_linker)
                } else {
                    (false, BackwardSaturationPropagationLinkId::NONE)
                }
            };
            if !queuing_required && back_prop_link_linker.is_some() {
                let functional_ext = calc_alg_context
                    .process_context_mut()
                    .sat_node_functional_concepts_extension_data(*indi_proc_sat_node, false);
                if functional_ext.is_some() {
                    let copy_init_linker = calc_alg_context
                        .process_context()
                        .sat_indi_node_functional_concept_ext_data(functional_ext)
                        .copying_initializing_role_process_linker;
                    if calc_alg_context
                        .process_context_mut()
                        .copying_initializing_role_linker_contains(copy_init_linker, role)
                    {
                        queuing_required = true;
                        if let Some(back_prop_data) = calc_alg_context
                            .process_context_mut()
                            .role_backward_sat_prop_hash_mut(backward_prop_hash)
                            .get_role_backward_propagation_data_hash_mut()
                            .get_mut(&role)
                        {
                            back_prop_data.role_predecessor_merging_queuing_required = true;
                            back_prop_data.role_predecessor_merging_processing_queued = false;
                        }
                    }
                }
            }
            if queuing_required && back_prop_link_linker.is_some() {
                let linked_succ_hash = calc_alg_context
                    .process_context_mut()
                    .sat_node_ext_linked_role_successor_hash(*indi_proc_sat_node, false);
                if linked_succ_hash.is_some() {
                    let succ_data = calc_alg_context
                        .process_context()
                        .linked_role_sat_succ_hash(linked_succ_hash)
                        .get_linked_role_successor_data(role);
                    if succ_data.is_some()
                        && calc_alg_context
                            .process_context()
                            .linked_role_sat_succ_data(succ_data)
                            .get_successor_count()
                            >= 1
                    {
                        updated |= self
                            .update_predecessor_role_functional_concepts_extensions_for_succ_data(
                                indi_proc_sat_node,
                                role,
                                succ_data,
                                back_prop_link_linker,
                                calc_alg_context,
                            );
                    }
                }
            }
        }
        updated
    }

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::updatePredecessorRoleFUNCTIONALConceptsExtensions`
    /// (the `succData` + `CBackwardSaturationPropagationLink* backPropLinkLinker` worker overload).
    /// cpp 1113–1143. [overload] `_for_succ_data` suffix.
    ///
    /// Finds the first active linked successor of the role; for every backward-
    /// propagation link source predecessor/ancestor distinct from that successor,
    /// creates an ancestor↔successor merging extension. Returns whether anything
    /// updated.
    pub fn update_predecessor_role_functional_concepts_extensions_for_succ_data(
        &mut self,
        indi_proc_sat_node: &mut SatNodeId,
        role: RoleId,
        // `CLinkedRoleSaturationSuccessorData* succData`
        succ_data: LinkedRoleSaturationSuccessorDataId,
        // `CBackwardSaturationPropagationLink* backPropLinkLinker`
        back_prop_link_linker: BackwardSaturationPropagationLinkId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        let mut updated = false;
        let _linked_succ_hash = calc_alg_context
            .process_context_mut()
            .sat_node_ext_linked_role_successor_hash(*indi_proc_sat_node, false);
        let functional_ext = calc_alg_context
            .process_context_mut()
            .sat_node_functional_concepts_extension_data(*indi_proc_sat_node, true);
        if succ_data.is_some() {
            let succ_epoch = calc_alg_context
                .process_context()
                .linked_role_sat_succ_data(succ_data)
                .active_successor_epoch;
            if let Some(cursor) = calc_alg_context
                .process_context()
                .sat_indi_node_functional_concept_ext_data(functional_ext)
                .predecessor_merge_cursors
                .get(&role)
            {
                if cursor.processed_succ_epoch == succ_epoch
                    && cursor.processed_link_head.is_some()
                    && cursor.processed_link_head == back_prop_link_linker
                    && cursor.pending_recheck_preds.is_empty()
                {
                    return false;
                }
            }

            let mut active_successors: Vec<(SatNodeId, super::satellites::CompactCreationRoleLinks)> =
                Vec::new();
            let mut linked_succ_it = calc_alg_context
                .process_context()
                .linked_role_sat_succ_data(succ_data)
                .get_last_successor_link_data();
            while linked_succ_it.is_some() {
                let linked_succ_ref = calc_alg_context
                    .process_context()
                    .sat_succ_data(linked_succ_it);
                let next = linked_succ_ref.get_next();
                if linked_succ_ref.get_active_count() >= 1
                    && !linked_succ_ref.value_nominal_connection
                    && linked_succ_ref.get_successor_individual_node().is_some()
                {
                    let succ_indi_node = linked_succ_ref.get_successor_individual_node();
                    let creation_roles = calc_alg_context
                        .process_context()
                        .creation_roles(linked_succ_ref.creation_role_linker);
                    active_successors.push((succ_indi_node, creation_roles));
                }
                linked_succ_it = next;
            }
            if active_successors.is_empty() {
                return false;
            }

            // Advance the cursor before invoking `create_ancestor_successor_merging_extension`
            // so any backward links prepended or rechecks queued during the merge
            // remain visible to the next pass.
            let (incremental, prev_head, mut recheck_preds) = {
                let ext = calc_alg_context
                    .process_context_mut()
                    .sat_indi_node_functional_concept_ext_data_mut(functional_ext);
                let cursor = ext.predecessor_merge_cursors.entry(role).or_default();
                let incremental = cursor.processed_succ_epoch == succ_epoch
                    && cursor.processed_link_head.is_some();
                let prev_head = cursor.processed_link_head;
                let recheck_preds = std::mem::take(&mut cursor.pending_recheck_preds);
                cursor.processed_link_head = back_prop_link_linker;
                cursor.processed_succ_epoch = succ_epoch;
                (incremental, prev_head, recheck_preds)
            };

            if incremental {
                if recheck_preds.len() > 1 {
                    recheck_preds.sort_unstable_by_key(|n| n.raw);
                    recheck_preds.dedup();
                }
                for (succ_indi_node, creation_role_linker) in &active_successors {
                    let mut back_prop_link_linker_it = back_prop_link_linker;
                    while back_prop_link_linker_it.is_some()
                        && back_prop_link_linker_it != prev_head
                    {
                        let (pred_anc_indi_node, next) = {
                            let back_prop_ref = calc_alg_context
                                .process_context()
                                .backward_sat_prop_link(back_prop_link_linker_it);
                            (
                                back_prop_ref.get_source_individual(),
                                back_prop_ref.get_next(),
                            )
                        };
                        // Forward creation-role inverse links even when
                        // `succ_indi_node == pred_anc_indi_node` (label self-copy
                        // is skipped inside `create_ancestor_successor_merging_extension`).
                        updated |= self.create_ancestor_successor_merging_extension(
                            indi_proc_sat_node,
                            role,
                            *succ_indi_node,
                            pred_anc_indi_node,
                            creation_role_linker,
                            calc_alg_context,
                        );
                        back_prop_link_linker_it = next;
                    }
                    for &pred_anc_indi_node in &recheck_preds {
                        updated |= self.create_ancestor_successor_merging_extension(
                            indi_proc_sat_node,
                            role,
                            *succ_indi_node,
                            pred_anc_indi_node,
                            creation_role_linker,
                            calc_alg_context,
                        );
                    }
                }
            } else {
                for (succ_indi_node, creation_role_linker) in &active_successors {
                    let mut back_prop_link_linker_it = back_prop_link_linker;
                    while back_prop_link_linker_it.is_some() {
                        let (pred_anc_indi_node, next) = {
                            let back_prop_ref = calc_alg_context
                                .process_context()
                                .backward_sat_prop_link(back_prop_link_linker_it);
                            (
                                back_prop_ref.get_source_individual(),
                                back_prop_ref.get_next(),
                            )
                        };
                        updated |= self.create_ancestor_successor_merging_extension(
                            indi_proc_sat_node,
                            role,
                            *succ_indi_node,
                            pred_anc_indi_node,
                            creation_role_linker,
                            calc_alg_context,
                        );
                        back_prop_link_linker_it = next;
                    }
                }
            }
        }
        updated
    }

    // =======================================================================
    // Backward-propagation-link installation (cpp 1974–2016).
    // =======================================================================

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::installBackwardPropagationLink`.
    /// cpp 1974–2016.
    ///
    /// Installs a backward-propagation `link` for `role` on the destination node's
    /// role-backward-propagation data (deduplicating by source individual). On a
    /// fresh install, replays any pending reapply descriptor onto the source node
    /// (when `applyBackPropDes`). When predecessor-merging queuing is required and
    /// `queueFunctionalProcessing` is set, enqueues the destination node for
    /// successor-extension processing and registers a role process-linker for its
    /// FUNCTIONAL-concepts extension data. Returns whether the link was installed.
    #[track_caller]
    pub fn install_backward_propagation_link(
        &mut self,
        source_indi_proc_sat_node: SatNodeId,
        dest_indi_proc_sat_node: SatNodeId,
        role: RoleId,
        link: BackwardSaturationPropagationLinkId,
        apply_back_prop_des: bool,
        queue_functional_processing: bool,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        if dest_indi_proc_sat_node.is_none() || link.is_none() {
            return false;
        }

        let link_debug = super::sat_link_debug_tag().is_some_and(|target_tag| {
            let reference = calc_alg_context
                .process_context()
                .sat_node(source_indi_proc_sat_node)
                .get_saturation_concept_reference_linking();
            reference.is_some()
                && reference.index()
                    < calc_alg_context
                        .process_context()
                        .extended_con_ref_linking_data_count()
                && {
                    let concept = calc_alg_context
                        .process_context()
                        .extended_con_ref_linking_data(reference)
                        .get_saturation_concept();
                    concept.is_some()
                        && calc_alg_context
                            .ontology_arenas()
                            .concept(concept)
                            .get_concept_tag()
                            == target_tag
                }
        });
        if link_debug {
            let dest_reference = calc_alg_context
                .process_context()
                .sat_node(dest_indi_proc_sat_node)
                .get_saturation_concept_reference_linking();
            let dest_tag = (dest_reference.is_some()
                && dest_reference.index()
                    < calc_alg_context
                        .process_context()
                        .extended_con_ref_linking_data_count())
            .then(|| {
                let concept = calc_alg_context
                    .process_context()
                    .extended_con_ref_linking_data(dest_reference)
                    .get_saturation_concept();
                concept.is_some().then(|| {
                    calc_alg_context
                        .ontology_arenas()
                        .concept(concept)
                        .get_concept_tag()
                })
            })
            .flatten();
            let caller = std::panic::Location::caller();
            eprintln!(
                "SAT-LINK phase=attempt source={source_indi_proc_sat_node:?} dest={dest_indi_proc_sat_node:?} dest-tag={dest_tag:?} role={role:?} caller={}:{}:{}",
                caller.file(), caller.line(), caller.column(),
            );
        }

        let resolved_indi_back_prop_hash = calc_alg_context
            .process_context_mut()
            .sat_node_role_backward_propagation_hash(dest_indi_proc_sat_node, true);
        if resolved_indi_back_prop_hash.is_none() {
            return false;
        }

        let (link_installed, reapply_linker) = calc_alg_context
            .process_context_mut()
            .role_backward_saturation_propagation_hash_install_link(
                resolved_indi_back_prop_hash,
                role,
                link,
            );

        if link_installed {
            if link_debug {
                eprintln!(
                    "SAT-LINK phase=installed source={source_indi_proc_sat_node:?} dest={dest_indi_proc_sat_node:?} role={role:?}"
                );
            }
            if reapply_linker.is_some() && apply_back_prop_des {
                self.apply_backward_propagation_concepts(
                    source_indi_proc_sat_node,
                    reapply_linker,
                    calc_alg_context,
                );
            }
            if apply_back_prop_des {
                self.apply_backward_propagation_set(
                    source_indi_proc_sat_node,
                    resolved_indi_back_prop_hash,
                    role,
                    calc_alg_context,
                );
            }
            let critical_pred_role_card_hash = calc_alg_context
                .process_context_mut()
                .sat_node_ext_critical_predecessor_role_cardinality_hash(
                    dest_indi_proc_sat_node,
                    false,
                );
            if critical_pred_role_card_hash.is_some()
                && calc_alg_context
                    .process_context_mut()
                    .critical_predecessor_role_cardinality_hash_data(
                        critical_pred_role_card_hash,
                        role,
                        false,
                    )
                    .is_some()
            {
                if self.reopen_node_watermark.is_some() {
                    self.mark_reopen_for_critical_recheck(calc_alg_context);
                } else {
                    self.update_direct_adding_individual_status_flags(
                        source_indi_proc_sat_node,
                        super::super::process::sat_node::IndividualSaturationProcessNodeStatusFlags::INDSATFLAGINSUFFICIENT,
                        calc_alg_context,
                    );
                    self.set_insufficient_node_occured(calc_alg_context);
                }
            }
        }

        self.queue_predecessor_merging_if_required(
            dest_indi_proc_sat_node,
            resolved_indi_back_prop_hash,
            role,
            queue_functional_processing,
            (!link_installed).then_some(source_indi_proc_sat_node),
            calc_alg_context,
        );
        link_installed
    }

    pub(super) fn record_predecessor_merge_recheck(
        &mut self,
        dest_indi_proc_sat_node: SatNodeId,
        role: RoleId,
        pred: SatNodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        let succ_ext_data = calc_alg_context
            .process_context_mut()
            .sat_node_ext_successor_extension_data(dest_indi_proc_sat_node, false);
        if succ_ext_data.is_none() {
            return;
        }
        let functional_ext = calc_alg_context
            .process_context_mut()
            .sat_successor_extension_functional_concepts_extension_data(succ_ext_data, false);
        if functional_ext.is_none() {
            return;
        }
        let has_active_cursor = calc_alg_context
            .process_context()
            .sat_indi_node_functional_concept_ext_data(functional_ext)
            .predecessor_merge_cursors
            .get(&role)
            .is_some_and(|c| c.processed_succ_epoch != 0);
        if has_active_cursor {
            let cursor = calc_alg_context
                .process_context_mut()
                .sat_indi_node_functional_concept_ext_data_mut(functional_ext)
                .predecessor_merge_cursors
                .get_mut(&role)
                .expect("predecessor merge cursor checked present");
            if cursor.pending_recheck_preds.last() != Some(&pred) {
                cursor.pending_recheck_preds.push(pred);
            }
        }
    }

    pub(super) fn queue_predecessor_merging_if_required(
        &mut self,
        dest_indi_proc_sat_node: SatNodeId,
        resolved_indi_back_prop_hash: RoleBackwardSaturationPropagationHashId,
        role: RoleId,
        queue_functional_processing: bool,
        recheck_pred: Option<SatNodeId>,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        if let Some(pred) = recheck_pred {
            self.record_predecessor_merge_recheck(
                dest_indi_proc_sat_node,
                role,
                pred,
                calc_alg_context,
            );
        }
        if !calc_alg_context
            .process_context()
            .role_backward_sat_prop_hash(resolved_indi_back_prop_hash)
            .role_back_prop_data_hash
            .get(&role)
            .is_some_and(|d| d.role_predecessor_merging_queuing_required)
        {
            let succ_ext_data = calc_alg_context
                .process_context_mut()
                .sat_node_ext_successor_extension_data(dest_indi_proc_sat_node, false);
            if succ_ext_data.is_some() {
                let functional_ext = calc_alg_context
                    .process_context_mut()
                    .sat_successor_extension_functional_concepts_extension_data(
                        succ_ext_data,
                        false,
                    );
                if functional_ext.is_some() {
                    let copy_init_linker = calc_alg_context
                        .process_context()
                        .sat_indi_node_functional_concept_ext_data(functional_ext)
                        .copying_initializing_role_process_linker;
                    if calc_alg_context
                        .process_context_mut()
                        .copying_initializing_role_linker_contains(copy_init_linker, role)
                    {
                        if let Some(data) = calc_alg_context
                            .process_context_mut()
                            .role_backward_sat_prop_hash_mut(resolved_indi_back_prop_hash)
                            .role_back_prop_data_hash
                            .get_mut(&role)
                        {
                            data.role_predecessor_merging_queuing_required = true;
                        }
                    }
                }
            }
        }

        let queue_predecessor_merging = calc_alg_context
            .process_context_mut()
            .role_backward_saturation_propagation_hash_queue_predecessor_merging(
                resolved_indi_back_prop_hash,
                role,
                queue_functional_processing,
            );

        if queue_predecessor_merging {
            let mut dest_node = dest_indi_proc_sat_node;
            self.add_successor_extension_to_processing_queue(&mut dest_node, calc_alg_context);

            let succ_ext_data = calc_alg_context
                .process_context_mut()
                .sat_node_ext_successor_extension_data(dest_indi_proc_sat_node, false);
            if succ_ext_data.is_some() {
                let functional_ext = calc_alg_context
                    .process_context_mut()
                    .sat_successor_extension_functional_concepts_extension_data(
                        succ_ext_data,
                        false,
                    );
                if functional_ext.is_some()
                    && calc_alg_context
                        .process_context()
                        .sat_indi_node_functional_concept_ext_data(functional_ext)
                        .is_successor_extension_initialized()
                {
                    let predecessor_role_linker = calc_alg_context
                        .process_context()
                        .sat_indi_node_functional_concept_ext_data(functional_ext)
                        .linked_predecessor_added_role_process_linker;
                    if !Self::role_process_linker_chain_has_role(
                        predecessor_role_linker,
                        role,
                        calc_alg_context,
                    ) {
                        let old_head = predecessor_role_linker;
                        let reused = calc_alg_context
                            .processing_data_box_mut()
                            .take_remaining_role_saturation_process_linker();
                        let role_process_linker = if reused.is_some() {
                            let linker = super::satellites::RoleSaturationProcessLinkerId::new(
                                reused.raw,
                            );
                            calc_alg_context
                                .process_context_mut()
                                .role_sat_proc_linker_mut(linker)
                                .init_role_process_linker(role)
                                .set_next(old_head);
                            linker
                        } else {
                            let mut role_process_linker = RoleSaturationProcessLinker::new();
                            role_process_linker
                                .init_role_process_linker(role)
                                .set_next(old_head);
                            calc_alg_context
                                .process_context_mut()
                                .alloc_role_sat_proc_linker(role_process_linker)
                        };
                        calc_alg_context
                            .process_context_mut()
                            .sat_indi_node_functional_concept_ext_data_mut(functional_ext)
                            .linked_predecessor_added_role_process_linker = role_process_linker;
                    }
                }
            }
        }
    }

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::applyBackwardPropagationConcepts`.
    /// cpp 7101–7115.
    ///
    /// Replays each backward-propagation reapply descriptor on the source node by
    /// adding every operand of the descriptor's concept with operand polarity xor
    /// descriptor polarity.
    pub fn apply_backward_propagation_concepts(
        &mut self,
        mut source_indi_node: SatNodeId,
        mut back_prop_reapply_des_it: super::satellites::BackwardSaturationPropagationReapplyDescriptorId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        while back_prop_reapply_des_it.is_some() {
            let (reapply_con_sat_des, next_reapply) = {
                let reapply_ref = calc_alg_context
                    .process_context()
                    .backward_sat_prop_reapply_desc(back_prop_reapply_des_it);
                (
                    reapply_ref.get_reapply_concept_saturation_descriptor(),
                    reapply_ref.get_next(),
                )
            };
            let (reapply_concept, reapply_con_negation) = {
                let con_sat_des_ref = calc_alg_context
                    .process_context()
                    .con_sat_desc(reapply_con_sat_des);
                (
                    con_sat_des_ref.get_concept(),
                    con_sat_des_ref.get_negation(),
                )
            };
            let operands: Vec<(ConceptId, bool)> = calc_alg_context
                .ontology_arenas()
                .concept(reapply_concept)
                .get_operand_list()
                .iter()
                .map(|op| (op.target, op.negated ^ reapply_con_negation))
                .collect();
            for (op_concept, op_negation) in operands {
                self.add_concept_filtered_to_individual(
                    op_concept,
                    op_negation,
                    &mut source_indi_node,
                    calc_alg_context,
                );
            }
            back_prop_reapply_des_it = next_reapply;
        }
    }

    /// w6 (lane mode 2): the counterpart of `apply_backward_propagation_concepts`
    /// for the transitions in the shared set of the (node, role) entry: adds
    /// their operands to the source node. The set is read before the first
    /// addition; a transition that arrives during the additions finds the new
    /// link in its own rule application, as with the chain. Does nothing
    /// when the set is empty.
    pub fn apply_backward_propagation_set(
        &mut self,
        mut source_indi_node: SatNodeId,
        back_prop_hash: super::satellites::RoleBackwardSaturationPropagationHashId,
        role: RoleId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        let set = calc_alg_context
            .process_context()
            .role_backward_sat_prop_hash(back_prop_hash)
            .get_role_backward_propagation_data_hash()
            .get(&role)
            .map_or(0, |data| data.reapply_set);
        if set == 0 {
            return;
        }
        if calc_alg_context.process_context().sat_lane.mode >= 3 {
            self.lane_add_image(set, source_indi_node, calc_alg_context);
            return;
        }
        let descriptors = calc_alg_context
            .process_context()
            .sat_lane_set_descriptors(set);
        for con_des in descriptors {
            let concept = calc_alg_context
                .process_context()
                .con_sat_desc(con_des)
                .get_concept();
            let operands: smallvec::SmallVec<[super::super::model::substrate::NegLink<ConceptId>; 8]> = calc_alg_context
                .ontology_arenas()
                .concept(concept)
                .get_operand_list()
                .iter()
                .copied()
                .collect();
            for operand in operands {
                self.add_concept_filtered_to_individual(
                    operand.target,
                    operand.negated,
                    &mut source_indi_node,
                    calc_alg_context,
                );
            }
        }
    }

    fn role_process_linker_chain_has_role(
        mut linker: RoleSaturationProcessLinkerId,
        role: RoleId,
        calc_alg_context: &CalculationAlgorithmContextBase,
    ) -> bool {
        while linker.is_some() {
            let linker_ref = calc_alg_context
                .process_context()
                .role_sat_proc_linker(linker);
            if linker_ref.get_role() == role {
                return true;
            }
            linker = linker_ref.get_next();
        }
        false
    }
}

#[cfg(test)]
mod tests {
    use super::super::super::model::concept::Concept;
    use super::super::super::model::op::CCALL;
    use super::super::super::model::role::Role;
    use super::super::super::model::substrate::INVALID;
    use super::super::super::model::Id;
    use super::super::super::process::sat_node::IndividualSaturationProcessNode;
    use super::super::algorithm::SaturationTaskHandleAlgorithm;
    use super::*;

    fn role(ctx: &mut CalculationAlgorithmContextBase, tag: Cint64) -> RoleId {
        let mut role = Role::new();
        role.set_role_tag(tag);
        ctx.ontology_arenas_mut().alloc_role(role)
    }

    fn atom(ctx: &mut CalculationAlgorithmContextBase, tag: Cint64) -> ConceptId {
        let mut concept = Concept::new();
        concept.set_concept_tag(tag);
        ctx.ontology_arenas_mut().alloc_concept(concept)
    }

    fn concept_with_operand(
        ctx: &mut CalculationAlgorithmContextBase,
        tag: Cint64,
        operand: ConceptId,
        operand_negated: bool,
    ) -> ConceptId {
        let mut concept = Concept::new();
        concept.set_concept_tag(tag);
        concept.add_operand_linker(operand, operand_negated);
        ctx.ontology_arenas_mut().alloc_concept(concept)
    }

    fn add_self_indirect_super_role(ctx: &mut CalculationAlgorithmContextBase, role: RoleId) {
        ctx.ontology_arenas_mut()
            .role_mut(role)
            .add_indirect_super_role_linker(super::super::super::model::substrate::NegLink {
                target: role,
                negated: false,
            });
    }

    fn add_negated_indirect_super_role(
        ctx: &mut CalculationAlgorithmContextBase,
        role: RoleId,
        super_role: RoleId,
    ) {
        ctx.ontology_arenas_mut()
            .role_mut(role)
            .add_indirect_super_role_linker(super::super::super::model::substrate::NegLink {
                target: super_role,
                negated: true,
            });
    }

    fn active_successor(
        ctx: &mut CalculationAlgorithmContextBase,
        succ_count: Cint64,
    ) -> SaturationSuccessorDataId {
        let succ = ctx
            .process_context_mut()
            .alloc_sat_succ_data(super::super::satellites::SaturationSuccessorData::new());
        ctx.process_context_mut()
            .sat_succ_data_mut(succ)
            .set_successor_count(succ_count)
            .set_active_count(1);
        succ
    }

    fn set_sat_label_count(
        ctx: &mut CalculationAlgorithmContextBase,
        node: SatNodeId,
        count: Cint64,
    ) {
        let label_set = ctx
            .process_context_mut()
            .sat_node_reapply_concept_saturation_label_set(node, true);
        ctx.process_context_mut()
            .reapply_con_sat_label_set_mut(label_set)
            .concept_count = count;
    }

    #[test]
    fn s06_install_functionality_extension_creates_backward_prop_requirement() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();
        let role = role(&mut ctx, 601);
        let mut node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(603));

        assert!(
            algo.install_successor_predecessor_role_functionality_concepts_extension(
                &mut node, role, &mut ctx
            )
        );

        let back_hash = ctx.process_context().sat_node(node).role_back_prop_hash;
        let data = ctx
            .process_context()
            .role_backward_sat_prop_hash(back_hash)
            .get_role_backward_propagation_data_hash()
            .get(&role)
            .expect("role bucket should be created");
        assert!(data.role_predecessor_merging_queuing_required);
        assert!(ctx
            .process_context_mut()
            .sat_node_ext_linked_role_successor_hash(node, false)
            .is_none());
    }

    #[test]
    fn s06_install_functionality_extension_updates_existing_linked_successor_bucket() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();
        let role = role(&mut ctx, 611);
        let mut node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(613));
        let linked_hash = ctx
            .process_context_mut()
            .sat_node_ext_linked_role_successor_hash(node, true);

        assert!(
            algo.install_successor_predecessor_role_functionality_concepts_extension(
                &mut node, role, &mut ctx
            )
        );

        let succ_data = ctx
            .process_context()
            .linked_role_sat_succ_hash(linked_hash)
            .get_linked_role_successor_data(role);
        assert!(
            ctx.process_context()
                .linked_role_sat_succ_data(succ_data)
                .role_functional_concepts_queuing_required
        );
        let back_hash = ctx.process_context().sat_node(node).role_back_prop_hash;
        assert!(
            ctx.process_context()
                .role_backward_sat_prop_hash(back_hash)
                .get_role_backward_propagation_data_hash()
                .get(&role)
                .unwrap()
                .role_predecessor_merging_queuing_required
        );
    }

    #[test]
    fn s06_install_functionality_extension_is_idempotent() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();
        let role = role(&mut ctx, 621);
        let mut node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(623));
        ctx.process_context_mut()
            .sat_node_ext_linked_role_successor_hash(node, true);

        assert!(
            algo.install_successor_predecessor_role_functionality_concepts_extension(
                &mut node, role, &mut ctx
            )
        );
        assert!(
            !algo.install_successor_predecessor_role_functionality_concepts_extension(
                &mut node, role, &mut ctx
            )
        );
    }

    #[test]
    fn s06_update_functional_extensions_without_linked_hash_returns_false() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();
        let role = role(&mut ctx, 631);
        let mut node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(633));

        assert!(
            !algo.update_successor_role_functional_concepts_extensions(&mut node, role, &mut ctx)
        );
    }

    #[test]
    fn s06_update_functional_extensions_without_role_bucket_returns_false() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();
        let role = role(&mut ctx, 641);
        let mut node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(643));
        ctx.process_context_mut()
            .sat_node_ext_linked_role_successor_hash(node, true);

        assert!(
            !algo.update_successor_role_functional_concepts_extensions(&mut node, role, &mut ctx)
        );
    }

    #[test]
    fn s06_update_functional_extensions_clears_processing_flag_for_single_successor() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();
        let role = role(&mut ctx, 651);
        let mut node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(653));
        let linked_hash = ctx
            .process_context_mut()
            .sat_node_ext_linked_role_successor_hash(node, true);
        let succ_data =
            ctx.process_context_mut()
                .linked_role_successor_data(linked_hash, role, true);
        ctx.process_context_mut()
            .linked_role_sat_succ_data_mut(succ_data)
            .set_successor_count(1);
        {
            let succ_data_ref = ctx
                .process_context_mut()
                .linked_role_sat_succ_data_mut(succ_data);
            succ_data_ref.role_functional_concepts_queuing_required = true;
            succ_data_ref.role_functional_concepts_processing_queued = true;
        }

        assert!(
            !algo.update_successor_role_functional_concepts_extensions(&mut node, role, &mut ctx)
        );
        let succ_data_ref = ctx.process_context().linked_role_sat_succ_data(succ_data);
        assert!(succ_data_ref.role_functional_concepts_queuing_required);
        assert!(!succ_data_ref.role_functional_concepts_processing_queued);
    }

    #[test]
    fn s06_update_qualified_functional_extensions_without_linked_hash_returns_false() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();
        let role = role(&mut ctx, 652);
        let mut node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(654));

        assert!(
            !algo.update_successor_role_qualified_functional_concepts_extensions(
                &mut node, role, INVALID, &mut ctx
            )
        );
    }

    #[test]
    fn s06_update_qualified_functional_extensions_without_role_bucket_returns_false() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();
        let role = role(&mut ctx, 656);
        let mut node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(658));
        ctx.process_context_mut()
            .sat_node_ext_linked_role_successor_hash(node, true);

        assert!(
            !algo.update_successor_role_qualified_functional_concepts_extensions(
                &mut node, role, INVALID, &mut ctx
            )
        );
    }

    #[test]
    fn s06_update_qualified_functional_extensions_ignores_single_successor() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();
        let role = role(&mut ctx, 660);
        let mut node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(662));
        let linked_hash = ctx
            .process_context_mut()
            .sat_node_ext_linked_role_successor_hash(node, true);
        let succ_data =
            ctx.process_context_mut()
                .linked_role_successor_data(linked_hash, role, true);
        ctx.process_context_mut()
            .linked_role_sat_succ_data_mut(succ_data)
            .set_successor_count(1);

        assert!(
            !algo.update_successor_role_qualified_functional_concepts_extensions(
                &mut node, role, INVALID, &mut ctx
            )
        );
        assert_eq!(
            ctx.process_context()
                .linked_role_sat_succ_data(succ_data)
                .get_successor_count(),
            1
        );
    }

    #[test]
    fn s06_update_qualified_functional_extensions_delegates_multi_successor_boundary() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();
        let role = role(&mut ctx, 664);
        let mut node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(666));
        let linked_hash = ctx
            .process_context_mut()
            .sat_node_ext_linked_role_successor_hash(node, true);
        let succ_data =
            ctx.process_context_mut()
                .linked_role_successor_data(linked_hash, role, true);
        ctx.process_context_mut()
            .linked_role_sat_succ_data_mut(succ_data)
            .set_successor_count(2);

        assert!(
            !algo.update_successor_role_qualified_functional_concepts_extensions(
                &mut node, role, INVALID, &mut ctx
            )
        );
        assert_eq!(
            ctx.process_context()
                .linked_role_sat_succ_data(succ_data)
                .get_successor_count(),
            2
        );
    }

    #[test]
    fn s06_update_all_worker_adds_required_cardinality_and_all_operands() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();
        let base_role = role(&mut ctx, 654);
        let creation_role = role(&mut ctx, 655);
        let operand = atom(&mut ctx, 656);
        let mut all_concept = Concept::new();
        all_concept
            .set_operator_code(CCALL)
            .add_operand_linker(operand, false)
            .set_operand_count(1);
        let all_concept = ctx.ontology_arenas_mut().alloc_concept(all_concept);
        let mut node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(657));
        let succ_node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(658));
        let succ_data = ctx.process_context_mut().alloc_linked_role_sat_succ_data(
            super::super::satellites::LinkedRoleSaturationSuccessorData::new(),
        );
        let succ = active_successor(&mut ctx, 3);
        {
            let succ_ref = ctx.process_context_mut().sat_succ_data_mut(succ);
            succ_ref.set_successor_individual_node(succ_node);
        }
        ctx.process_context_mut()
            .sat_succ_push_creation_role(succ, super::super::super::model::substrate::NegLink {
                target: creation_role,
                negated: false,
            });
        ctx.process_context_mut()
            .linked_role_sat_succ_data_mut(succ_data)
            .set_last_successor_link_data(succ);
        let mut descriptor = super::super::satellites::ConceptSaturationDescriptor::new();
        descriptor.init_concept_saturation_descriptor(all_concept, false);
        let descriptor = ctx.process_context_mut().alloc_con_sat_desc(descriptor);
        let mut reapply =
            super::super::satellites::BackwardSaturationPropagationReapplyDescriptor::new();
        reapply.init_backward_propagation_reapply_descriptor(descriptor);
        let reapply = ctx
            .process_context_mut()
            .alloc_backward_sat_prop_reapply_desc(reapply);
        let mut back_prop_data = RoleBackwardSaturationPropagationHashData::new();
        back_prop_data.reapply_linker = reapply;

        algo.update_successor_role_all_concepts_extensions_for_succ_data(
            &mut node,
            base_role,
            succ_data,
            back_prop_data,
            &mut ctx,
        );

        let all_ext = ctx
            .process_context_mut()
            .sat_node_all_concepts_extension_data(node, false);
        let linked_all = ctx
            .process_context_mut()
            .sat_all_linked_successor_individual_concepts_extension_data(all_ext, succ_node, false);
        let role_ext = ctx
            .process_context_mut()
            .sat_role_successor_all_concept_extension_data(linked_all, creation_role, false);
        let role_ext_ref = ctx
            .process_context()
            .sat_successor_all_concept_ext_data(role_ext);
        assert_eq!(role_ext_ref.required_successor_count, 3);
        assert!(role_ext_ref.is_extension_processing_queued());
        assert_eq!(
            ctx.process_context()
                .sat_indi_node_all_concept_ext_data(all_ext)
                .get_extension_process_data_linker(),
            role_ext
        );
        let map = ctx
            .process_context()
            .sat_successor_concept_extension_map(role_ext_ref.get_successor_concept_extension_map())
            .get_successor_concept_extension_map();
        assert!(map.get(&656).unwrap().positive);
        let succ_ext = ctx
            .process_context()
            .linked_role_sat_succ_data(succ_data)
            .extension_data;
        assert_eq!(
            ctx.process_context()
                .sat_succ_ext_data(succ_ext)
                .get_last_examined_link_linker(),
            succ
        );
        assert_eq!(
            ctx.process_context()
                .sat_succ_ext_data(succ_ext)
                .get_last_examined_all_concept_reapply_descriptor(),
            reapply
        );
    }

    #[test]
    fn s06_update_all_dispatcher_clears_role_processing_flags() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();
        let role = role(&mut ctx, 659);
        let operand = atom(&mut ctx, 660);
        let mut all_concept = Concept::new();
        all_concept
            .set_operator_code(CCALL)
            .add_operand_linker(operand, false)
            .set_operand_count(1);
        let all_concept = ctx.ontology_arenas_mut().alloc_concept(all_concept);
        let mut node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(661));
        let succ_node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(662));
        let linked_hash = ctx
            .process_context_mut()
            .sat_node_ext_linked_role_successor_hash(node, true);
        let succ_data =
            ctx.process_context_mut()
                .linked_role_successor_data(linked_hash, role, true);
        let succ = active_successor(&mut ctx, 1);
        {
            let succ_ref = ctx.process_context_mut().sat_succ_data_mut(succ);
            succ_ref.set_successor_individual_node(succ_node);
        }
        ctx.process_context_mut()
            .sat_succ_push_creation_role(succ, super::super::super::model::substrate::NegLink {
                target: role,
                negated: false,
            });
        {
            let succ_data_ref = ctx
                .process_context_mut()
                .linked_role_sat_succ_data_mut(succ_data);
            succ_data_ref.set_last_successor_link_data(succ);
            succ_data_ref.role_all_concepts_processing_queued = true;
        }
        let mut descriptor = super::super::satellites::ConceptSaturationDescriptor::new();
        descriptor.init_concept_saturation_descriptor(all_concept, false);
        let descriptor = ctx.process_context_mut().alloc_con_sat_desc(descriptor);
        let mut reapply =
            super::super::satellites::BackwardSaturationPropagationReapplyDescriptor::new();
        reapply.init_backward_propagation_reapply_descriptor(descriptor);
        let reapply = ctx
            .process_context_mut()
            .alloc_backward_sat_prop_reapply_desc(reapply);
        let back_hash = ctx
            .process_context_mut()
            .sat_node_role_backward_propagation_hash(node, true);
        {
            let back_data = ctx
                .process_context_mut()
                .role_backward_sat_prop_hash_mut(back_hash)
                .get_role_backward_propagation_data_hash_mut()
                .entry(role)
                .or_default();
            back_data.reapply_linker = reapply;
            back_data.role_all_concepts_processing_queued = true;
        }

        algo.update_successor_role_all_concepts_extensions(&mut node, role, &mut ctx);

        assert!(
            !ctx.process_context()
                .linked_role_sat_succ_data(succ_data)
                .role_all_concepts_processing_queued
        );
        assert!(
            !ctx.process_context()
                .role_backward_sat_prop_hash(back_hash)
                .get_role_backward_propagation_data_hash()
                .get(&role)
                .unwrap()
                .role_all_concepts_processing_queued
        );
    }

    #[test]
    fn s06_update_all_extensions_rewires_positive_super_role() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();
        let role = role(&mut ctx, 663);
        add_self_indirect_super_role(&mut ctx, role);
        let operand = atom(&mut ctx, 664);
        let mut node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(665));
        let succ_node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(666));
        ctx.process_context_mut()
            .sat_node_ext_linked_role_successor_hash(node, true);
        let all_ext = ctx
            .process_context_mut()
            .sat_node_all_concepts_extension_data(node, true);
        let linked = ctx
            .process_context_mut()
            .sat_all_linked_successor_individual_concepts_extension_data(all_ext, succ_node, true);
        let role_ext = ctx
            .process_context_mut()
            .sat_role_successor_all_concept_extension_data(linked, role, true);
        let map = ctx
            .process_context()
            .sat_successor_all_concept_ext_data(role_ext)
            .get_successor_concept_extension_map();
        ctx.process_context_mut()
            .sat_successor_concept_extension_map_mut(map)
            .add_extension_concept(operand, false, 664);
        ctx.process_context_mut()
            .sat_successor_all_concept_ext_data_mut(role_ext)
            .add_required_successor_cardinality(2);
        ctx.process_context_mut()
            .sat_successor_all_concept_ext_data_mut(role_ext)
            .set_extension_processing_queued(true);
        ctx.process_context_mut()
            .sat_indi_node_all_concept_ext_data_mut(all_ext)
            .add_extension_process_data(role_ext);

        assert!(algo.update_successor_all_concepts_extensions(&mut node, &mut ctx));

        let resolved = ctx
            .process_context()
            .sat_successor_all_concept_ext_data(role_ext)
            .get_last_resolved_individual_node();
        assert!(resolved.is_some());
        assert_ne!(resolved, succ_node);
        assert_eq!(
            ctx.process_context()
                .sat_successor_all_concept_ext_data(role_ext)
                .get_last_connected_successor_cardinality(),
            2
        );
        assert!(!ctx
            .process_context()
            .sat_successor_all_concept_ext_data(role_ext)
            .is_extension_processing_queued());
        assert!(ctx
            .process_context()
            .sat_node(resolved)
            .get_non_inverse_connected_individual_node_linker()
            .contains(&node));
        let linked_hash = ctx
            .process_context_mut()
            .sat_node_ext_linked_role_successor_hash(node, false);
        assert!(ctx
            .process_context()
            .linked_role_successor_hash_has_active_linked_successor(
                linked_hash,
                role,
                resolved,
                Some(role),
                2,
            ));
    }

    #[test]
    fn s06_update_all_extensions_installs_backward_link_for_negated_super_role() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();
        let role_id = role(&mut ctx, 667);
        let super_role = role(&mut ctx, 668);
        add_negated_indirect_super_role(&mut ctx, role_id, super_role);
        let operand = atom(&mut ctx, 669);
        let mut node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(670));
        let succ_node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(671));
        ctx.process_context_mut()
            .sat_node_ext_linked_role_successor_hash(node, true);
        let all_ext = ctx
            .process_context_mut()
            .sat_node_all_concepts_extension_data(node, true);
        let linked = ctx
            .process_context_mut()
            .sat_all_linked_successor_individual_concepts_extension_data(all_ext, succ_node, true);
        let role_ext = ctx
            .process_context_mut()
            .sat_role_successor_all_concept_extension_data(linked, role_id, true);
        let map = ctx
            .process_context()
            .sat_successor_all_concept_ext_data(role_ext)
            .get_successor_concept_extension_map();
        ctx.process_context_mut()
            .sat_successor_concept_extension_map_mut(map)
            .add_extension_concept(operand, false, 669);
        ctx.process_context_mut()
            .sat_successor_all_concept_ext_data_mut(role_ext)
            .add_required_successor_cardinality(1);
        ctx.process_context_mut()
            .sat_successor_all_concept_ext_data_mut(role_ext)
            .set_extension_processing_queued(true);
        ctx.process_context_mut()
            .sat_indi_node_all_concept_ext_data_mut(all_ext)
            .add_extension_process_data(role_ext);

        assert!(algo.update_successor_all_concepts_extensions(&mut node, &mut ctx));

        let resolved = ctx
            .process_context()
            .sat_successor_all_concept_ext_data(role_ext)
            .get_last_resolved_individual_node();
        assert!(resolved.is_some());
        let back_hash = ctx.process_context().sat_node(resolved).role_back_prop_hash;
        let back_data = ctx
            .process_context()
            .role_backward_sat_prop_hash(back_hash)
            .get_role_backward_propagation_data_hash()
            .get(&super_role)
            .expect("negated super-role should install backward propagation data");
        assert_eq!(
            ctx.process_context()
                .backward_sat_prop_link(back_data.link_linker)
                .get_source_individual(),
            node
        );
        assert!(!ctx
            .process_context()
            .sat_node(resolved)
            .get_non_inverse_connected_individual_node_linker()
            .contains(&node));
    }

    #[test]
    fn s06_update_functional_worker_ignores_only_value_nominal_successors() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();
        let role = role(&mut ctx, 661);
        let mut node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(663));
        ctx.process_context_mut()
            .sat_node_ext_linked_role_successor_hash(node, true);
        let succ_data = ctx.process_context_mut().alloc_linked_role_sat_succ_data(
            super::super::satellites::LinkedRoleSaturationSuccessorData::new(),
        );
        let succ_a = active_successor(&mut ctx, 1);
        let succ_b = active_successor(&mut ctx, 1);
        ctx.process_context_mut()
            .sat_succ_data_mut(succ_a)
            .set_next(succ_b);
        ctx.process_context_mut()
            .sat_succ_data_mut(succ_a)
            .value_nominal_connection = true;
        ctx.process_context_mut()
            .sat_succ_data_mut(succ_b)
            .value_nominal_connection = true;
        ctx.process_context_mut()
            .linked_role_sat_succ_data_mut(succ_data)
            .set_last_successor_link_data(succ_a);

        assert!(
            !algo.update_successor_role_functional_concepts_extensions_for_succ_data(
                &mut node, role, succ_data, &mut ctx
            )
        );
    }

    #[test]
    fn s06_update_functional_worker_stops_when_max_cardinality_exceeds_one() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();
        let role = role(&mut ctx, 671);
        let mut node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(673));
        ctx.process_context_mut()
            .sat_node_ext_linked_role_successor_hash(node, true);
        let succ_data = ctx.process_context_mut().alloc_linked_role_sat_succ_data(
            super::super::satellites::LinkedRoleSaturationSuccessorData::new(),
        );
        let succ_a = active_successor(&mut ctx, 1);
        let succ_b = active_successor(&mut ctx, 2);
        ctx.process_context_mut()
            .sat_succ_data_mut(succ_a)
            .set_next(succ_b);
        ctx.process_context_mut()
            .linked_role_sat_succ_data_mut(succ_data)
            .set_last_successor_link_data(succ_a);

        assert!(
            !algo.update_successor_role_functional_concepts_extensions_for_succ_data(
                &mut node, role, succ_data, &mut ctx
            )
        );
    }

    #[test]
    fn s06_update_functional_worker_obeys_last_examined_cursor() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();
        let role = role(&mut ctx, 681);
        let mut node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(683));
        ctx.process_context_mut()
            .sat_node_ext_linked_role_successor_hash(node, true);
        let succ_data = ctx.process_context_mut().alloc_linked_role_sat_succ_data(
            super::super::satellites::LinkedRoleSaturationSuccessorData::new(),
        );
        let succ_a = active_successor(&mut ctx, 1);
        ctx.process_context_mut()
            .linked_role_sat_succ_data_mut(succ_data)
            .set_last_successor_link_data(succ_a);
        let functional_ext = ctx
            .process_context_mut()
            .sat_node_functional_concepts_extension_data(node, true);
        let role_func_data = ctx
            .process_context_mut()
            .sat_functional_successor_concepts_extension_data(functional_ext, role, true);
        ctx.process_context_mut()
            .sat_successor_functional_concept_ext_data_mut(role_func_data)
            .set_last_examined_linked_successor_data(succ_a);

        assert!(
            !algo.update_successor_role_functional_concepts_extensions_for_succ_data(
                &mut node, role, succ_data, &mut ctx
            )
        );
        assert_eq!(
            ctx.process_context()
                .sat_successor_functional_concept_ext_data(role_func_data)
                .get_last_examined_linked_successor_data(),
            succ_a
        );
    }

    #[test]
    fn s06_install_backward_propagation_link_prepends_and_deduplicates_head_source() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();
        let role = role(&mut ctx, 685);
        let source = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(686));
        let dest = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(687));
        let mut link = BackwardSaturationPropagationLink::new();
        link.init_backward_propagation_link(source, role);
        let link = ctx.process_context_mut().alloc_backward_sat_prop_link(link);

        assert!(
            algo.install_backward_propagation_link(source, dest, role, link, true, true, &mut ctx)
        );
        let hash = ctx.process_context().sat_node(dest).role_back_prop_hash;
        let head = ctx
            .process_context()
            .role_backward_sat_prop_hash(hash)
            .get_role_backward_propagation_data_hash()
            .get(&role)
            .unwrap()
            .link_linker;
        assert_eq!(head, link);
        assert_eq!(
            ctx.process_context()
                .backward_sat_prop_link(head)
                .get_source_individual(),
            source
        );
        let link_count_after_first = ctx.process_context().backward_sat_prop_link_count();

        let mut duplicate = BackwardSaturationPropagationLink::new();
        duplicate.init_backward_propagation_link(source, role);
        let duplicate = ctx
            .process_context_mut()
            .alloc_backward_sat_prop_link(duplicate);
        assert!(!algo.install_backward_propagation_link(
            source, dest, role, duplicate, true, true, &mut ctx
        ));
        assert_eq!(
            ctx.process_context()
                .role_backward_sat_prop_hash(hash)
                .get_role_backward_propagation_data_hash()
                .get(&role)
                .unwrap()
                .link_linker,
            link
        );
        assert_eq!(
            ctx.process_context().backward_sat_prop_link_count(),
            link_count_after_first,
            "a rejected tail candidate must be reclaimed"
        );
    }

    #[test]
    fn s06_install_backward_propagation_link_queues_functional_predecessor_role() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();
        let role = role(&mut ctx, 688);
        let source = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(689));
        let dest = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(690));
        let hash = ctx
            .process_context_mut()
            .sat_node_role_backward_propagation_hash(dest, true);
        ctx.process_context_mut()
            .role_backward_sat_prop_hash_mut(hash)
            .get_role_backward_propagation_data_hash_mut()
            .entry(role)
            .or_default()
            .role_predecessor_merging_queuing_required = true;
        let functional_ext = ctx
            .process_context_mut()
            .sat_node_functional_concepts_extension_data(dest, true);
        ctx.process_context_mut()
            .sat_indi_node_functional_concept_ext_data_mut(functional_ext)
            .set_successor_extension_initialized(true);
        let mut link = BackwardSaturationPropagationLink::new();
        link.init_backward_propagation_link(source, role);
        let link = ctx.process_context_mut().alloc_backward_sat_prop_link(link);

        assert!(
            algo.install_backward_propagation_link(source, dest, role, link, true, true, &mut ctx)
        );

        let data = ctx
            .process_context()
            .role_backward_sat_prop_hash(hash)
            .get_role_backward_propagation_data_hash()
            .get(&role)
            .unwrap();
        assert!(data.role_predecessor_merging_processing_queued);
        let predecessor_linker = ctx
            .process_context()
            .sat_indi_node_functional_concept_ext_data(functional_ext)
            .linked_predecessor_added_role_process_linker;
        assert_eq!(
            ctx.process_context()
                .role_sat_proc_linker(predecessor_linker)
                .get_role(),
            role
        );
    }

    #[test]
    fn s06_install_backward_propagation_link_replays_reapply_descriptor_operands() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();
        let role = role(&mut ctx, 692);
        let operand = atom(&mut ctx, 694);
        let reapply_concept = concept_with_operand(&mut ctx, 696, operand, false);
        let source = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(698));
        let dest = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(700));
        let source_label = ctx
            .process_context_mut()
            .sat_node_reapply_concept_saturation_label_set(source, true);
        let mut descriptor = super::super::satellites::ConceptSaturationDescriptor::new();
        descriptor.init_concept_saturation_descriptor(reapply_concept, true);
        let descriptor = ctx.process_context_mut().alloc_con_sat_desc(descriptor);
        let mut reapply =
            super::super::satellites::BackwardSaturationPropagationReapplyDescriptor::new();
        reapply.init_backward_propagation_reapply_descriptor(descriptor);
        let reapply = ctx
            .process_context_mut()
            .alloc_backward_sat_prop_reapply_desc(reapply);
        let hash = ctx
            .process_context_mut()
            .sat_node_role_backward_propagation_hash(dest, true);
        ctx.process_context_mut()
            .role_backward_sat_prop_hash_mut(hash)
            .get_role_backward_propagation_data_hash_mut()
            .entry(role)
            .or_default()
            .reapply_linker = reapply;
        let mut link = BackwardSaturationPropagationLink::new();
        link.init_backward_propagation_link(source, role);
        let link = ctx.process_context_mut().alloc_backward_sat_prop_link(link);

        assert!(
            algo.install_backward_propagation_link(source, dest, role, link, true, false, &mut ctx)
        );

        let mut added_descriptor = super::super::satellites::ConceptSaturationDescriptorId::NONE;
        let mut imp_reapply =
            super::super::satellites::ImplicationReapplyConceptSaturationDescriptorId::NONE;
        let operand_tag = ctx.ontology_arenas().concept(operand).get_concept_tag();
        assert!(ctx
            .process_context()
            .sat_label_get_concept_saturation_descriptor_by_tag(source_label, operand_tag,
                &mut added_descriptor,
                &mut imp_reapply,
            ));
        assert!(ctx
            .process_context()
            .con_sat_desc(added_descriptor)
            .get_negation());
    }

    #[test]
    fn s06_update_predecessor_functional_clears_processing_flag_and_dispatches_to_boundary() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();
        let role = role(&mut ctx, 711);
        let mut node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(713));
        let pred = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(715));
        let succ_node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(717));
        let mut back_link = BackwardSaturationPropagationLink::new();
        back_link.init_backward_propagation_link(pred, role);
        let back_link = ctx
            .process_context_mut()
            .alloc_backward_sat_prop_link(back_link);
        let back_hash = ctx
            .process_context_mut()
            .sat_node_role_backward_propagation_hash(node, true);
        {
            let data = ctx
                .process_context_mut()
                .role_backward_sat_prop_hash_mut(back_hash)
                .get_role_backward_propagation_data_hash_mut()
                .entry(role)
                .or_default();
            data.role_predecessor_merging_queuing_required = true;
            data.role_predecessor_merging_processing_queued = true;
            data.link_linker = back_link;
        }
        let linked_hash = ctx
            .process_context_mut()
            .sat_node_ext_linked_role_successor_hash(node, true);
        let succ_data =
            ctx.process_context_mut()
                .linked_role_successor_data(linked_hash, role, true);
        let active_succ = active_successor(&mut ctx, 1);
        ctx.process_context_mut()
            .sat_succ_data_mut(active_succ)
            .set_successor_individual_node(succ_node);
        {
            let succ_data_ref = ctx
                .process_context_mut()
                .linked_role_sat_succ_data_mut(succ_data);
            succ_data_ref.set_successor_count(1);
            succ_data_ref.set_last_successor_link_data(active_succ);
        }

        assert!(
            !algo.update_predecessor_role_functional_concepts_extensions(&mut node, role, &mut ctx)
        );

        let data = ctx
            .process_context()
            .role_backward_sat_prop_hash(back_hash)
            .get_role_backward_propagation_data_hash()
            .get(&role)
            .unwrap();
        assert!(data.role_predecessor_merging_queuing_required);
        assert!(!data.role_predecessor_merging_processing_queued);
    }

    #[test]
    fn s06_update_functional_worker_builds_and_releases_merge_linker_head() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();
        let role = role(&mut ctx, 691);
        add_self_indirect_super_role(&mut ctx, role);
        let mut node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(693));
        ctx.process_context_mut()
            .sat_node_mut(node)
            .init_individual_saturation_process_node(693, Id::NONE, Id::NONE);
        let linked_hash = ctx
            .process_context_mut()
            .sat_node_ext_linked_role_successor_hash(node, true);
        let succ_data =
            ctx.process_context_mut()
                .linked_role_successor_data(linked_hash, role, true);
        let succ_node_a = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(695));
        let succ_node_b = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(697));
        ctx.process_context_mut()
            .sat_node_mut(succ_node_a)
            .init_individual_saturation_process_node(695, Id::NONE, Id::NONE);
        ctx.process_context_mut()
            .sat_node_mut(succ_node_b)
            .init_individual_saturation_process_node(697, Id::NONE, Id::NONE);
        set_sat_label_count(&mut ctx, succ_node_a, 1);
        set_sat_label_count(&mut ctx, succ_node_b, 3);
        let succ_a = active_successor(&mut ctx, 1);
        let succ_b = active_successor(&mut ctx, 1);
        {
            let succ_a_ref = ctx.process_context_mut().sat_succ_data_mut(succ_a);
            succ_a_ref.set_next(succ_b);
            succ_a_ref.set_successor_individual_node(succ_node_a);
        }
        ctx.process_context_mut()
            .sat_succ_push_creation_role(succ_a, super::super::super::model::substrate::NegLink {
                target: role,
                negated: false,
            });
        {
            let succ_b_ref = ctx.process_context_mut().sat_succ_data_mut(succ_b);
            succ_b_ref.set_successor_individual_node(succ_node_b);
        }
        ctx.process_context_mut()
            .sat_succ_push_creation_role(succ_b, super::super::super::model::substrate::NegLink {
                target: role,
                negated: false,
            });
        {
            let succ_data_ref = ctx
                .process_context_mut()
                .linked_role_sat_succ_data_mut(succ_data);
            succ_data_ref.set_last_successor_link_data(succ_a);
            succ_data_ref
                .get_successor_node_data_map_mut()
                .insert(695, succ_a);
            succ_data_ref
                .get_successor_node_data_map_mut()
                .insert(697, succ_b);
        }

        assert!(
            algo.update_successor_role_functional_concepts_extensions_for_succ_data(
                &mut node, role, succ_data, &mut ctx
            )
        );
        let released_head = ctx
            .processing_data_box()
            .remaining_individual_successor_link_data_linker();
        assert!(released_head.is_some());
        let released_head_ref = ctx
            .process_context()
            .indi_sat_succ_link_data_linker(released_head);
        assert_eq!(released_head_ref.get_data(), succ_b);
        assert!(released_head_ref.get_next().is_none());
        let functional_ext = ctx
            .process_context_mut()
            .sat_node_functional_concepts_extension_data(node, false);
        let role_func_data = ctx
            .process_context_mut()
            .sat_functional_successor_concepts_extension_data(functional_ext, role, false);
        let resolved_node = ctx
            .process_context()
            .sat_successor_functional_concept_ext_data(role_func_data)
            .get_last_resolved_individual_node();
        assert_eq!(resolved_node, succ_node_a);
        assert_ne!(resolved_node, succ_node_b);
        assert!(ctx
            .process_context()
            .linked_role_successor_hash_has_active_linked_successor(
                linked_hash,
                role,
                succ_node_a,
                Some(role),
                1,
            ));
        assert!(!ctx
            .process_context()
            .linked_role_successor_hash_has_active_linked_successor(
                linked_hash,
                role,
                succ_node_b,
                Some(role),
                1,
            ));
        assert_eq!(
            ctx.process_context()
                .sat_succ_data(succ_b)
                .get_active_count(),
            0
        );
    }

    #[test]
    fn s06_update_functional_worker_installs_backward_link_for_negated_creation_super_role() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();
        let role_id = role(&mut ctx, 701);
        let creation_role = role(&mut ctx, 702);
        let super_role = role(&mut ctx, 703);
        add_negated_indirect_super_role(&mut ctx, creation_role, super_role);
        let mut node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(705));
        ctx.process_context_mut()
            .sat_node_mut(node)
            .init_individual_saturation_process_node(705, Id::NONE, Id::NONE);
        let linked_hash = ctx
            .process_context_mut()
            .sat_node_ext_linked_role_successor_hash(node, true);
        let succ_data =
            ctx.process_context_mut()
                .linked_role_successor_data(linked_hash, role_id, true);
        let succ_node_a = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(707));
        let succ_node_b = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(709));
        ctx.process_context_mut()
            .sat_node_mut(succ_node_a)
            .init_individual_saturation_process_node(707, Id::NONE, Id::NONE);
        ctx.process_context_mut()
            .sat_node_mut(succ_node_b)
            .init_individual_saturation_process_node(709, Id::NONE, Id::NONE);
        set_sat_label_count(&mut ctx, succ_node_a, 2);
        set_sat_label_count(&mut ctx, succ_node_b, 1);
        let succ_a = active_successor(&mut ctx, 1);
        let succ_b = active_successor(&mut ctx, 1);
        {
            let succ_a_ref = ctx.process_context_mut().sat_succ_data_mut(succ_a);
            succ_a_ref.set_next(succ_b);
            succ_a_ref.set_successor_individual_node(succ_node_a);
        }
        ctx.process_context_mut()
            .sat_succ_push_creation_role(succ_a, super::super::super::model::substrate::NegLink {
                target: creation_role,
                negated: false,
            });
        {
            let succ_b_ref = ctx.process_context_mut().sat_succ_data_mut(succ_b);
            succ_b_ref.set_successor_individual_node(succ_node_b);
        }
        ctx.process_context_mut()
            .sat_succ_push_creation_role(succ_b, super::super::super::model::substrate::NegLink {
                target: creation_role,
                negated: false,
            });
        {
            let succ_data_ref = ctx
                .process_context_mut()
                .linked_role_sat_succ_data_mut(succ_data);
            succ_data_ref.set_last_successor_link_data(succ_a);
            succ_data_ref
                .get_successor_node_data_map_mut()
                .insert(707, succ_a);
            succ_data_ref
                .get_successor_node_data_map_mut()
                .insert(709, succ_b);
        }

        assert!(
            algo.update_successor_role_functional_concepts_extensions_for_succ_data(
                &mut node, role_id, succ_data, &mut ctx
            )
        );

        let resolved_node = {
            let functional_ext = ctx
                .process_context_mut()
                .sat_node_functional_concepts_extension_data(node, false);
            let role_func_data = ctx
                .process_context_mut()
                .sat_functional_successor_concepts_extension_data(functional_ext, role_id, false);
            ctx.process_context()
                .sat_successor_functional_concept_ext_data(role_func_data)
                .get_last_resolved_individual_node()
        };
        assert_eq!(resolved_node, succ_node_a);
        let hash = ctx
            .process_context()
            .sat_node(resolved_node)
            .role_back_prop_hash;
        let head = ctx
            .process_context()
            .role_backward_sat_prop_hash(hash)
            .get_role_backward_propagation_data_hash()
            .get(&super_role)
            .unwrap()
            .link_linker;
        assert_eq!(
            ctx.process_context()
                .backward_sat_prop_link(head)
                .get_source_individual(),
            node
        );
        assert_eq!(
            ctx.process_context()
                .backward_sat_prop_link(head)
                .get_link_role(),
            super_role
        );
        assert!(!ctx
            .process_context()
            .sat_node(resolved_node)
            .has_non_inverse_connected_individual_node_linker());
    }

    #[test]
    fn s06_predecessor_merge_cursor_is_incremental_and_handles_recheck_and_new_successor() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();

        let r = role(&mut ctx, 9101);
        let inv_role = role(&mut ctx, 9103);
        let creation_role_a = role(&mut ctx, 9105);
        let inv_creation_role_a = role(&mut ctx, 9107);
        let creation_role_b = role(&mut ctx, 9109);
        let inv_creation_role_b = role(&mut ctx, 9111);
        ctx.ontology_arenas_mut()
            .role_mut(r)
            .set_inverse_role(inv_role);
        ctx.ontology_arenas_mut()
            .role_mut(creation_role_a)
            .set_inverse_role(inv_creation_role_a);
        ctx.ontology_arenas_mut()
            .role_mut(creation_role_b)
            .set_inverse_role(inv_creation_role_b);

        let make_node = |ctx: &mut CalculationAlgorithmContextBase, id: Cint64| {
            let n = ctx
                .process_context_mut()
                .alloc_sat_node(IndividualSaturationProcessNode::new(id));
            ctx.process_context_mut()
                .sat_node_mut(n)
                .init_individual_saturation_process_node(id, Id::NONE, Id::NONE);
            n
        };
        let mut hub = make_node(&mut ctx, 9201);
        let succ1 = make_node(&mut ctx, 9203);
        let succ2 = make_node(&mut ctx, 9205);
        let pred1 = make_node(&mut ctx, 9207);
        let pred2 = make_node(&mut ctx, 9209);

        let hub_id = hub;
        let add_anc_link =
            |ctx: &mut CalculationAlgorithmContextBase, anc: SatNodeId, count: Cint64| {
                let anc_hash = ctx
                    .process_context_mut()
                    .sat_node_ext_linked_role_successor_hash(anc, true);
                ctx.process_context_mut()
                    .linked_role_successor_hash_add_extension_successor(
                        anc_hash, inv_role, hub_id, inv_role, count,
                    );
                anc_hash
            };

        let pred1_hash = add_anc_link(&mut ctx, pred1, 1);
        let pred2_hash = add_anc_link(&mut ctx, pred2, 1);

        // Install succ1 on hub under `r`.
        let hub_succ_hash = ctx
            .process_context_mut()
            .sat_node_ext_linked_role_successor_hash(hub, true);
        ctx.process_context_mut()
            .linked_role_successor_hash_add_extension_successor(
                hub_succ_hash,
                r,
                succ1,
                creation_role_a,
                1,
            );
        let succ_data = ctx
            .process_context()
            .linked_role_sat_succ_hash(hub_succ_hash)
            .get_linked_role_successor_data(r);

        // Install pred1 -> hub backward link.
        let mut bl1 = BackwardSaturationPropagationLink::new();
        bl1.init_backward_propagation_link(pred1, r);
        let bl1 = ctx.process_context_mut().alloc_backward_sat_prop_link(bl1);
        algo.install_backward_propagation_link(pred1, hub, r, bl1, false, false, &mut ctx);

        let back_hash = ctx
            .process_context_mut()
            .sat_node_role_backward_propagation_hash(hub, false);
        let head1 = ctx
            .process_context()
            .role_backward_sat_prop_hash(back_hash)
            .role_back_prop_data_hash
            .get(&r)
            .unwrap()
            .link_linker;

        // First pass: full walk merges pred1 with succ1 at count 1.
        assert!(algo.update_predecessor_role_functional_concepts_extensions_for_succ_data(
            &mut hub, r, succ_data, head1, &mut ctx
        ));
        assert!(ctx
            .process_context()
            .linked_role_successor_hash_has_active_linked_successor(
                pred1_hash,
                inv_creation_role_a,
                hub,
                Some(inv_creation_role_a),
                1,
            ));

        // Immediate repeat with unchanged head/epoch is an O(1) no-op.
        assert!(!algo.update_predecessor_role_functional_concepts_extensions_for_succ_data(
            &mut hub, r, succ_data, head1, &mut ctx
        ));

        // Prepend pred2 -> hub: incremental pass merges pred2 without rewalking pred1.
        let mut bl2 = BackwardSaturationPropagationLink::new();
        bl2.init_backward_propagation_link(pred2, r);
        let bl2 = ctx.process_context_mut().alloc_backward_sat_prop_link(bl2);
        algo.install_backward_propagation_link(pred2, hub, r, bl2, false, false, &mut ctx);
        let head2 = ctx
            .process_context()
            .role_backward_sat_prop_hash(back_hash)
            .role_back_prop_data_hash
            .get(&r)
            .unwrap()
            .link_linker;
        assert!(algo.update_predecessor_role_functional_concepts_extensions_for_succ_data(
            &mut hub, r, succ_data, head2, &mut ctx
        ));
        assert!(ctx
            .process_context()
            .linked_role_successor_hash_has_active_linked_successor(
                pred2_hash,
                inv_creation_role_a,
                hub,
                Some(inv_creation_role_a),
                1,
            ));

        // Raise pred1's cardinality 1 -> 2 and record recheck: incremental pass updates pred1.
        add_anc_link(&mut ctx, pred1, 2);
        algo.record_predecessor_merge_recheck(hub, r, pred1, &mut ctx);
        assert!(algo.update_predecessor_role_functional_concepts_extensions_for_succ_data(
            &mut hub, r, succ_data, head2, &mut ctx
        ));
        assert!(ctx
            .process_context()
            .linked_role_successor_hash_has_active_linked_successor(
                pred1_hash,
                inv_creation_role_a,
                hub,
                Some(inv_creation_role_a),
                2,
            ));

        // Add succ2 with creation_role_b: epoch bump triggers full re-walk covering pred1 and pred2.
        ctx.process_context_mut()
            .linked_role_successor_hash_add_extension_successor(
                hub_succ_hash,
                r,
                succ2,
                creation_role_b,
                1,
            );
        assert!(algo.update_predecessor_role_functional_concepts_extensions_for_succ_data(
            &mut hub, r, succ_data, head2, &mut ctx
        ));
        assert!(ctx
            .process_context()
            .linked_role_successor_hash_has_active_linked_successor(
                pred1_hash,
                inv_creation_role_b,
                hub,
                Some(inv_creation_role_b),
                2,
            ));
        assert!(ctx
            .process_context()
            .linked_role_successor_hash_has_active_linked_successor(
                pred2_hash,
                inv_creation_role_b,
                hub,
                Some(inv_creation_role_b),
                1,
            ));
    }
}
